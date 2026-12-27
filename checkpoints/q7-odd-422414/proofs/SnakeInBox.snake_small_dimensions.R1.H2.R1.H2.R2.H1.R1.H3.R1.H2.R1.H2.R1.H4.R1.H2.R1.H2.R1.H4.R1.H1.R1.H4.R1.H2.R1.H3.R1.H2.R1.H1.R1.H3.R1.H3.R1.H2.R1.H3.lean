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
private def s2049251 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 1400995) (lf 1646665) (lf 68727060930667)) (node (node (lf 112711552966797) (lf 123156980039726) (lf 112711552966797) (lf 112711552966797)) (lf 8633913990596238000266) (lf 13893197967) (lf 2007273)) (node (node (lf 12013723795) (lf 15704342614) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320592) (lf 5839151127) (lf 3506479)) (node (lf 8043492070650799079562) (lf 102816283967642) (lf 1843407) (lf 3391851))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 15638012041) (lf 9298240007368016167116)) (node (node (lf 96216999387275) (lf 128655075131446) (lf 96216999387275) (lf 96216999387275)) (lf 8707709976289488486540) (lf 53331750363153) (lf 139104597278908)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 8929043885775664726162) (lf 50033349713947) (lf 3375425)) (node (lf 1288047087694594070) (lf 106115557187741) (lf 15101304993) (lf 3277175))) (node (node (node (lf 40134926082057) (lf 138549069316126) (lf 40134926082057) (lf 40134926082057)) (lf 7046766631) (lf 1053962173398212746) (lf 1085497268139327664)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 96218677297294) (lf 50033618231379) (lf 3178761)) (node (lf 48930482233367) (lf 16443154581) (lf 53332555817037) (lf 3244363)) (node (lf 35736342749209) (lf 9298010295745849426076) (lf 1941733) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 15033172003) (lf 10403029131) (lf 10403029131)) (lf 32438747488267) (lf 14027432077) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 14564368595) (lf 3473695)) (node (lf 50031738707987) (lf 105565331554472) (lf 139103053766869) (lf 3539291)) (node (lf 106113677910173) (lf 1679561) (lf 16175145129) (lf 11677319192)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 434217) (lf 5973352521) (lf 110016382146554406048989228)) (node (node (lf 25840603766799) (lf 131953073193006) (lf 25840603766799) (lf 25840603766799)) (lf 7315234829) (lf 53331750412365) (lf 2072701)) (node (node (lf 14161436819) (lf 123159932829786) (lf 14161436819) (lf 14161436819)) (lf 32439284441139) (lf 53332287348821) (lf 3326259)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 1695903) (lf 3244397))) (node (node (node (lf 13355786375) (lf 102265185058846) (lf 13355786375) (lf 13355786375)) (lf 100617059377319) (lf 58829174300683) (lf 9298240007367613317292)) (node (node (lf 113809185431687) (lf 105565599039546) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417126) (lf 132505178595473) (lf 3187075)) (node (node (lf 47830836371475) (lf 16242221170) (lf 47830836371475) (lf 47830836371475)) (lf 7852171315) (lf 1558296054712582170) (lf 3506497)) (node (lf 88521357615247) (lf 103916399599773) (lf 123709890961569) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (lf 11879653543) (lf 6241787981) (lf 1990771)) (node (node (lf 82209907356971112272592904) (lf 123158187999296) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416622121) (lf 133605361361107) (lf 3277079)) (node (lf 1269787) (lf 3691307031) (lf 68725718605901) (lf 3408207)) (node (lf 53330676293663) (lf 175926223011888) (lf 15571108038) (lf 113259361976336))) (node (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (lf 102816082665643) (lf 1695823) (lf 16443662549)) (node (node (lf 1543675923) (lf 119860592590926) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 14832836821) (lf 3195173)) (node (lf 87421711769739) (lf 1414163272303001642) (lf 139103053766813) (lf 3408225)) (node (lf 123705863938193) (lf 1876173) (lf 1630362445917470794) (lf 548888)))) (node (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (lf 1482915) (lf 14564270279) (lf 132507057873069)) (node (node (lf 43432789794827) (lf 105565330604086) (lf 43432789794827) (lf 43432789794827)) (lf 11611234445) (lf 62127843434569) (lf 1711436585662906428)) (node (node (lf 117110136348821) (lf 131956025983066) (lf 117110136348821) (lf 117110136348821)) (lf 102816619602099) (lf 48934106505241) (lf 3522871)) (node (lf 6936696433977169445004) (lf 68723570860077) (lf 53332555735073) (lf 3457393))) (node (node (node (lf 11208417415) (lf 10603905054) (lf 11208417415) (lf 11208417415)) (lf 11342766215) (lf 129207314784459) (lf 1657386792527921200)) (node (node (lf 113811198697611) (lf 119859250413626) (lf 113811198697611) (lf 113811198697611)) (lf 97318524510375) (lf 132506252353737) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 133056611369066) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1482931) (lf 14832853147) (lf 3195205)) (node (lf 10671579279) (lf 139101174472885) (lf 16309379299) (lf 3416479))) (node (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (lf 1450153) (lf 6241755149) (lf 7718199347)) (node (node (lf 97316510998665) (lf 131954281152576) (lf 97316510998665) (lf 97316510998665)) (lf 62125695688721) (lf 133055538421906) (lf 3244315)) (node (lf 32437539397651) (lf 12282290327) (lf 68725987057741) (lf 3162451)) (node (lf 35736342732817) (lf 12953460897) (lf 1908841) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (lf 129205167038635) (lf 1504246261309030414) (lf 16980549845)) (node (node (lf 3422773267) (lf 128656685744206) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 14832803989) (lf 3162407)) (node (lf 102814874558603) (lf 103916399648939) (lf 123709890863261) (lf 3539297)) (node (lf 1008911880453079196) (lf 47834058006599) (lf 130307900334251) (lf 15033171992)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 1482925) (lf 15638077641) (lf 139104396091597)) (node (node (lf 43433863536647) (lf 119858981978166) (lf 43433863536647) (lf 43433863536647)) (lf 15906250925) (lf 62127843434513) (lf 139104664395965)) (node (node (lf 17044108140563) (lf 15369764960) (lf 17044108140563) (lf 17044108140563)) (lf 133603213631667) (lf 15101272265) (lf 3506491)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 1585320401323032608) (lf 3277173))) (node (node (node (lf 1122313) (lf 15369224222) (lf 1122313) (lf 1122313)) (lf 12282290311) (lf 129207314768011) (lf 132507057856689)) (node (node (lf 7600770206283894702214) (lf 128655343566906) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96768768688294) (lf 8855446076609906966728) (lf 3482023)) (node (node (lf 100066162565266) (lf 138554706460786) (lf 100066162565266) (lf 100066162565266)) (lf 1482901) (lf 14698569883) (lf 3342661)) (node (lf 18144022470673) (lf 139100905971869) (lf 893029) (lf 85771570872336))) (node (node (node (lf 2885902347) (lf 704547) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 15906480331) (lf 134156727894226)) (node (node (lf 114910844559497) (lf 704579) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446953) (lf 7852433491) (lf 3490077)) (node (lf 50029859659795) (lf 1581239) (lf 123709890978005) (lf 3391835)) (node (lf 53328528744465) (lf 680003) (lf 16175145129) (lf 10469212184))) (node (node (node (lf 95117487743115) (lf 11677491246) (lf 95117487743115) (lf 95117487743115)) (lf 129204361715851) (lf 14027448519) (lf 942135)) (node (node (lf 10403094675) (lf 14630469718) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 5973401671) (lf 3375405)) (node (lf 102815008776331) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3178857)) (node (lf 352291) (lf 13893181639) (lf 129758144512170) (lf 16107044888))))) (node (node (node (node (node (lf 548871) (lf 95667980976156) (lf 548871) (lf 548871)) (lf 1466531) (lf 5973286983) (lf 62129722712141)) (node (node (lf 918828891648401546) (lf 11677769774) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913991695749628042) (lf 13893165199) (lf 2007257)) (node (node (lf 14161207443) (lf 16107044950) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497287824) (lf 5839052823) (lf 3522863)) (node (lf 8043618172539877081226) (lf 1548349) (lf 1843359) (lf 3457387))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (lf 30239724216359) (lf 8560262142083443769480) (lf 9298240007368016167084)) (node (node (lf 113809185431691) (lf 131953610063926) (lf 113809185431691) (lf 113809185431691)) (lf 1433647) (lf 62128917192721) (lf 139104060407996)) (node (node (lf 47830433718279) (lf 16107044965) (lf 47830433718279) (lf 47830433718279)) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3408193)) (node (lf 1288047087694594062) (lf 139101174472891) (lf 15101272273) (lf 3309943))) (node (node (node (lf 9740205152083120300038) (lf 11677319203) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288670217) (lf 5436448843) (lf 132506990543024)) (node (node (lf 26940249612303) (lf 113262583201856) (lf 26940249612303) (lf 26940249612303)) (lf 1450033) (lf 63228026216531) (lf 3326221)) (node (lf 10330573015638421454868) (lf 1499191) (lf 68725987057755) (lf 3293515)) (node (lf 53328528793625) (lf 9298023808193998979228) (lf 2007269) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (lf 58827831894059) (lf 15906611405) (lf 68727329415221)) (node (node (lf 7674638256168252850316) (lf 16241279043) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 14832804051) (lf 3490079)) (node (lf 50031738707979) (lf 1531963) (lf 121510733455517) (lf 3244381)) (node (lf 106113677910161) (lf 1745097) (lf 15638012073) (lf 12214255640)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 5436416009) (lf 110016824868412175078228012)) (node (node (lf 43432789811215) (lf 133052584837166) (lf 43432789811215) (lf 43432789811215)) (lf 90673421238059478307651596) (lf 62127843434573) (lf 68726792364093)) (node (node (lf 29139004497941) (lf 14630559834) (lf 29139004497941) (lf 29139004497941)) (lf 32439284424723) (lf 48934106603545) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 68723839311931) (lf 123159933730974) (lf 3309933))) (node (node (node (lf 10134610055) (lf 105563719991326) (lf 10134610055) (lf 10134610055)) (lf 96218610196615) (lf 99739700883462732043010058) (lf 1974385)) (node (node (lf 96217938927759) (lf 12482797626) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899417102) (lf 132506252353741) (lf 3195139)) (node (node (lf 30238650327047) (lf 16912449637) (lf 30238650327047) (lf 30238650327047)) (lf 4094074901) (lf 1558295504352788506) (lf 3522881)) (node (lf 10805829787) (lf 139100906021037) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 109962438189190) (lf 12482723875) (lf 109962438189190) (lf 109962438189190)) (lf 1384615) (lf 7315529805) (lf 7852679267)) (node (node (lf 82209907429036952849072136) (lf 12885729344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688745) (lf 133604958691475) (lf 3375385)) (node (lf 17044376608779) (lf 1396146124410372118) (lf 68725718605853) (lf 3457359)) (node (lf 18143888220177) (lf 175926223011872) (lf 15571108006) (lf 9664380944))) (node (node (node (lf 13624270987) (lf 16241279011) (lf 13624270987) (lf 13624270987)) (lf 96218878664843) (lf 44535523139599) (lf 16443662517)) (node (node (lf 1812111379) (lf 123159127523406) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 16443449557) (lf 3260709)) (node (lf 102815008792731) (lf 1414163272303001626) (lf 139103322218709) (lf 3473761)) (node (lf 123708011454621) (lf 1876181) (lf 1630362445917470762) (lf 13825064984)))) (node (node (node (node (lf 89070240874630) (lf 123155772080156) (lf 89070240874630) (lf 89070240874630)) (lf 1417385) (lf 15638012103) (lf 139104127639757)) (node (node (lf 43433863536651) (lf 12214362166) (lf 43433863536651) (lf 43433863536651)) (lf 15906218155) (lf 44535523123217) (lf 1711436585126035516)) (node (node (lf 98966516703378) (lf 133055537627226) (lf 98966516703378) (lf 98966516703378)) (lf 133602945179827) (lf 53332287332377) (lf 3359035)) (node (lf 8117288054694580748428) (lf 68723570860061) (lf 53332287299617) (lf 3482023))) (node (node (node (lf 13355901063) (lf 119857371365406) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 129206375243915) (lf 1657386792527724592)) (node (node (lf 96217938911367) (lf 123157785346106) (lf 96217938911367) (lf 96217938911367)) (lf 97318524477583) (lf 123709085524113) (lf 3326211)) (node (node (lf 100615985488019) (lf 138554169589866) (lf 100615985488019) (lf 100615985488019)) (lf 12685058227) (lf 121510733439179) (lf 3227973)) (node (lf 720663361889681550) (lf 106115557073053) (lf 1089999767986790562) (lf 3539325))) (node (node (node (lf 5033271307) (lf 1335363) (lf 5033271307) (lf 5033271307)) (lf 15637815465) (lf 7315496973) (lf 134706483716275)) (node (node (lf 114908697043081) (lf 133053792796736) (lf 114908697043081) (lf 114908697043081)) (lf 35737416605713) (lf 1744981) (lf 3277083)) (node (lf 32437539397643) (lf 100617327796375) (lf 53332555702301) (lf 3424599)) (node (lf 53328528777233) (lf 106115489988768) (lf 1621353596925313064) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 100067235512366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129204227498123) (lf 1504245711217672206) (lf 16980549813)) (node (node (lf 5570256915) (lf 131955220676686) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 16443416725) (lf 3211559)) (node (lf 120409073885339) (lf 103916399648923) (lf 139103322218653) (lf 3162467)) (node (lf 1008911880453079184) (lf 47834057990151) (lf 130307900137643) (lf 827416)))) (node (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (lf 1876141) (lf 14027399305) (lf 139104396091565)) (node (node (lf 43433863667727) (lf 123157516910646) (lf 43433863667727) (lf 43433863667727)) (lf 12684992653) (lf 62128917192781) (lf 139104127525053)) (node (node (lf 47830433718291) (lf 128657893703776) (lf 47830433718291) (lf 47830433718291)) (lf 133602945163411) (lf 123159866671304) (lf 3522875)) (node (lf 8117414157133615890572) (lf 95509714830349899516968988) (lf 1585320401054597152) (lf 3309941))) (node (node (node (lf 13745036271623) (lf 128653464518686) (lf 13745036271623) (lf 13745036271623)) (lf 6715398561535624495238) (lf 1053962173398221003) (lf 132506789224625)) (node (node (lf 7600842271574581174410) (lf 131953878499386) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 792729753094504590) (lf 8265082710607389065360) (lf 3514795)) (node (lf 100065692762246) (lf 2007221) (lf 990912328639266970) (lf 3211591)) (node (lf 35736342749213) (lf 139100905906333) (lf 958565) (lf 86871082516496))) (node (node (node (lf 5033385995) (lf 1335382) (lf 5033385995) (lf 5033385995)) (lf 1400875) (lf 13758980237) (lf 134156727894194)) (node (node (lf 114910844690577) (lf 14630469699) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446929) (lf 7852466261) (lf 3359007)) (node (lf 32437673615371) (lf 1499305) (lf 123709890977997) (lf 3440987)) (node (lf 53330676293657) (lf 811075) (lf 1908937) (lf 10603446296))) (node (node (node (lf 112711552835723) (lf 113261375242286) (lf 112711552835723) (lf 112711552835723)) (lf 129205167022219) (lf 114912858267791) (lf 712759)) (node (node (lf 12013707411) (lf 15033172054) (lf 12013707411) (lf 12013707411)) (lf 132504104607889) (lf 5973401623) (lf 3359023)) (node (lf 120409073901723) (lf 103366643826858) (lf 8265136760400524181660) (lf 3211625)) (node (lf 417827) (lf 13490512007) (lf 129758144315562) (lf 16241279000))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100066027552796) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1859747) (lf 7047028807) (lf 68726792478765)) (node (node (lf 918828892453707914) (lf 15369355310) (lf 918828892453707914) (lf 918828892453707914)) (lf 1417261) (lf 936862535504150670) (lf 1908953)) (node (node (lf 12013756563) (lf 16241279062) (lf 12013756563) (lf 12013756563)) (lf 8855301943827363070096) (lf 12617969311018801217558) (lf 3162419)) (node (lf 1286173) (lf 35738222026805) (lf 1794255) (lf 3506539))) (node (node (node (lf 10134560903) (lf 95668115193886) (lf 10134560903) (lf 10134560903)) (lf 30239724199943) (lf 1663051) (lf 8855504637150434525356)) (node (node (lf 87420906365063) (lf 133053121708086) (lf 87420906365063) (lf 87420906365063)) (lf 26941189349391) (lf 132505178595533) (lf 1139544861982818492)) (node (node (lf 47832447000599) (lf 16108003440) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 12765561280206010400794) (lf 3440961)) (node (lf 1288047087694561294) (lf 103916399665309) (lf 15101272225) (lf 3342711))) (node (node (node (lf 92918464454791) (lf 11678277678) (lf 92918464454791) (lf 92918464454791)) (lf 7046832169) (lf 6241755211) (lf 132506722107568)) (node (node (lf 44532435656719) (lf 12885606464) (lf 44532435656719) (lf 44532435656719)) (lf 35737416622125) (lf 50033618214931) (lf 3244303)) (node (lf 10330573015638421454856) (lf 3691405351) (lf 53332555816989) (lf 3342667)) (node (lf 35736342749201) (lf 1581121) (lf 15638225095) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 1876131) (lf 13624254603) (lf 13624254603)) (lf 58827026554891) (lf 15906480269) (lf 13724904574675183108148)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 16443416787) (lf 3522847)) (node (lf 85232590957988797898440714) (lf 33539064487963) (lf 139103053766861) (lf 3318163)) (node (lf 123708011454623) (lf 1876169) (lf 1925227) (lf 12482723864)))) (node (node (node (node (lf 1204363) (lf 113260167282716) (lf 1204363) (lf 1204363)) (lf 1384611) (lf 7047159881) (lf 139104396091627)) (node (node (lf 43433863553039) (lf 138550143057966) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 44535523155985) (lf 1711436585663037532)) (node (node (lf 46731190542357) (lf 15369715802) (lf 46731190542357) (lf 46731190542357)) (lf 63225878470707) (lf 53332287348809) (lf 3408183)) (node (lf 121506840682651) (lf 33539064504349) (lf 1843297) (lf 3285391))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (lf 11745435815) (lf 99740291179273090748661770) (lf 62129722499121)) (node (node (lf 113811198713999) (lf 113262180548666) (lf 113811198713999) (lf 113811198713999)) (lf 1360113478899384334) (lf 123709085556881) (lf 3227907)) (node (node (lf 47830836371463) (lf 16913309820) (lf 47830836371463) (lf 47830836371463)) (lf 7852236853) (lf 14832853203) (lf 3547567)) (node (lf 10805829775) (lf 139100906021021) (lf 1859683) (lf 3375485))) (node (node (node (lf 109962438246537) (lf 12483584058) (lf 109962438246537) (lf 109962438246537)) (lf 11342766217) (lf 5436448781) (lf 64329148424243)) (node (node (lf 114908697059469) (lf 15369502784) (lf 114908697059469) (lf 114908697059469)) (lf 35737416622097) (lf 133605361344659) (lf 3424537)) (node (lf 32437673631771) (lf 12282388647) (lf 68725987057749) (lf 3490127)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 15570878630) (lf 119856431841296))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 129204361732267) (lf 1504246261309063238) (lf 139104664576213)) (node (node (lf 1812127763) (lf 13825253454) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 14564368533) (lf 3309861)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 123709890928797) (lf 3490145)) (node (lf 123708011454609) (lf 125358554317000) (lf 1630362445917274154) (lf 704536)))) (node (node (node (node (lf 1105927) (lf 10469810204) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 13490512009) (lf 139104127639725)) (node (node (lf 25840603750407) (lf 113261912113206) (lf 25840603750407) (lf 25840603750407)) (lf 12685025453) (lf 62128917192783) (lf 139104664527069)) (node (node (lf 116560313360530) (lf 138553095848026) (lf 116560313360530) (lf 116560313360530)) (lf 133603213615283) (lf 53332287234073) (lf 3391803)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 1585320401323098192) (lf 3506545))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 12282355879) (lf 129207314800843) (lf 1657386792259289136)) (node (node (lf 113811198697607) (lf 12483076154) (lf 113811198697607) (lf 113811198697607)) (lf 96218744414351) (lf 132505178546321) (lf 3350935)) (node (node (lf 100615985488007) (lf 133057014022256) (lf 100615985488007) (lf 100615985488007)) (lf 16443154611) (lf 121510733439131) (lf 3260741)) (node (lf 1318945) (lf 139101174472877) (lf 827491) (lf 3383707))) (node (node (node (lf 1812062219) (lf 13825064995) (lf 1812062219) (lf 1812062219)) (lf 1384585) (lf 14027432139) (lf 134706483585203)) (node (node (lf 97317584773261) (lf 138551351017536) (lf 97317584773261) (lf 97317584773261)) (lf 62126769446957) (lf 5973385299) (lf 3375389)) (node (lf 50031738724379) (lf 100617260679318) (lf 68725987057693) (lf 3539287)) (node (lf 53330676293661) (lf 581699) (lf 1974505) (lf 133050571571216))) (node (node (node (lf 9887797121271134789642) (lf 102266258800686) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102816082649227) (lf 14027448523) (lf 9298262528114529304756)) (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 106114751733905) (lf 9003002018649834406036) (lf 3309863)) (node (lf 102815008776339) (lf 103916399583387) (lf 139103053717661) (lf 3309923)) (node (lf 1008911880453062800) (lf 12027628456416746422278) (lf 129207851638955) (lf 1875992)))) (node (node (node (node (lf 4764852231) (lf 133051376877596) (lf 4764852231) (lf 4764852231)) (lf 1876149) (lf 15638143177) (lf 132507057627309)) (node (node (lf 81605370651179753903570950) (lf 12214640694) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906349229) (lf 53331750395921) (lf 139104597410012)) (node (node (lf 17044108140551) (lf 131956428636256) (lf 17044108140551) (lf 17044108140551)) (lf 133603213598867) (lf 1794139) (lf 3277117)) (node (lf 1302559) (lf 106115557187765) (lf 15101305049) (lf 3342709))) (node (node (node (lf 22541666230281) (lf 131951999451166) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 981897982156300426) (lf 132506990739664)) (node (node (lf 7600842271574581174406) (lf 133053390143546) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 96768768688270) (lf 8855378520966094717072) (lf 3547567)) (node (lf 100066162565254) (lf 12685058197) (lf 1810525) (lf 3342663)) (node (lf 53328528793629) (lf 7084401006900703232156) (lf 1876195) (lf 10939924496))) (node (node (node (lf 5033517067) (lf 14630469667) (lf 5033517067) (lf 5033517067)) (lf 32438747504683) (lf 14832771277) (lf 134156727763122)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783085) (lf 6241820693) (lf 3408159)) (node (lf 50029859659787) (lf 1581237) (lf 139103322218715) (lf 3473755)) (node (lf 53330676293649) (lf 696393) (lf 1908905) (lf 286744))) (node (node (node (lf 95118293082253) (lf 11677646894) (lf 95118293082253) (lf 95118293082253)) (lf 6862972516324592599178) (lf 13893198023) (lf 205616325509174)) (node (node (lf 14161191059) (lf 827478) (lf 14161191059) (lf 14161191059)) (lf 7084346957107568115856) (lf 5839151175) (lf 3408175)) (node (lf 120409073868947) (lf 103366643826842) (lf 9298154428528259072156) (lf 3342697)) (node (lf 811043) (lf 13893165191) (lf 129207784521898) (lf 16912449560))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 368681) (lf 4899528713) (lf 68727060930637)) (node (node (lf 1171471) (lf 128654538260526) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 1712209) (lf 16376463576)) (node (node (lf 14161240211) (lf 16912449622) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 1777753) (lf 3309875)) (node (lf 85835946946058649289785356) (lf 35738222026797) (lf 1794207) (lf 3539307))) (node (node (node (lf 11208302727) (lf 100066161770526) (lf 11208302727) (lf 11208302727)) (lf 10846928731713944436742) (lf 58829979639883) (lf 9298226494919463764140)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 26941189316623) (lf 132505178595529) (lf 3162371)) (node (node (lf 30238650327059) (lf 16241279077) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 1558296054712647706) (lf 3473729)) (node (lf 1288046537603203086) (lf 139100906021045) (lf 15101206689) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 12214255651) (lf 110510650499207) (lf 110510650499207)) (lf 7046766601) (lf 7315497035) (lf 1085497268139327664)) (node (node (lf 44533509398541) (lf 119859653066816) (lf 44533509398541) (lf 44533509398541)) (lf 62125695688749) (lf 102158438002440724053245970) (lf 3457297)) (node (lf 10330573015638421438472) (lf 3691405335) (lf 68725718605909) (lf 3359055)) (node (lf 53328528793617) (lf 1441187618913386528) (lf 15638225063) (lf 9664225296))) (node (node (node (lf 10403045515) (lf 16107044899) (lf 10403045515) (lf 10403045515)) (lf 90067113590792198824411146) (lf 8707854109071898132620) (lf 16980549875)) (node (node (lf 7674638256168252833928) (lf 13825130574) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 14295916693) (lf 3178789)) (node (lf 87421711769747) (lf 33539064422427) (lf 121510733389981) (lf 3375457)) (node (lf 106113677893777) (lf 1745101) (lf 59930564976683) (lf 12885426200)))) (node (node (node (node (lf 1335435) (lf 10469687324) (lf 1335435) (lf 1335435)) (lf 1417379) (lf 14027399367) (lf 132507057873101)) (node (node (lf 25840603750411) (lf 102266795671606) (lf 25840603750411) (lf 25840603750411)) (lf 12684992683) (lf 53331750412361) (lf 1711436585663037500)) (node (node (lf 99516339626131) (lf 128657491050586) (lf 99516339626131) (lf 99516339626131)) (lf 92487031301390908245950482) (lf 53332287348761) (lf 3424567)) (node (lf 121508719730829) (lf 68723570860085) (lf 53332555800609) (lf 3375473))) (node (node (node (lf 13355835527) (lf 113260301500446) (lf 13355835527) (lf 13355835527)) (lf 12282306727) (lf 129206509478091) (lf 1657386792527921232)) (node (node (lf 96217938911371) (lf 12482953274) (lf 96217938911371) (lf 96217938911371)) (lf 1360112928808026126) (lf 132505178579089) (lf 3260675)) (node (node (lf 47832447049751) (lf 131957099724906) (lf 47832447049751) (lf 47832447049751)) (lf 7852171285) (lf 14832853195) (lf 3178821)) (node (lf 10671579287) (lf 106115557138589) (lf 13060808269526108487714) (lf 3391869))) (node (node (node (lf 1138699) (lf 12885426211) (lf 1138699) (lf 1138699)) (lf 15637749927) (lf 7315628109) (lf 7718330419)) (node (node (lf 114910844559503) (lf 128655746220096) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446959) (lf 119860996235410) (lf 3522841)) (node (lf 50029859676187) (lf 12282388631) (lf 53332555767837) (lf 3539279)) (node (lf 53328528777241) (lf 175926222913568) (lf 15168225446) (lf 123154966773776))) (node (node (node (lf 13624369291) (lf 16912449571) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 1504246261309063182) (lf 139104664576181)) (node (node (lf 3422740499) (lf 15369617486) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 16443482325) (lf 3326245)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 139103322218701) (lf 3514795)) (node (lf 1008894837821505680) (lf 1630279) (lf 1630361895557480490) (lf 14630469656)))) (node (node (node (node (lf 1006706695) (lf 15369207836) (lf 1006706695) (lf 1006706695)) (lf 1876137) (lf 14564335817) (lf 130307900154029)) (node (node (lf 43432789794823) (lf 12214517814) (lf 43432789794823) (lf 43432789794823)) (lf 11879686285) (lf 53331750412305) (lf 139104664527037)) (node (node (lf 1237015) (lf 15033213024) (lf 1237015) (lf 1237015)) (lf 102816619585683) (lf 15101272277) (lf 3473723)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 1585320401323098144) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 10604027934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419399) (lf 129206509461643) (lf 132507057856721)) (node (node (lf 113811198828687) (lf 15369453626) (lf 113811198828687) (lf 113811198828687)) (lf 792729753094504590) (lf 132506252353681) (lf 3449251)) (node (node (lf 86871553228934) (lf 138554572243056) (lf 86871553228934) (lf 86871553228934)) (lf 1548469) (lf 14698569931) (lf 3293509)) (node (lf 18144022470681) (lf 139101174472861) (lf 860261) (lf 9663873040))) (node (node (node (lf 2885804043) (lf 13825761358) (lf 2885804043) (lf 2885804043)) (lf 1908905) (lf 14832738507) (lf 133605898215603)) (node (node (lf 114910844559501) (lf 13825065027) (lf 114910844559501) (lf 114910844559501)) (lf 35737416572945) (lf 6241820755) (lf 3391773)) (node (lf 32437673615379) (lf 1499317) (lf 105181121531399715324264476) (lf 3359067)) (node (lf 35736342700049) (lf 614467) (lf 16175145161) (lf 138548129792016))) (node (node (node (lf 86321394720907) (lf 105564793733166) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 114912858300559) (lf 942167)) (node (node (lf 10134659219) (lf 138552290541646) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 5973401683) (lf 3326251)) (node (lf 120407194820755) (lf 102816351084699) (lf 139103053652125) (lf 3342691)) (node (lf 319523) (lf 12027664485213765386246) (lf 129758144512202) (lf 15704342552)))) (node (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073954) (lf 14564270217) (lf 139104127393965)) (node (node (lf 87420906365067) (lf 15369420854) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 62128917192777) (lf 139104597409980)) (node (node (lf 30238650343447) (lf 133055940280416) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 51133398278171) (lf 3350935)) (node (lf 17044242358287) (lf 106115557187757) (lf 15101305041) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 133051511095326) (lf 40133852274697) (lf 40133852274697)) (lf 3288670247) (lf 1053962173263995018) (lf 132506990739632)) (node (node (lf 7600842271574514024582) (lf 138550948364346) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 96768768655502) (lf 1728595) (lf 3383707)) (node (lf 48929945346069) (lf 16443220149) (lf 53332555817045) (lf 3162443)) (node (lf 18144022437905) (lf 9298023808194401697964) (lf 1908965) (lf 95667175669776))) (node (node (node (lf 9597722763) (lf 14631067738) (lf 9597722763) (lf 9597722763)) (lf 58827026571307) (lf 15906513101) (lf 133605831098546)) (node (node (lf 7674566190327676371080) (lf 15704342595) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524526737) (lf 7852433429) (lf 3440927)) (node (lf 50031738740763) (lf 1581225) (lf 123709890977949) (lf 3490139)) (node (lf 88521357631633) (lf 11953940565911115726914) (lf 16175145161) (lf 1335320))) (node (node (node (lf 112710479126669) (lf 119858445107246) (lf 112710479126669) (lf 112710479126669)) (lf 8633859947400709554314) (lf 113813078204559) (lf 16443580633)) (node (node (lf 10403111059) (lf 1876054) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320616) (lf 47834326425623) (lf 3457327)) (node (lf 120409073868939) (lf 103366643761306) (lf 1843419) (lf 3359083)) (node (lf 1368227) (lf 113263121064070) (lf 1941613) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ee16882db10ed 0x24ec3df82cf0f89 0x24f624a846c9277 0x1b6a49fc41707d9) (w 0x250639086db8f6a 0x1ed439049438342 0x251e4a083cc928b 0x1caa4a4c15f0341)) (q (w 0x252e1e7872b8d7a 0x1b8c1e786bb0e51 0x253e0a4837c929b 0x1bea4a8c5b10b91) (w 0x7242cd49538f6a 0x255e36d876692ab 0x1ed43894959834a 0x256e12583548e27))) (q (q (w 0x1e3a4aec9450df5 0x1af4372495f8f6a 0x1ccc3cf87888dcb 0xb02305c3df0c16) (w 0x96c1bf478984ee 0x258e4a9878e92c3 0xf3a4b2c14906fd 0x1e4c3704967859e)) (q (w 0xe2440d49698dfe 0x25b6110835492d7 0xaaa4b7c15f0345 0x2094414897184c6) (w 0x7240e287ce92e7 0x80c18e801292eb 0x1b9c3d4870492ef 0xf22382c20b061e)))) (q (q (q (w 0x9c02549798716 0x25f61c1894e92f7 0x1c8437083cb0346 0x1bec37f86bf0d72) (w 0x70c08f81a492ff 0x260e198831e9303 0x261614782930d3d 0xda44c3c7130e41)) (q (w 0x26260e4838b0796 0xab24c5c60d0c79 0x172a4c6c6b90dfe 0x26462ea898f846a) (w 0x6924c9c6670cb9 0x22fa4cac3cd1282 0x22a24cbc8d50742 0x265e4cb83b7075a))) (q (q (w 0x26663d787b10ed1 0x4a4cdc5df0d0d 0x1afc3d6499d90b6 0x26863b7876c933f) (w 0x26962cc89a38e52 0x1e4c3a549a7879a 0x1d363b7874c8e97 0x1adc38749a98e02)) (q (w 0x1c3e4ab85988d6f 0x26ae3d787b10e45 0x1d9c4d6c7b50ead 0x26c635d8718935f) (w 0x1b7438ac7b10e29 0x26c64d8875e9367 0x1eb242fc85f0025 0x1da42cc49b5935a))))) (q (q (q (q (w 0x26e64388012936f 0x4a428c8510025 0x2134009486390c6 0xf7c35a8738909b) (w 0x15ac1f649bb8dde 0xa641e949bd8ade 0x270611a82b8937f 0x1bfa4e1c9a30799)) (q (w 0x263439346ff8d72 0x1afc37d82ac931b 0x219643280128df7 0x1ed438549c587da) (w 0x271e183836a8e17 0x27262e085c30d39 0x22423a9c7a70ea5 0x20c24e5c8c50cf6))) (q (q (w 0x4a4e6c8270cf6 0x1af438148499092 0x273e16e83d28e07 0xd524e8c67b114d) (w 0x15941f649d3846a 0x1ebe3d887ae8acb 0x87a35dc6bb0dc5 0xf7a371c8ff10b6)) (q (w 0x170c34f485b8e5e 0x21c410f49d58b82 0x1ad43774871925a 0x19c16046b58416) (w 0x4141a680130ddf 0x275e134837f06f6 0x16f44ecc5c30cb5 0xdf4036837a93b7)))) (q (q (q (w 0x7fc101835493bb 0x278613b85fa93bf 0x23144f1c67711a5 0x279e33d889a93cb) (w 0x1c5438649e991f6 0x27ae333865a8e1b 0x17e24cfc99f0e8d 0x26341e649ed8b62)) (q (w 0x27c63da874693df 0x27d623889f38ece 0x197a4fbc7b10eb1 0x175449b49f98b62) (w 0x27f6333868693f7 0x11c44ffc74b0dc1 0x280e2ea89029403 0x692502c2f107a5))) (q (q (w 0x8d42e64a079402 0x282e11a82c09413 0x28361c58389103d 0x283e40e83891179) (w 0x284640183991119 0xdfa509c94d0349 0x4a377c2750dde 0x277c0094a15908a)) (q (w 0x215e42b801293bf 0x285e409814f1211 0x191250cc61d0c79 0x1e4250dc417083a) (w 0x17ec2d94a1d8d72 0x152c4844a1f80de 0x17ea510c8131242 0x18a2511c28f053a)))))) (q (q (q (q (q (w 0x1dfa512c5c108be 0xb341e747b58f6a 0x28a64c683ce944f 0x28ae031806901b9) (w 0x189a516c95f0efd 0x95c322863f08be 0x25143bf4a2f842e 0xbf612882fc8eff)) (q (w 0x189a518c9ab0795 0xcdc1be4a338b82 0x76c3f64a358662 0x28e63d486a6946f) (w 0x28ee10580050dce 0xf3212fc25f04ca 0x1251ec2ab12ba 0x1a3a353c6a90d4e))) (q (q (w 0xa3414046a98cc2 0x29063d886fc947f 0x25824c3c98706d9 0x129c1f64a438706) (w 0x1af635e871a948b 0x17f238dc5550d19 0x17f2523c06d00de 0x1d1a524c06900d6)) (q (w 0x257e31a874792be 0x1ae63c886b90e4d 0x15923c8c60d0d39 0x1e4c3c145658ac2) (w 0xa3c14a82bc9497 0x293e12482bc949b 0x17b2528c30d06d5 0x1ec43c04a5384c6)))) (q (q (q (w 0x295e2ff86a294ab 0x1e024b1c9630555 0x1ea43a847819482 0x1ea439f47518e5e) (w 0xf7c215872f0e7f 0x29661d186a09483 0x296e44482cd0fa5 0x296a52ec2a3059e)) (q (w 0x18043494a5b9276 0x2986300863294bf 0x20222adc55b07d9 0x8641824a638726) (w 0x299e14a83bc94cb 0xd52534c51907d9 0x17ec4674a6b860e 0x29be27183ec94db))) (q (q (w 0x19d6343833b0ce9 0xc022acc5590ab5 0x1a1a180c3030426 0xb02181c5d10cc2) (w 0xa744df455b84f2 0x1f7c00949bf944a 0x289619b83d28fbf 0x1afe35f87ad0d25)) (q (w 0xf7c0028a390e5d 0xc241858a3a9473 0x836106801294e3 0x19d2258c4b107d9) (w 0x196a539c6870b86 0xc641aa4a758b5a 0x29e618c838094ef 0x82a53dc39f06fd))))) (q (q (q (q (w 0x55440749bb9376 0x1241f64a7d91f2 0x10441ff4a7f842e 0x270e4e185969503) (w 0x1e52541c4a30b35 0x92c10f4a858ede 0xe041aa833704e2 0x1962543c31906fa)) (q (w 0x95c3434a8989de 0x21cc04487c09517 0x2a3e4ab8596951b 0x4840d04a918342) (w 0x2a5618c865e9527 0x68a54bc7b10db9 0x103c2e64a999366 0xa7434e4a9b8832))) (q (q (w 0xcdc14e821e953b 0xf2a54fca8b0d3a 0x118c3134aa18732 0x148c35f87568c4f) (w 0x2a8e30085e88d7f 0x2a9601484150095 0x17543224aa784aa 0x2aae27d85969553)) (q (w 0x25243acca970eb1 0x28e254bc15f0a52 0x29a2262c4c50982 0x12ac2584a698a2e) (w 0x109c0a785288963 0x18f414c8626955b 0x1e4c3ae46278c8a 0x17bc29187838f06)))) (q (q (q (w 0x9ac10f4aaf884e 0x2ac611b822d0026 0x68c559c9570b35 0x2ade0458497156b) (w 0x1f6255cc14d0341 0x12a55dc7b70372 0x8e07380e30046 0xb0255ec5430a51)) (q (w 0x26bc2cb4a4f949e 0x1c7c3a24abf8a4e 0x1d16002842d0d66 0x196a3b6ca850ed9) (w 0x1a5c3144a858632 0x84c124837f0c8a 0xd3419a823b063e 0x133c2e586590cbe))) (q (q (w 0xffc1f18413081e 0x196a560c5b10bf2 0x176c1f68669069a 0x17242e7824f0476) (w 0x2b042d88885108a 0x10dc21c843300de 0x16c444288450bfa 0x70c3f04433801a)) (q (w 0x2b0e4f9846c9583 0x2acc0d04ac58b36 0x2b2624a862e958f 0x2b2e11785d90b95) (w 0x200a566c6690cb1 0x1ce41ef4acf875a 0x2b462d88acc8e73 0xf2c569c9ab0d25))))))) (q (q (q (q (q (q (w 0x21d456ac38b03b6 0x2b66243859895af 0x1f8256dc9990d19 0x9ec4bb4add8a1e) (w 0xc7c006827c95bf 0x255e4ab81a095c3 0x2b8e3b8872b1541 0x18ba388c72d0e21)) (q (w 0x2b8c2cb4ae5890e 0x2b9e1c9836a95c7 0x2ba6317876d0b29 0xe0c1c9837b10e9) (w 0xb0c07187be95d7 0x30e04380c3036a 0x2b82576c4950c65 0x172c01a822f15be))) (q (q (w 0xcd410f85dd0b92 0x16c432c865f0bfa 0x2b441f684590c2e 0x1662570c885108a) (w 0xdfc43a4aef935e 0x1dcc3d4872e95e3 0xcc1aa472f87be 0x92c2e54af38b9e)) (q (w 0x19ec4394af58bba 0x3413e85fc95ef 0xfb426784590c2e 0x40c0838a8695f3) (w 0x2a1e2d884cf15f2 0xc6443b8ad70fc1 0x2a1c272865b06b2 0x150c43e867b10e6)))) (q (q (q (w 0x17fc44288450a3a 0x172a56bc5b115c2 0x196a57cc5dd045e 0x87c57dc66b0626) (w 0x19ec30b887315f2 0x2114264887d07da 0x2bf62d88ae1110a 0x13842718a9f0d41)) (q (w 0x2a7e309866707da 0x173c21e800707fd 0x196c149834d0bfa 0x2a1c1f384e50c52) (w 0x160443e867b10e6 0x2b8454f8afd0b62 0x2202543c845110a 0x2a7c4468a8715ae))) (q (q (w 0x22144228afd10fe 0x1ccc1ef484595c2 0x196c08484ce8e67 0x172c01a83fe950f) (w 0x174456bc5c9153f 0x2bfe1fe85ce95fb 0x1394580c5d50d0d 0x211430783ed09c2)) (q (w 0x1a72422cae1110a 0x10942fd4ae18cce 0x57c1b74b0384b6 0x2c1e0f487be960b) (w 0x2c2633583130cb9 0x14a2585c1150325 0x2c1c2d54b0d82be 0xf7a583c4870932))))) (q (q (q (q (w 0x16b432c47378e6e 0x2c462578642961f 0x11bc589c9f30b31 0x2c5624b81c70116) (w 0x57c0a78acf10e9 0x1d463a883de959f 0x1d7a4fac9f50b35 0x25143ab475f8ede)) (q (w 0x1c421e47578796 0x1a724a2c5f90bee 0x1a74446456b8ad6 0xdf258bc53d0a86) (w 0x1a7258cc16b0742 0x121c2cd4b1b937a 0x2c7e3408ad6963b 0x2b441f6842f0cb2))) (q (q (w 0x21142d885f7110a 0x2c862ea863c95a3 0x68a591c08b0345 0x25b2500c08b1402) (w 0x9344bd496d822e 0xc8e101832292f7 0x16ca11dc1ff0475 0x80c19045b3840a)) (q (w 0x9f6100827c8643 0x9fa140c2010501 0x80c18f427f8402 0xa0e1008282863f) (w 0x18a2312c5c10c49 0x170431046298b82 0x188e2e086228c43 0x296a4c1c2031305)))) (q (q (q (w 0x80451f4a5b878a 0xfde1ea83f6947f 0x10aa216c3d70859 0x16dc2e9442b87ae) (w 0x19962dd86648ba7 0x1822187c1fb061d 0xf6426346098b72 0x99e0fc8266898f)) (q (w 0xfd20fbc1f7044d 0x7f42d7422787aa 0xfd6057855a83fb 0x2ac22adc1fb0e09) (w 0xf5c3a245af8402 0x1d161028a1e8e0b 0x13120fcc1f904bd 0x83c4eb425f87b2))) (q (q (w 0x1ac63588004898b 0x12359c6b30009 0x1ab400246ab8d56 0x1635780048d5b) (w 0x82a357c6e70415 0x1bac10546e78dd2 0x82e376820a8dd3 0xf7a145c6f90515)) (q (w 0x1cd41ef46eb8e62 0x1bb63d0867c87bf 0x19f237cc7a30cf9 0x1ec436b467d8f4a) (w 0x1b363d386cc8daf 0x1b62363c7930d8d 0x1cb436746d98ede 0x1cb63d487728d9f)))))) (q (q (q (q (q (w 0x1aaa378c7a90de1 0x1eac37346ab8f56 0x1bae3d586ea8dcf 0x1cca356c79f0d59) (w 0x1e3400247318f3e 0x1ba63c686e8800b 0x1d0a1efc78d07bd 0x1d9435847338eca)) (q (w 0x1cd63b287368d63 0x1bda361c71f0d85 0x1c7c38446f78e3e 0x1ace38f86b28e13) (w 0x4a0ffc1ff0025 0x81400942118422 0x8061008012840b 0x4a101c2030025))) (q (q (w 0x214c009420f841e 0x1cde41180128e3f 0x4a3a1c86d0025 0x1ef4009476590d2) (w 0x2e005821e8027 0x87a007c00f043d 0xf6c0fe40118022 0x16f42d941fd8b6a)) (q (w 0x16ce0368744843f 0xc7a3a2c1c7156d 0x1a0432d476f8472 0x10f41f384cf0212) (w 0x1c42c0857f15ae 0x2b442d889ed0bee 0x27dc3a44773908a 0x1e4e38a836a8f1b)))) (q (q (q (w 0x80a3cfc15515cd 0xf2a3d0c00f0016 0x1b413f47a38712 0xdf4147827e8f4b) (w 0x3408387a78702 0x2ab43ac8a928f53 0x68a3d5c7e1029e 0x1ac438347b18eb2)) (q (w 0x5ac0ca47bd861e 0x1e4e3c986dc9047 0x197a429c4e31511 0x200a272c65b09ca) (w 0x21ec29e8571155a 0x21fc2c188250b02 0x27fc0d148698afe 0x28ca4ebc47310db))) (q (q (w 0x287e31e86450532 0x1892544c7590a55 0x15ac558c6a1053a 0x2ade0b5837c8ad7) (w 0x69409681290d65 0x1a4c4da8528825b 0x2b9e1c9854b02aa 0xf4a592c6691601)) (q (w 0x1e0c5514b278766 0x214c40185ad155a 0x2ca6213853d0ada 0x21cc272834d0b9d) (w 0x2a8c33d83ef0b5a 0x1e3c4f887b508da 0x19a434385d10c5e 0x221c444860110fa))))) (q (q (q (q (w 0x6d42a587aa9657 0x121c58385ab1006 0xfb44448b291656 0x160c412887d110a) (w 0x21fc2c0887b084e 0x1eae3b988870afe 0x1eaa594c54b1559 0x1eae44283ed164a)) (q (w 0x14ac2f484bf161d 0x19b4592856a961f 0xfb43d5888d137a 0x22145348773110a) (w 0x1eae56983cc8ad7 0x96c439831915d5 0x21d42f6867b0d26 0x26b45738a4b0f5a))) (q (q (w 0x21a44018ad38eba 0x109c43e853d0ae2 0x2ab2434c58110f6 0x2ab6213854b15a6) (w 0x2a8c31785ad15f9 0x1d244f88a550f1e 0x7a42d54ad38c02 0x11bc04587bf095a)) (q (w 0x2ab44018b0715a6 0x21f42b5860110d2 0x21ec2138583104a 0x21a63b988870b02) (w 0x189a569c103099d 0x189e25588850baa 0x21f455685ff1641 0x18f414c82fc95d7)))) (q (q (q (w 0x7ac0f485d51552 0x189c2d58aeb1006 0x209443488890956 0x15ac2c0858310f6) (w 0x189e3448773110e 0x21a60fe86b30eed 0x65a3c1c7830a55 0x2bda57ec3830292)) (q (w 0xf3257bc87d06b2 0x1fc0718b078586 0x22c1be87bf0706 0x2a4c0d28149010e) (w 0x704090872b0dca 0x2b5c33f865a9657 0x2cac3c38aa30b5a 0x2cae43d887d0632))) (q (q (w 0x1b6c596c7210795 0x2cc61c58949165f 0x19ec4398b2b10ea 0x48457b88770382) (w 0x109c55688030fc2 0x169443e887b104a 0x18042c085830b46 0x1dcc443856b1112)) (q (w 0x2a641b64aad8c4e 0x440058a149533 0x12fc32e4af7801e 0x2cce37281a49657) (w 0x17a40df808b0f0e 0x17fc2d687bf0242 0x18f456b82fb0fc2 0x109c43e85d51552)))))))) (q (q (q (q (q (q (q (w 0x15ac255858110f6 0x221c5568583104a 0x2bf45494b358ee6 0x1e1c39586e5079a) (w 0x11942d681c10bd2 0x2b5c16187e10bfe 0x21dc2ea8aa90c7a 0x109c5758803166a)) (q (w 0x167443e887b104a 0x12ac2c085830b4a 0x221c2b58627155a 0x2cbc0d046278ee6) (w 0x1264436846e955b 0x1ed4587486d8116 0x1a5c1e58721135a 0x2a4a34bc5ff0706))) (q (q (w 0xc1c53a4aeb829e 0x1c5452a836b0bd2 0x200c0db8a930dba 0xe0c1d183b710ea) (w 0x21dc0e0869694eb 0x109c43e87e114ea 0x1dcc443858110f6 0x199c3508acf0bfe)) (q (w 0x15bc5708583104a 0x15ae313888d0ad6 0x19142ff82c30f55 0x17a2313c5d50c7a) (w 0x5cc43a469794aa 0x2a841e588030716 0x15ac2bf887e8ee7 0x1eae28b8b248ad7)))) (q (q (q (w 0xf2a53ac78d0a45 0x267c2364afd8e56 0x267e30084270d1a 0x1afa34bc6970e91) (w 0x21f235fc601084e 0x15ac587c88b0cee 0x2cde3ac8526966b 0x1a443cf864d0a4d)) (q (w 0x18bc3a3846c8c9b 0x2cee1d686a09673 0x2cf62fe82930c51 0x1e2a59fc02d03fd) (w 0x2a4a304c6090e6a 0x1ebc347478b837e 0xbc41cf83d29683 0x2d16300862e9687))) (q (q (w 0x1a8430a833715ed 0x22143388a8b0d3a 0x2d260a481a0968f 0x19c4558cab10d39) (w 0x2d362ea8ad69697 0x19325a7c6110c7d 0x18d2326c54b02aa 0x149a5a8c3cf0d72)) (q (w 0x1a8a5a9c14f0a96 0x3e408a4b55867e 0x2bda5abc19b032e 0x7544e14af7910a) (w 0x2bdc1d8887716b3 0x200c2ec82c3052a 0x15dc1c1863d0c86 0x186434e869f08ba))))) (q (q (q (q (w 0x131e3a884c696b7 0xfb23a8c4270a45 0x1a8c5aec5750aee 0x17dc212852296bf) (w 0x2d8656885b1097e 0x27b234bc1fd0d2d 0xbcc57b4b6384b6 0x2d9e0ed83ca96cb)) (q (w 0x149a5b4c6010d19 0x103c31e4b6b897e 0x106431f4b6d8826 0xb0c1e74b6f8c86) (w 0x2dce17d864496e3 0x15400e80f310d1 0x11bc29485230bd2 0x26b43da846d003b))) (q (q (w 0x109c2ca876713e2 0x25864b0887490d3 0x196a5bac5b10bed 0x11142364b778cde) (w 0x13245684b798892 0xf4a5bdc88507da 0x10c42fb4b7d83ce 0x1ad43be4b7f8c1e)) (q (w 0x2dee2188b7a8efb 0x165a4ccc9990b2d 0x2bf43b84b819346 0x2e16212846e9707) (w 0xf843144b87810e 0x2dd42fe88450526 0xfec2e74b898b62 0x16c418d8a150472)))) (q (q (q (w 0x173c20985ca9717 0x2e3e109823a971b 0x2e4632e869906f9 0x2d625c9c17306f9) (w 0x115c4a24b958712 0x6825cbc5b116ea 0x10744c5470f8e1e 0x5c41bf4b99882e)) (q (w 0x10f400684ce9737 0x1ea608487a8973b 0x11bc2138951110d 0x106420787bf0116) (w 0xdfa5cfc4870966 0x181c3174ba184e2 0x2e8e2eb8a1e8c0f 0x2e7c2b54ba587c2))) (q (q (w 0x2e9e4ff846e973f 0xfb259bcb370341 0x16622b1c5670ac6 0x189c24385679706) (w 0x172401a823a8c4f 0xcc41914ba98b96 0x2d9425d432386aa 0x2d9631f863d04a2)) (q (w 0x17225d5c5df07d9 0x104456b4bad8bb6 0x13bc33a4baf8b92 0x24fa5d8c5d51602) (w 0x19d249fc4e908ba 0x18f25d9c3e30bbe 0x94457b4bb58c1e 0x2bdc1788876976f)))))) (q (q (q (q (q (w 0x2dbc1618251079e 0x2eee1c583ca9773 0x2eba5dec38b0799 0x1ac437a4bbf8baa) (w 0x18541d586a29783 0x19cc1d386a09787 0xdfc0828320978b 0x106433a432186f6)) (q (w 0xc5c1aa4bc787c6 0x1a34181862e9793 0x1da43d7876b143a 0xe94188837c8607) (w 0x18541dd86a29797 0x2f3e1ad8af6979b 0x2f462f082510c7d 0xf8c59a4bd38c1a))) (q (q (w 0xee41dd8af6966b 0x2f5e1c589c297ab 0x16525dac4b11769 0x22244fb84950ed2) (w 0x2f6642285d516c2 0x2f6e20e85070a86 0x2f6c43f843116e9 0x2b4442284e107da)) (q (w 0x2eba5edc885083a 0x11a45ed8bdd8b62 0x30c2cc4bdb961e 0x28743b4846f0c6a) (w 0x27dc22d84550e96 0x125421289450eba 0x22245c4884516c2 0x11a42d885d50bb6)))) (q (q (q (w 0x174444685430a3a 0x28c434840c3961e 0xc64138837a9463 0xe0c1c5887517bf) (w 0x2bdc3f081db1462 0x2f861ac835b10ee 0x16c45f1caf51751 0x1a1c330866b17c2)) (q (w 0x2c3c2a180c317c3 0x2e22061c88d17b6 0x2dee2ea85db16f6 0x14dc50a82730bf9) (w 0xd3457b865f099a 0x2be42e5823906ae 0x21f433d88730b62 0x2204061887f16f6))) (q (q (w 0x2c5c5ec40c3961e 0x2f74283841d108a 0x2b8250ac66708d2 0x1a1c2ed8845172e) (w 0x2204234851d142a 0x15945704a158cce 0x2e5e442884516f7 0x2f66208841d12a1)) (q (w 0x2f645edc5db0d0d 0x199c50a887f172e 0x2ba2061cb0f0186 0x191a50ac4950c02) (w 0x21a2323c61d05e6 0x21a62a184950c02 0x148a574c38b0c4d 0x21d44d683191656))))) (q (q (q (q (w 0x189c2cb838b0ece 0xd6443b87e103b6 0x2e925cbc543161e 0x19a428d8bdd882e) (w 0x19ec4398427172e 0x221c28388691112 0x2c3c43c88430c92 0x2204061888d10fa)) (q (w 0x1a845ea880290d3 0x166a5cbc53d0a8a 0x148a5eac3cb1346 0x26b449e8be589fa) (w 0x12542ca876713e2 0x17744448b9717cf 0x2ee45b24be98baa 0x1dc45ad861b0e56))) (q (q (w 0x11a45f385971112 0x76c1ad835715ee 0x2fa43f0835910ee 0x199c44384270a0e) (w 0x21f433d8873161e 0x2d6e44080c310d2 0x2c5c5b2c29d0d41 0xd6c57b8b5b0a7a)) (q (w 0x21f433d887306ae 0x220458788690cce 0x287c32387be90d3 0x2ce258bc487092e) (w 0x12543008be709f2 0x109c2e885d51112 0xc644a74b398a86 0xe2c4d688750a52)))) (q (q (q (w 0x165c51887670706 0x1f8443b850f03b6 0x2c3c343866106b2 0x29d449e494f8a86) (w 0x2ce44a74a7589ee 0x223443e867b10e6 0x2bf24a7c887084e 0x2b745f44b398706)) (q (w 0x253c333868710fa 0x2204587842710d2 0x174a434c0c3110e 0x1e643bd866507ba) (w 0xf7614386e90dce 0x1a343498245065a 0x1da450e87af0c66 0x180450a85950ed6))) (q (q (w 0x6824a7c649092a 0x191c57b4a15823e 0x253a323c7bf05f2 0xc645c9494f8a0e) (w 0xe0c1c58a1110ea 0x1f8443b81db0c4e 0x22244468b0f06b2 0x2c3c4218883129e)) (q (w 0x21f4446867b10e6 0x30c443886910fe 0x6a4578494f9102 0x384073838903e2) (w 0xa7c20f880314b6 0x15942b4893f0c36 0xb0c1c186a10d3e 0x1dc439583cf0796))))))) (q (q (q (q (q (q (w 0x2bdc0ed89850b2e 0xd641ad87e110ee 0x21cc4a7866706ae 0x2204442887d0cf6) (w 0x141c587886910fe 0x107e39781fc8353 0x2f52397c4e10a35 0x21dc43a81db0716)) (q (w 0x19741ac83190fc2 0xf8428d494f961e 0x141c341894e9423 0x253e43e867b10e6) (w 0x99a578c881092a 0x2a8c2f5838b0852 0x7f439587b50796 0x1bdc3ba87710ece))) (q (q (w 0xa1439c87350b36 0x21dc57b840103b6 0xd641ad87e10a36 0x192443c888306ae) (w 0x21cc2a8854d0a0e 0x2c3c0d4887d0cf6 0x221c3008881092a 0x99e57884e10186)) (q (w 0x10a61f083e70a35 0x220237bc1db0b35 0x191c322494f929e 0x253c2438497143e) (w 0x175433d88731612 0x223443e82671112 0x1cbc58788810186 0x2234133888917ba)))) (q (q (q (w 0xd5c5e742678186 0xa7443e867b10e6 0x99c3338ae10d42 0x6a658781a90a7a) (w 0x1f8443b850f0ded 0x1e544d0826786b2 0x12542e886010c5e 0xdf2323c5d51112)) (q (w 0x253e43a86f78632 0xf2c3b983830716 0x21dc3b881db0e56 0x2c3c1ac82670fc2) (w 0x19ec439849504cf 0x2bda3b9c88d10fa 0xd6c1ab8267162e 0x21cc32387731112))) (q (q (w 0x221c446887d0cf6 0x15945b28ae084cf 0x21cc1ab85db15ee 0x1a1c545887d0cf6) (w 0x21fc0d482670cce 0x2c3c44280c310d2 0x12545a240c39102 0x19ac18a865c8353)) (q (w 0x191e03e80dc84cf 0x18f43228611176d 0x21a630d869e8ee7 0x2bc61f6861915c1) (w 0x15aa543ca870cb1 0x2c5e58780c30bb6 0x10ca5adc40f0b91 0xfec4a2843d0be6))))) (q (q (q (q (w 0x11a44a885b11712 0x30c2b5862b07c2 0x1ed400e4433961e 0x1a343d689f1135a) (w 0x221c3008427133e 0x192442188790866 0x2c5c3438661111a 0x30c587856b0a32)) (q (w 0x76061857f10fe 0x1ac032829901c1 0x2e2420a8945087a 0x267e1f089510b62) (w 0x148c55184c1083d 0x1a343d689ad0f6a 0x267c4438601084e 0x19ec439835b15ee))) (q (q (w 0x192423488791106 0x1984315888d0802 0x21f443f86870cd6 0x30c2b58519162e) (w 0x1efc2458487161e 0x30c2bf801d0932 0x19ac3b98ba4803b 0x222425885df0d0e)) (q (w 0x146459a8885003a 0x760618b0f0ad6 0x284a219cb170865 0x24ec045899f8242) (w 0x7ac3df87e110ee 0x2e7a3dfc1b503d2 0x20943df85ab0d2e 0x1804213858310fa)))) (q (q (q (w 0x14643248433110e 0x1dd42a588030a7a 0x21e444185470e6a 0x2c3c061856b0802) (w 0x74446887f0a92 0x19ac3b98a1e803b 0x221425885df0d0e 0x15ac28c83e1166a)) (q (w 0x22242bf801c8867 0x760618b0f0866 0x74219c66717b5 0x2c3c061856b0a32) (w 0x30e1c9864c803b 0xfb202ec05d1481 0xa4c13e456b885e 0x1a5e11f89ba8c9b))) (q (q (w 0x10b23b9c4e3168d 0xfb239fc85b0e7e 0x1db431947bf9696 0x2c5e0af81a6943f) (w 0x1ad259ac3e30af5 0x2d8216ac2d505b2 0x2e2c32f4845908a 0x21fc29184bf15a2)) (q (w 0x2e242128435086e 0x2b4633d88730b62 0xf725a3c4cb07d9 0xcb43178633048a) (w 0x1cd43cd8664848b 0x914196849b07bb 0x221c30086930d1a 0x210c43c888315a2)))))) (q (q (q (q (q (w 0x2224324801d10f6 0x28743b389ad111a 0x1e6e3b487af0ed6 0x1a3419684db07b9) (w 0x189c43b432d8d26 0x29162528a4489b7 0x129e1f684a71745 0x129c57b84a51431)) (q (w 0x2c941ad835717c2 0x221433d88730baa 0x252c3b844a5911a 0x22161288644894f) (w 0xe0250cc1e107a5 0x1d640d34b4b863a 0x29be22b8a6e96c3 0x165c3b389ad15a1))) (q (q (w 0x2b7400e887b10fa 0x25842f54ad190fa 0x2afc2d6814902be 0x1e6c26984d9150e) (w 0xe0c3308245093e 0x28743d786930d1a 0x1d9c3b587690f6a 0x21f442188830b2e)) (q (w 0x2224300864910fe 0x2b444438add111a 0x16142c4882510fa 0x2112122c01d10f6) (w 0x7443d84a517b2 0x2b742cb8767135a 0x16b412d85ee89a7 0x148418c8a950702)))) (q (q (q (w 0x25240d088750292 0x1dc437284bf0a02 0x19ec43987670f6a 0xe0c1d084da8f37) (w 0x200c43a831906fa 0x2afc5a9814902be 0x26b433d88730f36 0x221c44685970ece)) (q (w 0x21fc587824509a6 0x21f42c488250b0a 0x134e440801d10f6 0x21f426985070949) (w 0x2c3c122801d10f6 0x20944408ac11102 0x91600e887b0b12 0x196454384e10ee5))) (q (q (w 0x253a252c6670b62 0x21cc0a48acf02be 0x165c3cd867b157e 0x9142528b0e89a7) (w 0x129600e887b0b0a 0x129456e84d3110d 0x209443e8881161e 0x21ec2c2887f0b12)) (q (w 0x20945608245003a 0x220400e887b0b12 0x12963b6859a848b 0x1732269c23915fd) (w 0xff42e644db8472 0x161443f47738472 0x914440888d0a86 0x1aca3cdc01d10f6))))) (q (q (q (q (w 0xfe45d6480382ba 0x210e124823a904b 0x199c439835b172d 0x1e6c587887d0cf6) (w 0x161443f8881048a 0x18d2122c01d10f6 0x128c541879b8eda 0x21d64bb837c908b)) (q (w 0x21ea43fc9b106d9 0x76122801d0b02 0x2ca2122c66f0d41 0x118c31e48818f62) (w 0xa6434f488387da 0x128c50f8a82910f 0x253e3cd859a9113 0xafa4b0c1550a4d))) (q (q (w 0x150c5eb49b1846e 0x2b0613a837e943f 0x2b3e23884f90b35 0x270a568c55515c5) (w 0xe0256ec3990aaa 0x26945de4ae384ee 0x73c3f14aff8a86 0x2d962d885fc961f)) (q (w 0xaf25c4c3930d25 0x129c5414b8b84b6 0x19dc4524a8385b6 0x2e5e35c8a609727) (w 0x1aca5cfc95d0555 0xf2a5d1c15702b6 0xb243574bad872a 0x2b415e4bb7858a)))) (q (q (q (w 0x5640ae86b09773 0x16644d78524979f 0x15c42b683ec8a4b 0x2f562a28b948adb) (w 0x82a5ebc3850795 0x21225f0c2c50592 0x212644f8011001e 0x210e01682b31085)) (q (w 0x1962424c00b1091 0xdfa275c4eb09c2 0x29c15f4be7875a 0x2fae09087e297d3) (w 0xdfa5f6c2ed0579 0x16c42754bef84ee 0x171c31d82be97e3 0x2fd617082bc97e7))) (q (q (w 0x1a825fbc4e1099d 0x28fc1604bf98666 0x2ed45344bfb857e 0xbb415f4bb58a2e) (w 0x2ffe11685ca97fb 0x148a569c4e115a5 0xdea600c597135e 0x116421e4c03862a)) (q (w 0x11ba602c5fd0bf2 0x227c42449f393e6 0x301e58788049093 0xdf2593c2ef164d) (w 0xebc4244c09863a 0x3e40cd4c0b8766 0x108401140f9832e 0x2cf2606c0e704b2))))))))) (q (q (q (q (q (q (q (q (w 0x196a59ecb750b62 0xae2607c3150cd6 0x4141bd4c11845a 0x3409d4c1386fe) (w 0x305e0a781a2982b 0x258a60cc1d30ffd 0x12ea4b1ca6104c6 0x261c1e64c1b88aa)) (q (w 0xa5419983c2983b 0x30860808202983f 0x197c32c8335063d 0xb6c5cb8bbc9847) (w 0x173c127823a972f 0x76c3f74c258b92 0xe240e883cc984f 0x17f432685f683a3))) (q (q (w 0x1e063c085ec8c9b 0x1f0a20ec41d0b99 0x141c3434c2985a2 0xaa2616c6611857) (w 0xbc2e7495d92ba 0x286c1f64c2f805a 0x4d4099899c9863 0x30560038c149867)) (q (w 0xda261ac5d50b95 0x1a8a61bc309071e 0xa840074c398c3e 0xdc429686a09877) (w 0x2a1c4c185370bfa 0x199c32d86590212 0xeac34f4c3d89d6 0xcc42df87a10c2a)))) (q (q (q (w 0x30f454586871306 0x199c32d86590212 0x17e422c85fc987b 0x23404d87ba88b3) (w 0x20bc04487c8987f 0x126431a4c41987e 0x12544f9859a9887 0x31161678a1293e7)) (q (w 0x204a623c19b0301 0x71c3e24c498732 0x2032625c8c91056 0x3136456882f029a) (w 0x2cf2627c5550b2d 0x2a1c29b857f1422 0x28462758659187a 0x1e841f682511435))) (q (q (w 0x17f460782710b82 0x2dfc29b89830bee 0x4242758a11150e 0x17e2508c65b0cb2) (w 0x19ec47c4b7f8c22 0x2a4c3dd4c519132 0x128c37287cb0f6e 0x150c55e85250ec2)) (q (w 0x2744483452598a2 0x23ea292c52518a7 0x14944f44c558cf6 0x228c33d8a028a4b) (w 0x66c07081b50a4a 0x16242e78181004e 0x30bc2c0847507fa 0x5240378203087a))))) (q (q (q (q (w 0x109425f8c3d06fe 0xa6414f829d0bfa 0x13244298b7f0bf2 0x9c422c83ed09ce) (w 0x260c54583310f42 0x1a1c2df865b0212 0x2a1a292c6591422 0x14941f186590a6e)) (q (w 0x1e844c182710bfa 0x1a1c2df8a8b0662 0x196c32c81091422 0x284624a846e8a4b) (w 0x315e461809b1055 0x24a4007800b0e85 0x3c005884c98b3 0x1e34237484d916e))) (q (q (w 0x7fc15c478d8a52 0x316e007800b0402 0xaf415c8067167d 0x2136008884c967f) (w 0x2cfa62ec17906fd 0x4462d4c5f9826 0x317e62f837e98b7 0x20e462d8c6184d2)) (q (w 0x2c007873698c7 0x1d1c2374c659072 0x446324c6794c2 0x444284c659072) (w 0x9a413a800b18d3 0x3c6344c6b919a 0x2cfa634c8cd0016 0x2cc4284c6d85c2)))) (q (q (q (w 0x191422f8a3298df 0x2bc6374a338c7e 0xe04147837c98df 0x31ce5c683fe98e3) (w 0x172a63ac5b10b9d 0xcdc1bd4c778b62 0x31ee1288c1098f3 0x133a63ec3ab0641)) (q (w 0x1a8432e8c7f89c6 0xb041368bfa9903 0x321630a85f89907 0x321e1348a4d06fd) (w 0x31e25c2c9f11709 0x128c4794c798662 0x151440f4c89892e 0x5d44314c8b8a86))) (q (q (w 0x1912646c8b302f2 0x27c42374c8f8962 0x324e306863e9923 0x11ba64ac42708d9) (w 0x2bc0094c97884e 0x166a009c0b30156 0x5ec1bf4c99892e 0x20442aa89149937)) (q (w 0x199c34f4c8b9916 0x3942308084993b 0x2343e0408581ba 0x32862318624993f) (w 0x328e350869f04ee 0x3012652c5d10b95 0x19845954ca784ee 0xf942df8ad69953)))))) (q (q (q (q (q (w 0xf8c2be4cab8b7a 0x322c5104cad87c2 0x322e2d68ca49443 0x1972657c5ad0bd5) (w 0x20ea658cc09020e 0x32843504cb38c02 0x9dc5194ca18d3e 0x14d463f4cb58572)) (q (w 0x32e62bf84ce996f 0x2fa265dcc2f1361 0x2b8441f422b8456 0xfb265ec8310cee) (w 0x12e265fc4ad0966 0x18de22f84190c6e 0xc60158031057d 0x15ea660c29318c9))) (q (q (w 0x2d7422e89bd0aca 0x86463144ef89de 0x318e14e82990426 0x12ea661c26d16fd) (w 0xa6415c4cc587ce 0x12542cc4cc78526 0xafc03482809993 0x84c666cc7b1997)) (q (w 0x2e92667c2510496 0x20fa5d2c3e30962 0x334641886670cee 0x1e463068b550f21) (w 0x2dbc14a8cd10d3d 0x13bc3514b558c36 0x15142b344ef8d3e 0x159e415883503aa)))) (q (q (q (w 0x20ca668c5d50c7d 0x1a6465e45678ace 0x159a34cc83909de 0x1a6434e8b1b0aca) (w 0xe0c1dd83b50ffe 0x186c41c848709de 0x159e5aa861b1642 0x1a6633983a70d3d)) (q (w 0xd6c41f8679104d 0x221258dca8b0cce 0x20e449f88858bc2 0x76c3ed4b1b9636) (w 0x32f61ad89cc96ab 0x3192669c3571399 0x209a58dccd31636 0x32f46324cd58cf6))) (q (q (w 0x19cc19b86a0997b 0x2c6e58d8cbd19af 0x14a265ec4271065 0x12d41f64cd9884e) (w 0x33761dc86a099b7 0x1c1c0fb8209061d 0x6c07886b10dea 0xaa4155836906da)) (q (w 0xf2439089530e26 0x1541b646f584c6 0x1c1e4a987130556 0x98c1e486f50e42) (w 0x1c1e13187068deb 0x20ca66fc2630bd5 0x73c3ed4ce18a86 0x343264ce38ffe))))) (q (q (q (q (w 0x3194117822d063e 0x196432f866b15be 0x16145fb4ce58b62 0x8bc66a4ce78212) (w 0x339c32d866b18ca 0x20c42d8845919ca 0xfb42178b750c2e 0x196a674c83917e2)) (q (w 0x172a673c65919ce 0x16c4673867f19d2 0x319233fc3f907fa 0x16c43358ce795ea) (w 0xf9c2c28a8699d3 0x2be46324ceb8b62 0x33ac59e8c3d0626 0x2c040848737086e))) (q (q (w 0x16c433f8ce90cb6 0x10bc5a3467f87fa 0xa4c1398b750e6e 0xfe41fe88390cfe) (w 0xfb426587368cff 0x19fc2fe8459086e 0xfe41fe85b11072 0x2d1e2ee85ca8cff)) (q (w 0x2dd430b8ce518ca 0x19ac1f68459085e 0x20e433f86590cd2 0x19fe1fc83fd0b62) (w 0x1ffa672c3830331 0x2b9c14f829d0332 0x33a642085ff0c52 0x10c41ff8009099d)))) (q (q (q (w 0x10e439b4ceb87da 0x339a5cecb9d099a 0x2e745ba85fd0526 0x19fc2d883e107f6) (w 0x3302676c66b0cd2 0x2b5c22c8b750bba 0x20e467683ed19d6 0x19ac334867f0b62)) (q (w 0x8b456f827c9983 0x31942ee85cb006a 0xc6c39b4ced8b62 0x1a042e58ba9006a) (w 0x1164676821304da 0x19ac334883907da 0x3352676c5b10cbe 0xfec41887370636))) (q (q (w 0x16c4660865f19da 0x196c1898cd49983 0xf9c21e4cd58b62 0x320c3268ceb0a6e) (w 0x1492675c5b10cb2 0x33546328ceb0632 0x30bc01a8ad70bba 0x424418873707f6)) (q (w 0x20e466086590cb6 0x27b21fdc67f0b62 0x2be46328615130a 0x199c61e865b0626) (w 0x176c1ff4cc18b62 0x1c32c8bf70d0e 0x9cc2fe8439001a 0x335633f85b107f6))))))) (q (q (q (q (q (q (w 0xfb4675c34d1719 0x9cc22c8cd50cd2 0x20e41898af918ca 0x319266ac5b107f6) (w 0x176c57a8be318c6 0x2b7c2fc845907da 0x20e4334866b063e 0xfec00680070b62)) (q (w 0x16c466a852519aa 0x17f422c8b9c99ab 0x197c1fd80070cfe 0x19fe2d88cd509ca) (w 0x19ac33f827319cd 0x16c41fd8cd50cb6 0x309457d8c6487f7 0x93c003827904e6))) (q (q (w 0xfec4a885b10b9e 0x42411b87368cff 0x303c32c865b04fa 0x16c42e782190cd6) (w 0x25425cec67f07f6 0x1cda66ac3fb0d02 0x339e084876f8ede 0x19fc6738cd50cb5)) (q (w 0x93c5ce8c6504e2 0xfec4a885b10b9e 0x2418d8c2499ab 0x1a8a3b7c5cf0ede) (w 0x335432f4ce78a7a 0x9c433f826d0ede 0x173c1278b9d18ca 0x19fe1fd89510b62)))) (q (q (q (w 0x86411a8c63063d 0x1dbc0378ce8973b 0x20cc4e683191052 0x19645ce84c909ce) (w 0xfb4334885309ca 0x20e431482190bb6 0x17e41fd85cf12a2 0x19fc2fe842508b2)) (q (w 0x25442ea8cc10b62 0x176c1f6476f87f6 0x42432c8669173b 0x11641fd89511072) (w 0x1dbe3b785b10cfe 0x11643b784e51739 0x16c41fd89510cfe 0x1bc0c143fb9072))) (q (q (w 0x2d741dd86a48cff 0xf8c1f384bc8edf 0x318e2138932973b 0x33063f5850f11cd) (w 0x335648d850f0fed 0x33a63fd850f123d 0x33b615f80690571 0x33be1af835d18c9)) (q (w 0x1f6a678c3fb107d 0x6dc50a4125824a 0x16f41168c5a942b 0x16fc28d868699e7) (w 0x33d61f285c307d6 0xdf41bf82751841 0x1bac00181f69843 0x174c3bc877b0de2))))) (q (q (q (q (w 0x20d2001c5b70482 0x1de64ba87bb03ba 0x25d617b82f11091 0x33de17782f51091) (w 0x225a67cc09b1129 0x12542cd4beb97d6 0xe240ea89a699f7 0x1de63bc8c4a934f)) (q (w 0x16ca3d0c0110f41 0xf945d945b38b7a 0x2bae0db8aea9767 0xf72263c3d9098d) (w 0xf5c39f43dd8b76 0x1cfe0ea8adc8b77 0x28ba3b7c21b0edd 0x1c05e4a2f8426))) (q (q (w 0x2409e40bb8176 0xc7465840bd8272 0x4f62c38c808273 0x213256ec2930c49) (w 0xe64518484d916e 0x25442d88a9e9897 0x320622f84ba953f 0x1f5a658c9a10b2d)) (q (w 0x203267ec8f7092e 0xa0267fc7b9092e 0x340615c8ced0526 0x10f2681c42112f5) (w 0x17044a24d0588aa 0x34262de8d0787d2 0x342e2df85c10c7d 0x3436099831b06a9)))) (q (q (q (w 0x9ac1074d0f98de 0x3446189831b18d2 0x2022689c6010bd5 0x1c413e4d15839e) (w 0x26ea68bc5f90bee 0x1df42e9410d821a 0x26ee27981148efb 0x34663e7849911d5)) (q (w 0x18a268dc1d90fb5 0x173a68ec5f908b2 0x109c5364c7398e6 0x19dc47d4a6d884a) (w 0x3486213852a9a3f 0x602691c4270bdd 0x109c5d34d2581fe 0x1086210804a974f))) (q (q (w 0xdf2693c0ff06f9 0x17c431f47a58f4a 0x34ae30d86a29a53 0xdea696c29306f5) (w 0x81215bc2b7069a 0x16f4005800f0022 0x34c612d837a9a5f 0x7fa699c3110f41)) (q (w 0x1bc0c04d358022 0x317a69bcc1306fe 0xea46994d3984ee 0xb0269dc38106fe) (w 0xc641bd4d3d814e 0xde60b683789a7f 0x1db62cc876d14c1 0xdea6a0c2d50e71)))))) (q (q (q (q (q (w 0x15cc0c04d438706 0xe040338a4c9a8b 0x352611982c09a8f 0x33b26a3cd4706f5) (w 0x17fc3184d4b852a 0x353e52487889a9b 0x354668e82990bf1 0x1a426a9c22f18e5)) (q (w 0x1eb4654c5271952 0x19dc4184d558ebe 0x35661fd883a9aaf 0x5543c64d5b907e) (w 0x31ec6974d5d884e 0xd746974d5f98f2 0xd6c6974d6186be 0xe9c1be4d6386ae))) (q (q (w 0x359e2c083fe9acb 0x35a609981350fbd 0x1f7a6b5c98d0791 0x2c3fa800f0022) (w 0x140c0d24d6d8fea 0x35c63d4865c9adf 0x304a54eca9d0d41 0x2c1004d7384d2)) (q (w 0x2c42b4d758022 0x215e4778011001e 0x25bc6bbc14d1021 0x1e044b84d798346) (w 0x17545d4478184c6 0x23ac21389089af7 0x35de0af8d769afb 0x1d0c1ac86791091)))) (q (q (q (w 0x27ac00780110016 0x186c69785c10f42 0xdea6bfc35f06ba 0xa8c6bd4d818746) (w 0xd741af8d2f06b2 0xbac6858c5a9b07 0xd7c1ae8d8315ee 0x360e33c889695ef)) (q (w 0x23447a4d85920a 0x3626178863e9b0f 0x4be097811f0fd9 0xed434f86811b11) (w 0xdba57bcd7f15ee 0x98c450470d8e1a 0x2c4314d7f911e 0x1eda431c00f0022))) (q (q (w 0x20a0e9c1d3039e 0x1860cd819500c2 0x36260aa815f0ffd 0x22ba6c5c14f100d) (w 0x36363f288290242 0x2252097c12f17d5 0x1f3a5f5c8a1192e 0x218a6c7c1bf0386)) (q (w 0x4462c48639232 0xaac4d4846e9233 0x23d433b88e69353 0x3646254864498b3) (w 0x33246c9c09b12b1 0x365e04d84729b2b 0xf4a6ccc14d1429 0x9c46424d9b83c6))))) (q (q (q (q (w 0x367616783cc990b 0x19026cfc1c10fe1 0x7041e54da18952 0x18a623286289b47) (w 0x369616680891425 0xc3c33287090f39 0x15a4350430f8652 0xca648388f9101e)) (q (w 0x1c2633c867b1209 0x1e762e185bf0d0d 0x30ee034805f1875 0x24ee52e893b11a1) (w 0x337a52ec25105fd 0xc6432e4da78c02 0x36ae0558bec9b53 0x14a26d6c2ef07a5))) (q (q (w 0x8d4663487f90fe 0xa7c14c80e29b5f 0x31407187ca9b63 0x65a062c1b5090e) (w 0x2ef44834db38a7a 0x1dc4407872b16ba 0x23fc29e8599134e 0x36de04481a29b6b)) (q (w 0x2244184db982be 0x36f62a687349b77 0x2ef2303c49b0c0d 0xb943714dbf946e) (w 0x153439c4dc185be 0x150c47c4dc38aa2 0x15446de4dc58d22 0x371e16a87769b7b)))) (q (q (q (w 0xaa4155801b03ed 0x192c24f841e9b93 0x1a3c53085510a9a 0x1c9c3d78a1d14be) (w 0x166a20fc3cd0e46 0x192e24f862f081a 0x20c220fc601083d 0x26c4184dcb825e)) (q (w 0x153424a8a409b9b 0x351a520c5430aa2 0x192c5204d4784ea 0x28744d08a5f14c2) (w 0x1c8c39387290f5e 0x2672520c601079a 0x21c0624dcf82da 0x37460e087ec818b))) (q (q (w 0x1bc635786f11b91 0x12546e9c58511cd 0x375e28389549bab 0x1c226ecc12f0349) (w 0x28dc47d4ddb8b62 0x2d8e2ff8b629bbb 0xaf2227c44f0c15 0x150c2cc460b84f2)) (q (w 0x37866178c729bbf 0xfda6f1c6b31b85 0x203a1fbc6b30e7a 0x57c418473d8aaa) (w 0x26c0d14de591f2 0x8cc15f4de79062 0x37ae6ed865a9bd3 0x1c846f6cda30fd9)))))))) (q (q (q (q (q (q (q (w 0x37ac44b4def8e26 0x56c3534deb9202 0x37ce6f783689be3 0x37ca6fac8c50716) (w 0x2d1a6f9c905061a 0x37de2d88b47845a 0x9b46f5866b0dc6 0xc346fa4deb9202)) (q (w 0x20c444b8deb120a 0xa4c5194deb84b6 0x240c5018df599a2 0x2c045ee872e9bf3) (w 0x2bf43c3472f9206 0x37ee30085eb17bb 0x1a242c681c90e5e 0x1732397c5e504b6))) (q (q (w 0x28fc15880071ace 0x240c5018df9174a 0x1cac6f64a3f91fe 0x18042f587871acf) (w 0x16b439788fb147e 0xe2c344865b0cba 0x179412d8831118a 0x1b8a397c8af1bd6)) (q (w 0x37e451fc2e705c2 0x371c4bc4ded9206 0x1ed461b85eb03fa 0x1ecc3d6872b0d7a) (w 0x19ac6f686010d1e 0x216447e872f0cc2 0x23141c58689112e 0x22bc6f585e504b6)))) (q (q (q (w 0x225c12d8df30c92 0x20c445788c50716 0x23e40af8abc8e5f 0x11ca61bc425086a) (w 0xfbc1e5846d018a 0x239c4a8872b13e2 0x1ecc3d6829f0532 0x1a3c37188250bb6)) (q (w 0x19ac2ff842507da 0x17f42728df70cc2 0x376c29284590bf2 0x23141c5889711fe) (w 0x23e26e3cd851202 0x189c2a18deb8b0a 0x150c02e4ded8392 0x37ec32585510a9a))) (q (q (w 0x240c3008a5f1546 0x23f446c84691bda 0x375c580405d8392 0x1a3c3e58661092e) (w 0x2c8432285ff05da 0x28fc6684dd78baa 0x1984335868f0bfe 0x121c4aa85071602)) (q (w 0x30b44aa4dd79bae 0x6a424a868f0ba2 0x6a66eb89030c02 0x16b430086a90cb5) (w 0x239c6f6805d1206 0x1ebc50e89a10352 0x1c8c39387290f6a 0x23ec0e483cb0e42))))) (q (q (q (q (w 0x1a3c6b387b280bb 0x1b6c6ec4c2d8cc2 0x1f2c39081c50116 0x323c16182ed12f2) (w 0x359e47f85d50f56 0x17a26ecc12f0341 0x23e40af84270f06 0x19742d684bf0afe)) (q (w 0x180461686010cb6 0x16044738d671206 0x2314418838b00ba 0x22bc3978d851b8e) (w 0x1cbe313890280bb 0x1fb23c1c2db1885 0x33243974c2d83ae 0x1cbe1e587291342))) (q (q (w 0x359e32f84e5099d 0x239c1c58a370e5d 0x160c47d85430b12 0x174462858711f2) (w 0x4bc4a4405d915e 0x149c3b086e51b8f 0x37b60af865f097e 0x37ce26a840907b9)) (q (w 0x16642cb83090886 0xdac55e85270d22 0x1c544fb87af0ece 0x37e62a186dd0db6) (w 0xdac38c87131aa9 0x150c6fc8949068e 0x1b8a6aac15f0c92 0xb8c16e8df986ba)))) (q (q (q (w 0x37f63d584b09bf7 0x32a63d789f71951 0x28946ffc3b30dc5 0x152c40781eb07a6) (w 0x96c6fd8c111952 0x57c36e871506da 0x225c6aa88fb1b8e 0xc2c1b74d5591b2)) (q (w 0x240426385e70617 0x10246ed84d5065a 0x37b429385970886 0x23642a18abd0b32) (w 0x225c0af864911fa 0x7ac6fd83d28bcf 0x27dc38a85e711f6 0x1b6c3b386dd0f5e))) (q (q (w 0xe0c1c9880f1b8e 0x179e41888f91aaa 0x68c1b680871715 0x355604382be9717) (w 0x28941d9824b0dc5 0xafc3e581e707a6 0x33326e3c0870116 0xecc3718df7045a)) (q (w 0xec0644ded875e 0x370c3618ba300ea 0x16642cd84030aa2 0x1f2c142849708e2) (w 0xd7c1ae81e70dc6 0x1d2c3b38ded07a6 0x260437086db0d8e 0x203c6fd87ed1b8e)))))) (q (q (q (q (q (w 0x23f446c814d02b6 0x174457889710b2 0x15441ee868e8077 0x145428985990bfe) (w 0x2e43a284971876 0xf4c1ae81e70f96 0x23fc46c8ded0fda 0x100e47386491062)) (q (w 0x112c20484df07b9 0x1a4c2cc81890d22 0x203c225c5550b2e 0xae460882370806) (w 0xdb4184825b057a 0x1c543d7876706d6 0x376436e86db0dae 0x23ec473803b1bf6))) (q (q (w 0x225c46c857f0b0a 0x1742f386491062 0x14c03a4309915e 0x82c361803d0192) (w 0x11bc6de8dc30aa2 0x1d1424b85150b32 0x1f2c363874b0ece 0x79c3f686e10db6)) (q (w 0x37ec6e383d30346 0x161447d88e70076 0x216447e88d90afe 0xe441c1880f00ba) (w 0xc244578393071e 0x20c402e88af0bce 0x1b9435e8b8a8077 0x28941af8dfe807b)))) (q (q (q (w 0x1d60f5805387a6 0x1c22064c3af1bfd 0x1fb201dc8970076 0x26cc0d343098386) (w 0x1fb2201c36d075f 0x179e17487cb037e 0x1b0e0af857f11f1 0xafc12d80870805)) (q (w 0x32412586c30572 0x1fb409781b7101e 0xe0c18488fb115e 0x17441885e707a6) (w 0x17201dc03b036a 0x128c6ef47459bf6 0x32a424b89b69367 0x162447c8a7d11ce))) (q (q (w 0x203c1c985550b0e 0x36f647d87cb136f 0x371e0f281e303c2 0x293405585831b79) (w 0xd7434480530782 0x22bc01d8dc707a6 0x225c384805d0e8a 0x371e0da80529b7b)) (q (w 0x72c52680ab0f95 0x1fb46e3880f0782 0x28941e9803b0d12 0x1746de81b50e8a) (w 0x24046ed8d508077 0x1a240d48dd700bb 0x96c15d41a99ba6 0xd2c1b480870442))))) (q (q (q (q (w 0x1b6c3858713034a 0x1fb40978da30e42 0x1c2e1c582bb912e 0x1c8c3d781a9112d) (w 0x1ca44d08727143a 0x57c47c836904b6 0xf34390871306d6 0xec183838b0586)) (q (w 0x15fc47d41a9915e 0xdac0af88f90352 0xb0c1e687210e26 0x22bc1c5803b060e) (w 0x22bc3f681c10e16 0x20c4462803b060e 0x23120d4c8970e12 0xe2c397470b946e))) (q (q (w 0x1624473472f8a86 0x161c47c872f0e8b 0x160c47d472f918a 0x6a4457872f144b) (w 0x6a60d48a250e16 0x3a400c84091471 0x1a44226805109be 0x68c0d085970b32)) (q (w 0x26843d6818b0312 0x1c6438986d90d76 0xe4c0a6855506d6 0x1461748b7c8033) (w 0x14a074c1091305 0x2aa2226c2e903ce 0x121c251890305d6 0x57c2a1870e8e17)))) (q (q (q (w 0x320c110834a8e5f 0x3437186b70172 0x260c19886df0012 0x1614473808b1302) (w 0xd7c385872f11f2 0x1fb444b844d0f96 0xc2400c880f025e 0x2164457803b060e)) (q (w 0x20c40d488d911fa 0x1b0c3c981a08033 0xb7419886e2889b 0x1132385c3d305c6) (w 0x7ac097870b0706 0x6a401d8307115e 0x1cbe00c88fb1062 0x6447d812f0899))) (q (q (w 0x1cbc40783931062 0x113601d8307115e 0x1d440781b70fd9 0x6447d844d0bce) (w 0x32200cc1a91062 0xec0f0870b06be 0x112a03ac0190352 0x26843d681890216)) (q (w 0x32638c87130db2 0x161c47c8a7d0f3e 0x23640f288fb0aaa 0x640d4803b060e) (w 0x1924457880f0726 0x24020f2c0750fda 0x125c47c8d5d13da 0x239c2c387cb0aaa))))))) (q (q (q (q (q (q (w 0x162404380ab11f6 0xa3c14e82bd0b06 0x1c2c19983c105ba 0xec457868903ca) (w 0x1d440780190352 0x1fb203ac8970e12 0x23ec05587cb03b2 0x40408285830366)) (q (w 0x6d43858333063e 0xec0d4801900ea 0xee41dd86e28033 0x1d64d283ce8077) (w 0x6a615f84830b9d 0x79648382510075 0x18cc2cc85ff19cd 0x1c9c3948a1d1342))) (q (q (w 0x112e33386a08783 0x3502226cb6b0cb9 0x27dc22645e78936 0x1b665b78564889b) (w 0x2caa385c52d0cb9 0x794225472f8cce 0x252447c856903cb 0x241c1e787210db6)) (q (w 0x1b6c50a479f8586 0xe240a683c70e42 0x20c4161879f101e 0x92c15f43c7912e) (w 0x1b6c0d280870f3f 0xe0c01d83cb0e42 0x260e4628019120e 0x57c4a4844d0db9)))) (q (q (q (w 0x1a8429e856911f2 0x241c45789830cce 0x3402226c12f0032 0xf1c226498399e6) (w 0x23143f68831025e 0x368a226c8af0032 0x53450a86db0e42 0x1fb4226880f0712)) (q (w 0x20c44628897115e 0x2cae2a28960889b 0x24125b5c61b0dc5 0x22bc183830d089a) (w 0xf1c384444d912e 0x225c3f68831025e 0x241a15dc8310576 0xaec1c183c78896))) (q (q (w 0x22bc00c844d118a 0x28e215dc8970e12 0x323a5bec4d50886 0x15c5be4ce78bbe) (w 0x165c2cc81270256 0x68c1b78b0d0a4e 0x1c4c4d689a10342 0x57c39087290db6)) (q (w 0xe1c26a86968257 0x110c293834b0b2e 0x1d9c6d18bd7079e 0x4ac38789f70d6e) (w 0x2a5c36e86df0db6 0x100447d815f1292 0x15a45ae857311f2 0x216447f88fd11b2))))) (q (q (q (q (w 0x1e4c6cc412b8a7a 0x4ac4078389029a 0x113415d87ed025e 0x644838897115e) (w 0x20c46e88831118a 0x794483412b918a 0xee41dd898283cb 0x27ac57086a11bb6)) (q (w 0x6448388970cce 0xc1c186890503ca 0xaee00c8897115e 0x225c384801903c9) (w 0x1a84608803a83cb 0x22bc1b4866704b6 0x7943848019120e 0xaec1e587210e26))) (q (q (w 0x28920f2c8c5112e 0x6ca15dc7ed03b6 0xaec0f2430d822e 0xf1a0f2c8c50256) (w 0xe0c44b87090032 0x13b40cd41e583ca 0xa7419b83bc8577 0x241c44b870915c2)) (q (w 0x33220f2c1e50032 0x112c38443879706 0x241c44b81e5077b 0x125c03a41e58032) (w 0xbb41e3c7cb185a 0x376c543444d8586 0x19cc34f86250e12 0xb7c172803b0dc6)))) (q (q (q (w 0x15d42bb844d078e 0x1f2a1e3c2c30a7a 0xe1c24b890305da 0x203c1c481d5134e) (w 0xe1e29e82c3078e 0x286c5b786950d0d 0x17fc56443c78bbe 0xe0c1c2877d193a)) (q (w 0xf3c1e5828705b2 0x1dac384872b143a 0x216447e8cc90ee2 0x10041e38903146e) (w 0xb6629e88ff16ba 0x2cac48283070e5d 0x1c4c4d68a5106d6 0x29f41c481d5165a))) (q (q (w 0x23ec1c382d9101e 0x161c2c188e711f2 0x231409581e50b12 0x644838897115e) (w 0x95c6498cce8257 0xb6656c864283cb 0x1b8a0f2c1e516d5 0xec41da838586be)) (q (w 0x4ac00c8907070f 0x241c44b83bd078f 0xed437143bd8032 0x57c251870e889b) (w 0x15a40f388f90f96 0x2ee2276c8310a7a 0x125433388e7130a 0x5346c1870f120a)))))) (q (q (q (q (q (w 0x4bc276880f03de 0xf4c1af835d0dc6 0x23ec1848dfb078e 0x4ac57b8903115e) (w 0x241c1de88310a7a 0x16841e943098032 0xd7c1ae86e305ba 0x644838309070e)) (q (w 0xaf2184c3bd0256 0x1c2433381ad130a 0x37ec1e9835d0dc6 0x4ac184838706be) (w 0x6644b8019120e 0xb3c1c5841f1b4d 0x2e8c2058dc28257 0x141c04a8955028a))) (q (q (w 0x2c0431389810342 0xcec52e87ed025e 0x216447e88d90432 0x1c9436687210db6) (w 0xb0c5de87291342 0x21f4462838b0392 0xd144c44309912e 0x27b448082630552)) (q (w 0x1b8c14c828d1b0a 0x21f444b82510612 0xb0c5de872112a6 0xc2646288310392) (w 0xaa41c3c34506d1 0xc261848906877b 0x255433085071601 0x19142ff84870d1e)))) (q (q (q (w 0xf1e4818a0319a2 0x376c292868117c5 0x26841e3812b1202 0x1c8c39487b50f5e) (w 0x23641e58d850e42 0xe2c43e889711fa 0xc2446288310392 0x239a095c90711f6)) (q (w 0x16b466f43098136 0x9445da8d7b1202 0x17fc34786610d0e 0x280c3d584b11642) (w 0xe2c43e88ff1206 0x96c131805c883f 0x1ebc20f862b077a 0x1c244a987130f6a))) (q (q (w 0x225c5de87210e46 0xb0c483838b10fa 0x4ac41888c51ba2 0x323a02ec019115e) (w 0x23fc4818a030f56 0x14942ff86a8883f 0x24046ed84ed93da 0x1ebc1de825b04c6)) (q (w 0x1c8439189530e26 0x1c2420f82cf177a 0x1746e8838b112e 0x21f44838831118a) (w 0x17600c88af0256 0x240a095cb670fd9 0x2d8c347441f859e 0x254c38987af077a))))) (q (w 0x36fc1c587210e46 0x280c5f145778e12 0x14943308577059e 0x21f448387091bb6) (w 0x577912e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3874194599633979097127),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,788217355763310608),(12,102266796630102),(14,1425454),(17,62871522110316105037914252),(24,96768768532615),(29,1139514620849135702),(30,1072109273213833035960054702106),(40,869298093920854161),(41,869291495844454486),(46,9298023806544865640534),(48,544755279439118145865691332752),(58,3579082725450198679584),(66,435806883542358030672054009992),(93,927837191354318991),(94,12215107735),(97,940939013525403965817992208413),(98,6493884465178030120975),(100,428776553820251486266007011040434357223449),(116,116010960470195),(124,8117414157133615882380),(134,136125575894832257351907518491613175422997),(146,711616573571579927),(149,1441205212844400700),(150,8296213655892576140887563882840074),(151,12214067223),(156,1099011912359174291),(158,76473561196211341052076178),(212,1017927327051800742),(232,11806208973588706598929),(233,79171347030045),(242,626470506403628659943610376278),(251,1324087979945549830),(252,2170465435547780508135207559380998),(254,23757471843),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,16242262243),(275,1468216364308684806),(277,792729753027223687),(285,819750800968704134),(290,1139544311153000629),(303,2028466291749516060052333485178886),(307,133604757168309),(318,837765199746654346),(319,1053937981860438154),(320,1053944578930204810),(321,1053944579064422538),(325,124523344187269095199424524),(347,56826413428426639160983694),(349,66498926925102680015872140),(362,123616834470152191827386402),(364,106394364519677170971017248),(382,864788446912544912),(384,1080969475564880016),(385,106695673137442950270910544),(388,927788805392687119),(389,11584821020907001823251),(390,720663361889615895),(391,4317051569788667977746),(399,837769598330101906),(400,8929070911221921120426),(401,8929061901822569136274),(404,9002857852875968266268),(406,63140865383266934065693321275441217602),(444,6936818042713054355603),(450,106114953085014),(451,11584825526706524995623),(471,1418650926796947470),(478,777517620784474748602292756522),(480,794833976715789493584905240608),(483,63145469643756666243744447680127402015),(494,35365286459720864111280180),(495,14794739153262386675778),(506,1058442130840871051),(507,212947450041573385342862573574),(509,133606434652190),(513,18136064199188363872485390),(526,119310502117542),(527,1080911193931391023),(528,128104380047494),(532,15034163405),(533,12175256455500821782538),(534,12175328513094859710474),(537,139104530137289),(549,139104530170044),(550,9334921799941045420118),(551,2515288693821595332952751874785324),(556,129207784546474),(594,1661881594719895584),(595,194068164771872),(600,1085492869623087313),(610,6936818045462169100422),(611,282280555275775397087943393298),(617,124258706972807),(621,127556637876359),(626,133605831123122),(629,133605831155925),(630,940907880771418225871940460604),(631,9335115476167445512380),(658,1099011915513610422),(684,1026944424931451080),(685,282280554095039643588122443794),(689,1026942225773822109),(690,1139536064883155144),(691,1139543208487010334),(693,8670996651920655474888),(694,1026944424931295389),(699,623992810907132540510697693243),(727,8412526041763226640530),(729,1090000867430719627),(733,262473514573395310948597170186),(745,197919140020264),(755,153824247165813226898073070772647151149090),(771,13577366650333038387277),(772,2271899778577775247328590166507564),(773,1058442681200525451),(784,1135039063399416012),(785,1135039063399415980),(786,1080994218401956012),(787,72842392754699580916334624),(788,1135039063398908045),(795,1067481219825541326),(803,53199119357155448965939336),(805,111234162421339913628229664),(806,8670987639222433071242),(818,1675403390463148084),(826,9298249011818089087188),(830,224308023181366),(831,8043694749126906568850),(844,139104060137653),(851,14351864145614343323654),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(860,3023169),(861,3514655),(862,3547451),(863,309519165923766794971811274812),(865,1013357199118032923),(867,3481873),(870,3449113),(871,3547417),(875,3416349),(876,76473450484243694521901232),(877,3383583),(881,98967590600790),(882,3547423),(883,14499591230488700059682),(884,14794739135668052885538),(885,14499591248083033849922),(886,219909976670262),(887,846779546028261515),(888,50180385215554181418736295569766285346),(890,18943669321190374361728577888852500514),(891,1094478076094898330),(892,222108999925814),(893,1860013037537509390),(895,3481903),(897,3547439),(898,262466865186225991416331452422),(899,124825538748690652589318155),(900,1982519),(901,1099011914574028978),(902,1400651923061030938),(903,29319845686869884500394006),(904,3547447),(905,3383611),(906,3416379),(909,14020088509751603503133),(911,80273610948675),(917,3547457),(918,3187043),(920,14647165200672710262850),(921,3318091),(922,14942313105852063088706),(923,711649014735487006),(924,15052993570294320398402),(926,702630267856855126),(927,4612122915974116933661),(929,1089951383434608754),(930,10671013966),(931,3023183),(933,3481935),(934,3514703),(936,12765628834750780817487),(937,3449175),(939,190769629986848),(940,2842911),(943,3514715),(946,1080944184179867760),(950,309519165923789313519569469472),(951,9335151509361906786461),(953,127557241856135),(956,1008911880251637793),(958,31737992437986521172475938),(959,2974017),(960,32644945066125572801159182),(961,13577312602188029632529),(964,1058448728514674830),(965,10551929440373620023313),(966,27808651518889292021841934),(968,1139543212648267957),(973,1589832797848731696),(974,1876184),(975,96768768680078),(976,1026919683100868776),(977,1441187618846146589),(978,70729097265498520043225259),(979,8633918497494601515146),(980,1053958323832209555),(981,133606837854421),(983,3416445),(984,1562766664964194318),(986,3383659),(990,2312358119223893354409706884513798),(991,76473413581748347780825288),(1007,80273610948632),(1025,1012662457632960654842441908230),(1041,66497856896837421320347796),(1042,15168299209),(1057,100067437764751),(1058,34155991763778151360233489),(1060,819754099772031030),(1062,837768498281513018),(1064,864771402066083904),(1065,133605831188693),(1067,927840490828922958),(1069,14315123807345938333762),(1071,981864992377716826),(1073,1008905284121591904),(1074,125903880405126),(1076,1139544862318100653),(1078,34155069322960886986653713),(1080,1135006073687965820),(1082,8965964399367460831366),(1087,27808651491857247890653210),(1088,2535566147130843000300927109513230),(1089,72846340947973834312122568),(1090,16174940329),(1091,1139544858761240749),(1092,34156139337730741036646417),(1164,8929251051358054056050),(1181,8855301942176215605295),(1182,12322934001327489499206),(1183,125359158403281),(1184,2629919),(1185,1445673074652561430),(1186,8707921672962785788108),(1187,1292568831210160160),(1188,10551947470165694996502),(1189,238048629882912),(1190,157784281055264),(1191,34155991763778153507848224),(1192,133606435258566),(1193,3383599),(1194,12986944725439260139551),(1195,1589788262728417302),(1196,1589788262728384526),(1197,100617260703894),(1198,1445681871819456550),(1199,1508768004556062768),(1200,12765561280206010277917),(1201,309519165923712734181814820878),(1202,103366643761179),(1203,1441214007527989280),(1204,2482463),(1205,8855139778499468304443),(1206,100617259638807),(1207,10551947470165694996494),(1208,11142315338119512449038),(1209,747772005199160331514836926478),(1210,8892199938323725557814),(1211,1094477525801844870),(1212,1441220604597854256),(1213,13423141001),(1214,102816283074587),(1215,91583030719768197303885838),(1216,10551974489564368805902),(1218,139104596893867),(1219,1445688469694529562),(1220,37782510824073876090470431),(1221,1139543212648366288),(1222,1445681871819423758),(1223,127558516924591),(1224,132506319249583),(1225,139104530088114),(1226,19647258394216945615552526),(1227,851266649557827642),(1228,1715924790516842528),(1229,134156593594569),(1230,80273610948694),(1231,26296534869538143171977230),(1232,3514721),(1233,2892097),(1234,1445708812874547232),(1236,24181431311148993462222862),(1237,3121473),(1238,3383643),(1239,2892123),(1240,96768768458887),(1241,106390084321065885076029457),(1242,3121499),(1243,40378911034588354848627414896681943057),(1244,1134987379708313724),(1245,134702255218834),(1246,1139536065151606984),(1247,9298240007366338158752),(1248,100617126535338),(1249,29319845722916825407553568),(1250,7822338331537795268742),(1251,1414228693312036890),(1252,16980418780),(1253,12886392896),(1254,12215107614),(1255,869298093920985248),(1256,138550679928919),(1257,100617260753046),(1258,16980418748),(1259,23879015370781403396653070),(1260,133606032556210),(1261,16309330098),(1262,103366643826827),(1263,824241204979908742),(1264,1062978718233223343),(1265,133053792575552),(1266,16241918016),(1267,123157516910679),(1268,15033876576),(1269,139104530219186),(1270,133606502391978),(1271,19647258394225192422604814),(1272,3383631),(1273,34155733468823776722681870),(1274,29319698112943135964528654),(1275,3416411),(1276,133606435078322),(1277,138554102481008),(1278,139104530268376),(1279,2744607),(1280,24181431293125797785845777),(1281,15637282902),(1282,1085473625686253728),(1283,24181431293125797785813006),(1284,127556637876399),(1285,100617059385486),(1286,1134992872366907451),(1287,8929061886975671803965),(1288,12322934001327489499150),(1289,2398292919958622093326),(1290,10551785325185745502233),(1291,8265123215508995563547),(1292,869298093987979421),(1293,132505715417264),(1294,3481969),(1295,309514329630174497402702397472),(1296,1135030266030686301),(1297,129206173802669),(1299,1441187618040840209),(1300,2398292928205429145614),(1301,6494024117452704669832),(1302,3023211),(1303,1135039612953428137),(1304,4612208486566060326944),(1305,9298244509318241452204),(1306,12550840474),(1307,53332085841953),(1308,2028448957264014187361744988487686),(1309,2028404384168011861222355525255174),(1310,19647258394225192691040270),(1311,1085466478122491990),(1312,1393950400318465135298120220238428231199621130),(1313,102814672461867),(1314,1085492868750647503),(1315,129207784136843),(1316,129207784038539),(1317,3481963),(1318,103915594293390),(1319,96218677321870),(1321,13355929156954310008879),(1322,3416427),(1323,139102986403949),(1324,1139544860908855483),(1325,1080959577744744497),(1326,1080969475564880044),(1327,14020088508102268911676),(1328,13577366650333239574576),(1329,7084252354570109820987),(1330,8855301946026721869968),(1331,7084401006900703273116),(1332,125359426838732),(1333,100616455241779),(1334,71333707672649395509747776),(1335,1026942225236975816),(1336,16616688732438838669006218255830958086),(1337,1135040162575352020),(1338,2292152473388911681105456876044358),(1339,1094477526070509718),(1340,1094477526070542490),(1341,869297544030929050),(1342,981870486445580315),(1343,954875282531164297),(1344,119310837670022),(1345,4169401058205087563793),(1346,1099011914909311159),(1347,1099011914909565140),(1348,1292583126337929242),(1349,16376332457),(1350,6715398548333900587023),(1351,1292586425544015904),(1352,29319845722898681519357974),(1353,10551929440923711389721),(1354,1094498968359362743),(1356,18136064199188913963876366),(1357,14027399334),(1358,139104597278893),(1359,1094503917638238408),(1360,1441220604597633053),(1361,13356005721448725102666),(1362,13356040329),(1363,1630345),(1364,16174940336),(1365,12986944727638752886807),(1366,2398346963154150572054),(1367,32342381650910976496230442),(1368,9335151511563212128460),(1369,1292586425275514912),(1370,29319698112917294823981070),(1371,846779546229530781),(1372,10551803340134145040406),(1373,702640708921843736),(1374,12765709902292852490266),(1375,29319845736440270149648410),(1376,846779546028163211),(1377,1589814654229102662),(1378,29319698112943136233275424),(1379,29319698112917294823981078),(1380,13577312604388730871887),(1381,132506319249577),(1382,133605831123154),(1383,871610736541905742518072639502),(1384,4612122915974116802589),(1385,119861331779735),(1386,37782916796576828725092377),(1387,127558517113032),(1389,1589839395724034140),(1390,1080994218401956011),(1391,8966176068551625236614),(1392,139104530301148),(1393,1058448728716075162),(1394,1657439569421631592),(1395,4612172457219889520669),(1396,72842392754699580916326432),(1397,10551947485558790660121),(1398,13577312604388260962352),(1399,1562802403186180128),(1400,76473524293737987429793992),(1401,1017914133046411399),(1402,1851561),(1403,16980517057),(1404,15168102569),(1405,133605830877365),(1406,238048629981216),(1407,309514329630138468605683433504),(1408,16376537304),(1409,129758143275051),(1410,11584965138294637936671),(1411,1441249191900184608),(1412,133604757135541),(1413,544757696995555425099690688652),(1414,12765561280205473407007),(1415,819708462119526429),(1416,1085497266327126161),(1417,1508759207657734176),(1418,3579082724901046706193),(1419,10551947470165627813902),(1420,869297544366383261),(1421,1139543208419901470),(1422,1585381974309797920),(1423,134705342693576),(1424,16175169744),(1425,10551893412126692425745),(1426,133606837780693),(1427,869289846577012881),(1428,104576695564619044209549341),(1429,12765583798204147130397),(1430,226503757889568),(1431,157784281153568),(1432,37782289463144990367801366),(1433,1950076232918024206),(1434,8265136760399987286172),(1435,27808651527870649867649046),(1436,238056951521312),(1437,1139544860908806301),(1438,9298253519816232632522),(1439,792729753094414482),(1440,1878069771875745852),(1441,1085473625619144864),(1442,13577366650333239771216),(1443,15168037033),(1444,1288114707726852118),(1445,1094477525197996179),(1446,132506319438024),(1447,1085496718383251629),(1448,4169432579004432777248),(1449,12765709898993713274909),(1450,711622071800832030),(1451,66498742345067554189582476),(1452,29319845722916825407553565),(1453,127558517137609),(1454,1139536064882999453),(1455,9335115476166841434269),(1456,1562766114872803342),(1458,133606435012778),(1459,1441205211435073561),(1460,14020088509751939129436),(1462,132506990485703),(1463,132506990485680),(1464,175933739245600),(1465,1085495067505336465),(1466,133606502392010),(1467,1139544311555596466),(1468,1504253408134668358),(1469,9335147005764158841032),(1471,1085496717980573866),(1472,1445708812874612768),(1473,194068164870176),(1474,1860098251903590414),(1475,1504313885569187919),(1476,14020088505352482938909),(1477,6369384770448288444354576615989274),(1478,15168250022),(1479,819750801304248454),(1480,76473524203656097062863002),(1481,133053121486902),(1482,29319845722916825340444701),(1483,309519165923712737481087778833),(1484,1139543212648243401),(1485,846779545692643467),(1486,1080981022584717456),(1487,1445681871819456526),(1488,1058449279075852442),(1489,123615100291544634567647238),(1490,9298244509317973418185),(1491,10588913033502559690766),(1492,1044959370579132584),(1493,1085495618603483340),(1494,1441220604597805088),(1495,127558517203150),(1496,9298249016765891453144),(1497,1135040163179331785),(1498,8892389116999087431897),(1499,117269494144196338226946082),(1501,1441220604597854240),(1502,11806479192865622065184),(1503,132506319528142),(1504,10883876259756947619846),(1505,1139539913106481325),(1506,139102986395829),(1507,9298249009618260467913),(1508,842273746773524627),(1509,842273747780214938),(1510,1139539913106366621),(1511,122407096840658888262115334),(1512,16175169705),(1513,139104396075177),(1514,29319808829428677921341469),(1515,1441187618846318624),(1516,133606435135689),(1517,16376332489),(1518,199565723009056),(1519,8966176069101918019757),(1520,122105197422654854925770786),(1521,127558516916398),(1522,12765561280206345945159),(1523,1139513521471725722),(1524,792729752825897095),(1525,827014676003959742973000204302),(1526,1085463728873414798),(1527,1058449279075868826),(1528,133606435135701),(1529,8892380107049778143374),(1530,1085463729074946190),(1531,119861331779730),(1532,1139544860908757171),(1533,8633913992245169733770),(1534,1085463728604979342),(1535,127558516859049),(1536,29319845736440270149992480),(1537,1094478076094881962),(1538,8670987648019868237962),(1539,819740900598399009),(1540,1094478076094660755),(1541,7121294492848293650486),(1542,8597119583838905966732),(1543,133605830910133),(1544,96768768688297),(1545,103366643761299),(1546,12215050379),(1547,10551947455322220896270),(1548,5829873742162616893457),(1549,8265082710607321956496),(1550,19647258443765338347929626),(1551,9298023808193931911324),(1552,6936818041062713122950),(1553,8966135548799832473746),(1554,1017922379652120710),(1555,981838051121045537),(1556,6862837375892594237487),(1557,16376463449),(1558,47283362340881),(1559,15167774855),(1560,8892357583554284716208),(1561,824246153117778006),(1562,16175087782),(1563,7018295617251343201569222909452319),(1564,1139531665762648237),(1565,584376614251204040031361687691),(1566,1139544312159944886),(1567,711647911263723535),(1568,927828394320977935),(1569,13577312602188029493265),(1570,34154552692529633180172302),(1571,36558191914892600202963949795669016714),(1572,8264843975289668640829),(1573,4612208486566060097565),(1574,7600896314770914394139),(1575,12987070831177165439005),(1576,14631223386),(1577,16912924796),(1578,15033172023),(1579,7600923336362504347663),(1580,16242032718),(1581,8412526042313250930856),(1582,846779545692659851),(1583,846779546095444138),(1584,846779546095444141),(1585,9298212923638247186507),(1586,810742502202261534),(1587,309519165923712745178675937294),(1588,864790096045736000),(1589,58035339234529919429312576),(1590,8892118868581959295122),(1591,7084337941660231131200),(1592,102816283992218),(1593,124258639724678),(1594,133606434980006),(1595,133606435258534),(1596,12550840490),(1597,11745444009),(1598,76473487157030168680571050),(1599,121510666330258),(1600,8744765612167649624208),(1601,6862977020473640075402),(1602,1139539913509134509),(1603,842269349196808334),(1604,1080977166776803345),(1605,11140931683),(1606,8264857502583775559738),(1607,8892375604000980631728),(1608,1860030631871332366),(1609,1139543212648366256),(1610,12322906976431257542726),(1611,12322906976431257542670),(1612,12986944725439192760337),(1613,986391685037899935),(1614,139104530301116),(1615,6715263404610951700495),(1616,9335151511563211866284),(1617,626471413208682846405227020459),(1618,15167963241),(1619,71032730812578761746538634),(1620,1032515441575152628765896966170),(1621,1876174),(1622,1135028616763613340),(1623,1630427866926506026),(1624,1932097572630626336),(1625,8633787863964255625246),(1626,623994626140594960057253593254),(1627,121510196109458),(1628,123709286932626),(1629,124256626532487),(1630,8043492043707663343646),(1631,1026944424327389329),(1632,113256207949902),(1633,1085496717980590253),(1634,8265100726655300206736),(1635,130303873360038),(1636,12987016787981905813536),(1637,70729023428980979902275750),(1638,70729023428980979902259366),(1639,128655344132265),(1640,16175169712),(1641,12147998750),(1642,1053965465221275735),(1643,16980345013),(1644,12765628834750780792858),(1645,8892357580805304320145),(1646,1139544860908757149),(1647,13355929156955920621615),(1648,8043492053604476100638),(1649,711654509541335070),(1650,8117274542246028476477),(1651,8892357587952331202736),(1652,1089994262777110615),(1653,124258304319667),(1654,96768768655499),(1655,106114416099358),(1656,129203220398110),(1657,8375632554165831827623),(1658,1876192),(1659,7121262966551994310710),(1660,7600878243190485016591),(1661,12987016787981637378080),(1662,9298086833846011830353),(1663,7600761199081552486428),(1664,8744810635517526139046),(1665,15637733513),(1666,981899631557959818),(1667,1058471821681836238),(1668,129207985979598),(1669,16175112368),(1670,1094475325906346131),(1671,601696894284332867983982583872),(1672,4929100957977402469016370397888576),(1673,13356005721448725102634),(1674,7084252339176946802713),(1675,8707921672960638042284),(1676,8265069165717538734161),(1677,711622069653323793),(1678,9298240006267967209642),(1679,15033327712),(1680,12765628834200420999194),(1681,13355924648408021327914),(1682,8043492070650799120522),(1683,846779546229465235),(1684,8892389116999019921579),(1685,1139543211641372845),(1686,1067456478330634413),(1687,124806650757288),(1688,103366643826731),(1689,8412557571359201657000),(1690,68915413320611904489603206),(1691,65893947393870761792094364),(1692,1058449279075877039),(1693,68915671624569631903293594),(1694,788223404419457159),(1695,1094478076094898346),(1697,102816283967549),(1698,626465670110198494160244326538),(1699,842270998598623371),(1700,824254950485901447),(1701,851276548451647627),(1702,1657454962584387632),(1703,8670987630975357599883),(1704,9298240006267967250602),(1705,1017926777765699718),(1706,96768768655375),(1707,10604142622),(1708,133601266843678),(1709,86869069873182),(1711,1022419931495760042),(1712,15235293356),(1713,15235211436),(1714,1139513522210095258),(1715,1094498968896159890),(1716,824246153117777944),(1717,2398346971951317434382),(1718,98967590600728),(1719,10551929462364255281166),(1720,73753441168057331587858579),(1721,846779546028318867),(1722,8412526040113959207050),(1723,981870484633411611),(1724,86446239585456102966550542),(1725,1085491767225467048),(1726,8265123242997524987979),(1727,8633913996085943459883),(1728,1139516821147631786),(1731,8929151935873978343439),(1732,711654509138894875),(1733,6862891406993494630427),(1734,102265185058839),(1735,1008885483583037465),(1736,1085495067438088337),(1737,13023757126250176700438),(1738,279803768724178316658479456278),(1739,12322780866295170981919),(1741,869298093987979409),(1742,11806425149670160719904),(1743,1008859097451470879),(1744,8892393620597305114769),(1745,1441187618913247257),(1746,2398288416358994722833),(1747,109412398870107956040917039),(1748,1099011913835569335),(1749,1085463728873529489),(1750,869298093786661009),(1751,130304410247341),(1752,8744693534779314937998),(1753,6936696433977169379421),(1754,4482907727742357641761445990760480),(1755,10551749296938616569873),(1756,86441553675605619815735313),(1757,711616023278788623),(1760,810745251450986582),(1761,123315045737123898500644930),(1762,114855996206819640567578684),(1764,91284746309640615218200616),(1765,100066162032663),(1766,711616025426518031),(1767,6899789433930282745942),(1768,47283362340895),(1769,14697545806),(1770,986350447311372369),(1773,15772442679),(1774,123151074205729),(1776,124258639724687),(1777,20771215915288153484462596383238602758),(1778,981871585957208091),(1779,86444025660926280027340826),(1780,824255500577259655),(1781,13892272214),(1783,1418681165984268319),(1784,963137300016918435382201303046),(1785,289712426862532289682567872564),(1786,9298244509318241452203),(1787,133606434791593),(1788,106114416181334),(1790,1094507215904841937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049251,get4 s2049251 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049251 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a564a987130779 0xe2c34a872112f1 0x1aa610c83608d2f 0x240c5018a2f1466) (w 0x98c34b82c3059e 0x22bc47d85771202 0x241c00c887d112e 0x16c42764577918a)) (q (w 0x1742c1857689db 0x1aec4c087ec80bb 0x66234bc7190aef 0x161426784e710a6) (w 0x3403680631846 0x642d88b650c9a 0x30dc23788e68d6f 0x6945ba8591084a))) (q (q (w 0x1a3c34883470bfe 0x1ebc35d874d06d2 0x1bf4380871513ee 0x158c0f381968b23) (w 0x203c3e583b300fa 0x53416886e311f2 0x280c2ee814902be 0xd245c685cb0806)) (q (w 0x164415582af0442 0x308a2b1cddb11fe 0x1614326800d099e 0x239c41283ed085e) (w 0x19ac33485630136 0x23fc6ed85250cc2 0x241c00c887d115e 0x1c022b1c89700ba)))) (q (q (q (w 0x1a5c1b445778aee 0x16462bb82af068a 0x1a5e4818a031b21 0x1b7e3ba87330855) (w 0x297c0fe84450a86 0x292c3d68da70bda 0x29c41b487170e26 0x1a5c30082c70596)) (q (w 0x216447e88d90586 0x1b7c0fe472f91ce 0x337c2f684510a86 0x1eb4302828b0d26) (w 0xc9424f877c8517 0x1b8c3008a610c62 0xbec17a82ef1206 0x18c217ac85911fa))) (q (q (w 0x1a5c3008da71916 0x1c5c525828b05ea 0xaa41de82210446 0x1a543c788e70c92) (w 0xdb40af8dea8517 0x1cbc14586fd0e2a 0x26c04488e70f96 0x24042c8808f012a)) (q (w 0x241c00c887d0ac6 0x225c324805d115e 0x88434085ca8517 0x21f444b8577055e) (w 0x15aa192c5250032 0x26c47386b7104a 0x376c2928669064a 0x225c00c887d11fe))))) (q (q (q (q (w 0xef60ab8df0864b 0x1abc1de83af06dd 0x8941a483450446 0xd941a381a6875f) (w 0xd963008630868f 0x23641d78577055d 0x225c43e885911fa 0xd2a228c38f0722)) (q (w 0x1abc53883bd0e1a 0xb0c34b82cb025e 0x216447e88d90552 0x369c34b4563912e) (w 0x1c5c50e8a4b05ea 0x1cb41de81fd06de 0xd1411182a70d5e 0x25442c88fd11b2))) (q (q (w 0x2243e5809b11ce 0x240c17d8696854f 0x1ac45d1830a85eb 0x369c0fe87750eee) (w 0x1bf438a8a5505ea 0x239c3e582a70ac6 0x23c04a809b0112 0x203c192890108a2)) (q (w 0xe0c1c98391071e 0x225c42c88d90516 0x22bc483801910fa 0x2f8a145c64900ba) (w 0x19a422c83ed0bb6 0x2404153cddb0a4a 0x23fc145825b04c6 0x6443e8897115e)))) (q (q (q (w 0x20c444b870911f6 0xd2437f82ae8517 0xbd61b684030e2e 0x1c5435d834706dd) (w 0xebc15786fd0e02 0xbd617a8391071e 0x26c185c58111cd 0x216447e88d905ea)) (q (w 0xbd641886c3112e 0x240444b88ff054d 0x21f417a825b04c6 0x22bc00c828b120e) (w 0x6ca145c8970e12 0xffc01781e10066 0x2e342e7858914fa 0xa9e0a485b10b0e))) (q (q (w 0x14c17b82f11bf1 0x29f42a18a5f1206 0x161c53e42f591f2 0x210c0d9432583c2) (w 0x29f4081834780a6 0x197c2728587099e 0x52444b82a71bb6 0x1eb41618694871f)) (q (w 0x161c53e82f500a6 0x14e44b83251202 0xc7c53e8101068d 0xe3c2928587066a) (w 0xa2c45782a71bb6 0xa9e0a4889700ba 0x128c29e81d90ed9 0xbbc48181970f96)))))) (q (q (q (q (q (w 0x1fb437182f1052e 0x203c161835d06be 0x14c1c1839307a6 0xc94153890104c6) (w 0x6443e88af0292 0x241c47d805d0516 0x3262aa80c880a7 0x3241b58307136d)) (q (w 0x1f2c40787ed0726 0x23640da81e303c2 0x150c34840c98c92 0x161c3308dc483c3) (w 0x78e44b8ddb0a4a 0xbdc1788d611751 0x17fc4818a0319a2 0x23e2153c69314be))) (q (q (w 0xbde2a182f58b0e 0x1eb40f18901054e 0x2af20f1c36d0e26 0x1eb421288f9135a) (w 0x376c27685fd0b0e 0x78c12d82631202 0x23e20f1c89710fa 0x1e544d085871366)) (q (w 0x128c48081d914c2 0xbbc48189ed0f96 0x1b8c178828d0532 0xb0c1ae835f0fda) (w 0x3240f1838307a6 0x241c00c88af00a6 0x14e47d805d0516 0x1c2202ec0870619)))) (q (q (q (w 0xa2c2c1889700a6 0xb3c668890280a7 0x17ac15485ff0586 0x16b42d8890104c6) (w 0x1a5439083c88193 0x138430c83ec83c7 0x240c5808cd11436 0x98c0f182c3059e)) (q (w 0x27ac32e8ddb1202 0x78e33388ff060e 0xa2e44b8ddb1879 0x1f2c5808697175d) (w 0xb3c16689031406 0x292c15480c90586 0x98c1b487170dfe 0x225c0f1828b1202))) (q (q (w 0x1c8409540c98cce 0x240413183690e26 0x225c45781e30516 0x23ec029801910fa) (w 0x78e3388a448257 0x4ae44b812b0e11 0x2312153c5b11879 0x32c43c2412b8256)) (q (w 0x24043f68cdf03b6 0x1a1c2d685b10a0e 0x2d742b485db150e 0x112c2ff853d0aea) (w 0x23ec47f8667193a 0x203c1c18709061b 0x22bc462812b0712 0x14c00c887d112e))))) (q (q (q (q (w 0x20c419281b28257 0x21c0a48117033e 0xc961d8844c833f 0x109421a8a1111cd) (w 0xe3e1da8d60868f 0xabc2cb80c50b29 0x1a1c38189a10a0e 0xa7c2ed87870f0a)) (q (w 0x18941f68cdf0532 0x14f423184e30bfe 0x16b41c786a1193a 0x2bdc47f89eb0cba) (w 0x31648082630cce 0xe3c66f85ff1939 0x1594350438f8b5a 0xe3c07486588723))) (q (q (w 0xc1c1b487171496 0xa9c48082630cce 0x6443e88af00a6 0x1e1c35e838681d3) (w 0x3a44f580c5071e 0x225c153890104c6 0x21f402988fb0256 0x225c38488af0032)) (q (w 0x25404786b081d3 0x426084831e870f 0x18944f586590432 0xef633686a0875f) (w 0x2404231838f075d 0xa9c3338c9d0896 0xe0c00c887d115e 0x4ac0298af701d2)))) (q (q (q (w 0x1f2c6cd8dca871f 0x67c15582c305a2 0xc1c1a280c4833f 0x1c441a540c58e12) (w 0x23ec062836f033e 0xa2c48082630d7a 0x1c241c787870e06 0x14c57b8903112e)) (q (w 0x21f409580e90706 0x1ac20cfc8af0032 0x1c741cd815302a2 0x20c20a8c20b0dd2) (w 0x203c194815f1432 0x8941118151071a 0xa64062836f033e 0x98c31286bd050a))) (q (q (w 0xe3c48084630f0e 0xa2c3338c9d0896 0x23f446c8af70e12 0x21f444b88af10b2) (w 0x23ec02986890032 0x3a41c1812b078a 0x3a63068642818b 0xe242258573101d)) (q (w 0xd14064412b8706 0xdaa064c12b112e 0x1b0c09580c91bde 0x22bc3848831118a) (w 0x14c00c887d112e 0x660628583018a 0x187c4de8a6917b5 0xc943718c9d0896))))))) (q (q (q (q (q (q (w 0x199c47f835d06be 0x1c2400c80c500a6 0x25a41554019912e 0x150c0af8ca880a7) (w 0x69404b8ba2818b 0x16c463940c98342 0x57c4e380c48257 0x31639087230e26)) (q (w 0x1a4c5d684471be5 0x149c2cb85990d22 0x1d843b887b3161a 0x3145de82c3007a) (w 0x161447c854302be 0x22bc483838b11b2 0xf647d81c90c92 0x166c33085d11855))) (q (q (w 0x28744d0868f1592 0x1c8c39387290f5e 0xbb43214151892a 0x121c24b85ff0f96) (w 0x33242cc86931206 0x1ca44d087230f5e 0x17ec2438b8682a7 0x18441368643057a)) (q (w 0xd6c371419f85c2 0xd5c371422386ae 0x67c111422585ce 0xd1a0cfc72113e2) (w 0xa2e15e85fb010e 0xa2e145826d0445 0x18d420683df0dd9 0x166c2ff828b0586)))) (q (q (q (w 0x67c481849502a2 0x19241a188fd11b2 0x1c9c50e872113e2 0x15342a887291342) (w 0xb84112419f82a6 0x2e8c08e87ec844b 0x23642478dc30192 0x2e8a145c85911fa)) (q (w 0x14546e180c9023a 0xa2c2cd87ed0193 0x23f446c82251716 0x1c4c36d801910b2) (w 0x54c39489a10e42 0x18040a8428b915e 0x67c480828b1206 0x22bc483838b0796))) (q (q (w 0x239c47d81c90032 0x1324584419f807a 0x17842ef83ed0dc6 0x190c32286110c1e) (w 0x67c2c5428b91fe 0x2ba201ec831007a 0xa642fd419f8a86 0x29042f64325851a)) (q (w 0x1ed413186010e0e 0xe2c16783cd0e42 0x23e406283ca8653 0x22bc483838b0b0a) (w 0x31647d88310392 0x1a4426c80f5061d 0x27dc3d7836b0a4e 0x57c4b786dd0e2a))))) (q (q (q (q (w 0x18745d540f58a86 0x336a187c6430c8a 0xd2e1878345895e 0x254c0d2896d055d) (w 0x262439083070db6 0xe360e4838b0796 0xab400f8ba30cf9 0x1c8436d89530346)) (q (w 0x236416183cd132a 0x314473809b10b2 0x20c40e4803d10fa 0x23ec483838b0c92) (w 0xe3e45780190686 0x1c8412d8b850bf5 0x88c1e5838d0c22 0x6445789070716))) (q (q (w 0x121c04d88fb0392 0x26c07a88f90516 0xf443e80c511ce 0xe2c32488310392) (w 0x641a188fb120e 0xe32145c38f115e 0x26c145890104c6 0xf443e80c511ce)) (q (w 0x6447d89071062 0xd1c2fd428b915e 0x96c48089f10bfe 0x28f44b1872102a2) (w 0x240c1678495079a 0x26c07a88f90516 0xf443e80c511ce 0x23ec1a188310392)))) (q (q (q (w 0x6445789070716 0x17fc16c403d8c92 0xb843948ad51342 0x6411183cb0fda) (w 0x22bc483838b11f6 0x161c0cf88f8818b 0xf4457890711f6 0xbe417986e281eb)) (q (w 0x23ec51b80f482a3 0xf2c0a9874481eb 0x23e42a188af0716 0x241c47d803d0b0e) (w 0x2bfc24a874482a7 0x54c43e819f859e 0x23ec457858711f2 0x3d4481803d120e))) (q (q (w 0x6201ec8fb146e 0x26841e340f5844a 0x23ec39187290f5e 0xf2c31581538716) (w 0x22bc483838b01ea 0x184466840f590fa 0xbdc06242258446 0x3d4418890711f6)) (q (w 0x22c1a340c590fa 0x23e42c285fb11ce 0xb7c14c87cb1366 0x26844e0826d11f6) (w 0x9b4390872913e2 0x241c1c582230796 0x240c00c887d115e 0x96c50540f5818a)))))) (q (q (q (q (q (w 0x1f4071428b810e 0x121c05581df05be 0x30c2cc87cb101e 0x26b43d789a11366) (w 0x1c8439187290e26 0xe2c00c82230796 0x150c01e8905115e 0x161c47c890711f6)) (q (w 0x240c43e80f51062 0xb5431840c3818a 0x263c39c86630ba2 0x15442a6868f0c96) (w 0x2b543d78a1d1342 0x1fb439187270e52 0x216447e88d90796 0x241400c88af0716))) (q (q (w 0xb562e8898e81eb 0x87c43e80f511f5 0x30c4808601007a 0xf60628903120e) (w 0x203c0cb853d15d1 0x2240d18149029a 0xa5414b87cb03e6 0xf400c822305e6)) (q (w 0xf3439086db1062 0x22bc483838b0586 0x30e48188c511f6 0x240c06182250031) (w 0x3bc24d87048187 0x33241b58095011e 0x25bc4a48aff161a 0x1c4c36d854302be)))) (q (q (q (w 0x1ca44d08721135a 0x3161c582cf079a 0x3be21a8309068d 0x33240d180c90b35) (w 0x1fb46e9809b092a 0x268436d88fd11b2 0x179406288f90e52 0xb3c1e6872110b2)) (q (w 0xf445789070716 0x20c446280c311f6 0x25c404487ca8187 0x54c4a982c305e6) (w 0x6411183cb0e42 0x240c45789070716 0x2404194803d1202 0x23f446c88310186))) (q (q (w 0xf448388fb115e 0x67c48140c3918a 0x161c47c854315d2 0x22bc483803d11f6) (w 0x231451b88c50186 0xa2c1b6403d91f6 0x3160af896f0187 0x32619d83370d3d)) (q (w 0x2a7207acb6f09dd 0x1ca44d085990a7a 0x1dbc40783890796 0x190c5b78681090e) (w 0x88c51f81e50c7e 0x240c00c88af06ae 0x54e01e88c511f6 0x239c1e784950781))))) (q (q (q (q (w 0xae424082c3052a 0x9b42fd82351416 0x23ec00c82230c2a 0x287416a8634833f) (w 0x327439384a3043e 0xa6414a83cf0f96 0x79600c82c31b82 0x1f2c16d84a31b69)) (q (w 0x1a0463986a5015a 0x87c4c78b8d185e 0xae4680828f193a 0x88c11a81e5057e) (w 0x67c00c88af06ae 0x231447d887d02a6 0xc4c5bb4153807a 0x2c0c294419f8b62))) (q (q (w 0x1c8438989ad06da 0x29f44078389079a 0x23fc2b28b5d11f2 0x2f7466f41e58a7a) (w 0x18fc2e585ff0b5a 0x1912112c5d9045e 0x88a145c5d7096a 0x14f403a42d5852a)) (q (w 0x121c16182d50d46 0x1754306898b1926 0x192433e40758032 0x3c42e586b3043e) (w 0xdb41b482210036 0x254c38987070552 0x98c1e68a3d0e42 0x186c11286e285ab)))) (q (q (q (w 0x236416a82c319a2 0xd5c1a188af10b2 0x89648080190baa 0x2db456b81e30edd) (w 0x1724371861b1642 0x203c186821f15f2 0x1d411283830712 0x22bc47f85d506ae)) (q (w 0x27b203ac01911f6 0x641118615051e 0x896111801883c7 0x29f40a685871061) (w 0x20c216cc80f115e 0x2cac47c858701de 0x203c16c836b0ca2 0x241411283bb1446))) (q (q (w 0x1c4c4f889ad03c6 0x22bc1c183cd0e42 0x1d448182cf11f6 0x3be01e8153118a) (w 0x16242dd8b0d1061 0x23e46b582a900ae 0x17346ea85130442 0x126c47383f90fda)) (q (w 0xf044a989ad092a 0x23f41e689c30e42 0x10042f282cf115e 0x16ec29441e38bb6) (w 0x884154826106ce 0x239c28983f90b9a 0x268424a849b0b2e 0x1ca41e08953135a)))))))) (q (q (q (q (q (q (q (w 0x23f41e787ed0e42 0x176c20082cf115e 0xe24407856911f2 0x1a8c29e81e503c6) (w 0x179407782250c2a 0x240c16788fb115e 0x54c462803d00ea 0x203c0aa842a81df)) (q (w 0xec2f78603092a 0x177432786310c6a 0x1d0416a86f90ba2 0x6c07886b10d5a) (w 0x2874154836d06d2 0x254c38987b50e0e 0xf3451e87210e4e 0xd0c42c88d90706))) (q (q (w 0x240413182cf0032 0x57c215403b915e 0x1d04327809d0bde 0x1ac435686f90d8a) (w 0x3c430184950946 0xda431886350036 0x1c1c50e82a906da 0x17444a987130f6a)) (q (w 0x28f416a87210e4e 0x27613182cf079a 0x254c0f1c721079d 0x172c11082a903cb) (w 0x98603a8903059e 0x23fc13085db16bd 0xb564a5879684c3 0x172c2e882d98c62)))) (q (q (q (w 0x17fc0f282a90442 0x203c186821f04c2 0x98c01d809d0712 0x240c16780ef1202) (w 0x216446c815300ea 0x23ec00c8343115e 0xdba01dc03d118a 0x8840d9814914d6)) (q (w 0x98c4b882a9010e 0xea03ac7030d7a 0xee46288fb146e 0x15fc41880c511f1) (w 0x27600c88af0b06 0x3162c1857f1bc9 0x1c8436d87130139 0x241c1c5803b1776))) (q (q (w 0x25ba04ec8c5115e 0xfc06540ef8136 0x1a3c3e58609011a 0x121c25b82c311ce) (w 0x18fc2c087af0d8e 0x152439187271642 0x1fb414286110a8e 0x19841118a310796)) (q (w 0x175447c8bb50d0e 0x23f446c862b0afe 0x241c1c5803b11fe 0x179400c88c5115e) (w 0x239a01fc09d10fa 0x160c2c080c51bce 0xb3c5de87210db6 0x2314457803f1206))))) (q (q (q (q (w 0x27443e89070076 0x2762a58ca8807f 0x1b6c38980c30345 0x2eea061c019115e) (w 0x22bc1c580c30e42 0x98c04d8a988197 0x20c447380cb10fa 0xec2c18581018a)) (q (w 0x231445789070716 0x88a01fc03f1202 0x109c52940cb8c36 0x23140618b2c82a7) (w 0xec2c18831018a 0x36bc11240c3915e 0xe2440785730d46 0x6445780c30706))) (q (q (w 0x30e01d803f118a 0x1a744de859d1335 0x19c42588b20844b 0x240a112c8ff044a) (w 0x2314112826192ce 0x26c0d186db0e42 0x160c418858111ce 0xfc457803b018a)) (q (w 0x982112c0c310fa 0x1b6c39082250196 0x30c43e809b0346 0x1604062883111ce) (w 0x231400c88af0b06 0x20c201fc03f0076 0xec061c5831ba2 0x231201dc8c5007e)))) (q (q (q (w 0xb344e1403f985a 0x2122062c8d31116 0xaaa065c3a50752 0x25642cd42259486) (w 0x34ec1348d3284c3 0xc2613a8b9a85ef 0x2c00781ff06a9 0x3642186cd330022)) (q (w 0xa3c1e143298bb2 0x5921a3c37d0702 0xaba1b3c6ad0da2 0xdfa1c6c1a512d2) (w 0xe6e14e838f8526 0x255a1d7c48701c1 0xf0e55f85970a02 0xf0c27b84fb166d))) (q (q (w 0x27c46b78470878f 0x10363b887670dca 0x166c27d84f9140d 0x2244ca440d881a) (w 0x111e2d884588857 0x2e4a226c6170bf5 0x334449b44518cf6 0x24404b83668903)) (q (w 0xd9e13b8d3c8123 0x136632a86570a49 0x13b63ff85871021 0x152614e829519a1) (w 0x11322a6c6271269 0x2d4160444d84e2 0x10ae166842a8aa3 0x1f4a2b1c5d51145)))))) (q (q (q (q (q (w 0x15de64487c9092a 0x17322c8c14f1521 0x19ec3e045bb8bba 0x150c24b88e88baf) (w 0x272a2efc5970b36 0x177c3b8872b144e 0x19ec3f145df803a 0x177c302c50f0c07)) (q (w 0x94415f89d10bae 0x6d419883610496 0x7cc2c38589035a 0x177e16f82bc8baf) (w 0x33e4413460984d2 0x18fe4bb84508c2f 0x11e41fe80e100ee 0x3112325c5cd0906))) (q (q (w 0x2254451812f0136 0x193e33d89cb104e 0x28bc25a8a9f08a1 0x18fa327c64f0c8a) (w 0x7415f8ced014e 0x94412b864b0c9e 0xcc41b082550496 0x175e0da85d703be)) (q (w 0x316a092c12f0249 0x7445086091bee 0x228c3d782cf14be 0x1cfc31387690586) (w 0xc5428783990b2e 0x227c3f188a7100a 0x6d433d89cb08a2 0x161c51081ad03ea)))) (q (q (q (w 0x2aa2228c5d703e2 0xd6c3d045d785e6 0xc4405686090c7f 0x2f841e7464b99ea) (w 0x1b945d681a5070e 0x165c0ac87710e56 0x20fc2a183c30242 0x238c2c285891226)) (q (w 0xf0e33b892710d6 0x125449a8b711551 0x1c843b3859b090e 0x26c0d2464f8632) (w 0x31232bc1210ca3 0x150c166808d044a 0x6ac0ef89130faa 0x254c32b883f0b0e))) (q (q (w 0xf0c47a864f0db6 0x24e44f281b5003a 0x7ca062c3190cee 0xbda112c5890c96) (w 0x33d42c5817306b6 0x94417b4225844a 0x8940d681ab057e 0x33a43fd80c5046a)) (q (w 0x33d422883190cee 0xc44643863e818b 0xb3c2a6422599ea 0x24e440e873f0732) (w 0x19dc4f2801d19d2 0x161c0d58a21044a 0x6d406281f1035a 0xafa062c4510632))))) (q (q (q (q (w 0x35d20d6c2e50452 0x199c5434225801e 0x44007818085ef 0x11462b585f68787) (w 0x9c430a8d370bf5 0x3a2a6c5890b0a 0x234a2b5c9dd0756 0x192e25f84c31326)) (q (w 0x193e1d583a710c5 0x18c2331c2491751 0xbe43d0466d8d72 0xeac696467d85e6) (w 0x15361d5854c8d2b 0xdfa2c8c5450b21 0xeac1498a9d0a62 0x1ab63d2837a8d4b))) (q (q (w 0x1abe351853106f9 0x1ade333870b15c1 0x2e82361c9291231 0xeac1c746c58756) (w 0x19c407a830e871f 0xe3c1bf8869051a 0xeac69540f58756 0x2bb21c7c531061f)) (q (w 0x10e42fd46c7859e 0x12543cd8cc88da3 0x1c1667088408dbf 0x1c1e40d8399126d) (w 0x2442385c0670301 0x259a386c81b029e 0xe02388ccc91346 0x1ce21e1c2250786)))) (q (q (q (w 0x16622a7c5530a9e 0x57c1e345538a7a 0x1c766408cd08e2f 0x2c6a396c6771039) (w 0x109c3e8472f8ace 0xf34152836c8e67 0xdfa152c7290e32 0x1a5411247458752)) (q (w 0x9bc1bf476d86f6 0x1e4e0b88dce8eef 0x6023cac07d032d 0x1c1a3cdc0070012) (w 0x17e23d2c3cb12ce 0x3592421c39b04e2 0xf0a48cc00f1a66 0xea43bb43c38f42))) (q (q (w 0x255e1498cd08eef 0x60a4acc3350f41 0x2d3a4b4c0070012 0x1fc0c9496d85e6) (w 0x1e561dd87949307 0x10b24c4c5430e2d 0xd2437d442d80b6 0xeec64e46fb8e42)) (q (w 0x5241cd498b8c2a 0xca617c8328934f 0x17ea4d9c5b11aa5 0x162441949b7887a) (w 0x161c47449d18b0a 0x812503c9d1105e 0x183c5884a198472 0x289618a837c8c1f))))))) (q (q (q (q (q (q (w 0x139430883150f41 0x2a7c2d885d9128a 0x183c685828b07da 0x23c430088f28517) (w 0x28c61d286e28c1f 0x28de1dd83b91099 0x1d92396c72d101d 0x2906007800b0022)) (q (w 0x290e2fc828f1a2d 0x42632c81090cb5 0x1a8a358c1630d61 0x294652185f708ae) (w 0x2512358c1610d61 0x123c12f4a5194a2 0x148c04980990912 0x1f1212fc47308da))) (q (q (w 0x121c24b864305e6 0x109429e853a94a7 0x29ae69f88a88a77 0x17dc521852f0d45) (w 0x29c60de88088a5f 0x2c8253ec2631609 0x186c5294a918c32 0x294254bc49511a2)) (q (w 0x31a464286150a5e 0x8920cfc5b1033e 0x5340d1452f851a 0x109c0a7886c94a3) (w 0x1e840088d6690db 0x20ec6dc87d09533 0x71c3dc4abd9172 0x1db43574abf837a)))) (q (q (q (w 0x1e846b346af93aa 0x2b662c38a988edb 0xcce199833f0cb5 0x2bb645d8263125d) (w 0x1a8a56ccd2f15b1 0x1eea2a9c9a10aa6 0x20a255fcabf1832 0x22ea57fc8ad0136)) (q (w 0x341c1124b039852 0x204a582cd2f180a 0x2af44874b0d8372 0x2c461cf8dac957b) (w 0x2c6e3fc81db11a1 0x2cb60e481c30fcd 0x31a25a7c1c916a9 0x1a8414e8b558772))) (q (q (w 0x1bda5afc66715c2 0x1c5c0a488a9132e 0xd6c5af43c7878e 0x1a244f283c70a7a) (w 0x48428785911012 0x20ac3f38b2d118a 0x1fea1e3c585118e 0x1db24cbc7ed0cee)) (q (w 0x217a3b6c0111a5e 0x217e008800f0016 0x70c3db82ef1ad9 0x6f43ec4b5f838e) (w 0x29025b1cce30386 0xd641e34925924a 0x195c24a8ab2878f 0x217e486885e9483))))) (q (q (q (q (w 0x1dc437286571189 0x2db628788c496d7 0x31a454b8b6b0b36 0xd6c1ab8b2d0fce) (w 0xf1c1ac882b1186 0x2dae1778d9a878f 0x17325b8c2251b01 0x7643dc4b7787de)) (q (w 0x2daa0e9c1d30fb2 0x67c4f24b7d876a 0x27c42378427119e 0x23424b859b0ece) (w 0x161c46385891186 0x231415187e70a1e 0x233a0cfc3c706b2 0x32742ff861502a6))) (q (q (w 0x1d9c5c2c7b513ca 0x3ec08a4b878b36 0x1e540c8837d0aea 0x1f45c388a902d6) (w 0x16244618c69152e 0x1f9c2878587118e 0x1f141ab81df118a 0x67e1e38359033e)) (q (w 0x67c5aac3bb16a9 0xc644f1419f86b2 0x26145354b8b86fa 0x31a454b8667170e) (w 0x1f9c28789e51186 0x16242c388c7118a 0x15ea535c3c706b2 0x4f432e84630996)))) (q (q (q (w 0xcec06483310d42 0x16340cf89e514d6 0x3261e383590b0e 0x2cac1b583070c95) (w 0x31a41d588a902aa 0x26b40648383066e 0x165c3b887670d7a 0x231c0cf88090a8a)) (q (w 0x23143f3850f0b0e 0x452064c3c706b2 0x1a840cd80f90ce2 0x22a40b58b8a827b) (w 0x14f42ca8767170a 0x31a454b807d027a 0x161c46385891186 0x20240da88c50a1e))) (q (q (w 0x3240ec87c5039e 0xd5c1e383590fce 0x3240e7880916aa 0x3261ad83590fce) (w 0x4f65b2829316e9 0x2a4a0cfc73d120d 0x1f621b5c7eb189a 0x143c64c43c78cae)) (q (w 0x1ff428789068af7 0x1f2c6db88308c97 0x4fe09f81888e7b 0x1eda0e3c1c71a35) (w 0x71e0e387bb0386 0x29ae3f581cf1019 0x2aa254bc16b06fd 0x294c2438b2b8532)))))) (q (q (q (q (q (w 0x315c52088d1081a 0x1f9c2c2803d1186 0x10362c6882b165a 0x1dc43728a931189) (w 0x231c0af85430b2e 0x22a43f388d5081a 0x1f9c5b6882b165a 0x29061ab8c68881b)) (q (w 0x10360648359081a 0x233a529c3591481 0x2d562128427027a 0x2d5429184fd04bd) (w 0x27943b389f1135a 0x150c465884f0b2e 0x12542eb88d084bf 0x2f9423645d7890e))) (q (q (w 0x16543b389f1135a 0x1f144f28b550bae 0x143c529825f03b2 0x231c01e88c30a86) (w 0x235420685870b12 0x163406483590fce 0x20240b98bca807b 0x10362a18555118e)) (q (w 0x230c2878a8f0cad 0x2cb43f38585118a 0x2d245e545d79056 0x16443b888090dca) (w 0x231428781210b2e 0x235420685d7118e 0xd644158b2d0fce 0xa440cb440d8192)))) (q (q (q (w 0x23141be837f018a 0x231c40483a902e6 0x163429e85430aaa 0x5245494a8f91aa) (w 0x1b941d4837d1693 0x278c3b888090632 0x143c09085970b22 0x1d6466c49e3918e)) (q (w 0x278c4624b558346 0x10346348a8f0bae 0xd643f3882b165a 0x2f2a206c03d0192) (w 0x13c408a45d782d6 0x314278c191032e 0xdfc1be8291062e 0x8642c6816b0752))) (q (q (w 0x162412f88c2818b 0x143c46a8587118e 0x10344628a410fce 0x20240e780c906b2) (w 0x10344628a41018a 0x3241ac87e7007a 0x1b9432b403d86b6 0x3263d089ea818b)) (q (w 0x24d212fc02b14ed 0x57c48a440d8cee 0x79c59349e3917e 0x2c72547c80f03cf) (w 0x125c3ea4b1d8a0e 0x26c4f94b2791ea 0x26c24a826096db 0x1d9c24b8c9084c3))))) (q (q (q (q (w 0x3c0058d34970b 0x221e4438ca0970f 0x1faa5c5cd57107d 0x53c4584b93892a) (w 0xc4c6b64b9b900e 0x2eae2518a609743 0x20425d6c6770fd9 0x172a5dccab91292)) (q (w 0x33fa5edc22f04a6 0x240a5eeccfd0aaa 0x24425f0c7f90a1e 0x33544804be394be) (w 0x1f9428788ae97cb 0x1f64287880e915f 0x24e2614c5551833 0x117c6d84c2b8cee))) (q (q (w 0x12a61bc6230c42 0x106e06e80e30836 0x83a502c3b31409 0x361c3ea4c3d8266) (w 0x96612c84209903 0x24ea210c29f0c51 0xd0c09246298546 0x1dde0b88776824b)) (q (w 0x2e9249dc3ad146d 0x4046934a3787ca 0x2d7e5af8b2c8203 0x1df25d2c3e5178d) (w 0xc746b845b78b6e 0x2f1e1f18ce68efb 0x3d2227c5b9089d 0x71421540f58436)))) (q (q (q (w 0x32160e28da48857 0x30f20dcc1b910d9 0x86c1a5486d826a 0x30f62d886588697) (w 0xd2a5d2c4171749 0x6f42c8434b85e6 0x16460ea8ad0837b 0x11ba568c6770dc5)) (q (w 0xf8c6624c89892e 0x103620689029917 0x324609a81330401 0x2dc2649c2930449) (w 0x7643f24b718f42 0xa3413f4c998f86 0x3316300891a9963 0x2ae266dc55d150d))) (q (q (w 0xb443e84ab98242 0x2daa670c26315da 0x6fc3f74b6b873e 0x1ee2671c8330f9a) (w 0x2aec3ed4ce7837e 0x20f40db881a9577 0x2aec0db8ce699f3 0x33f614e8d1c99cf)) (q (w 0x3c00881ff18e5 0x345e6978d078016 0x170c1f58cdb1391 0x336e18b820287d7) (w 0x1fe441e8ab91035 0x1f3c58688349a37 0x346c45d4abf957e 0x150c2cb4b0d9206))))))))) (q (q (q (q (q (q (q (q (w 0x273e1d989ce9a37 0x204a67cccf90ff1 0x40fb4d27836e 0x7ec373855b0de6) (w 0x16d42dc8cde8003 0xa1c193823f0002 0x25c453e836d055e 0x1c5452a86ff04c6)) (q (w 0x7ee0af86dd0dc2 0x1eea11fc9731075 0x339c55d87ff0396 0x16d666582b88ab7) (w 0x20ca1b5c36b105d 0x3ba2dccd891aee 0x892077c09b03f6 0xae443286e784d2))) (q (q (w 0x219618b834d19da 0x106a305c0a10c15 0x20aa4b9c2bd0522 0x7c253ecb2d169e) (w 0x2aee07280e100ee 0x1f92665c1d90f89 0x782673c8a903b6 0x32524ccc5431332)) (q (w 0xeac48c4d2b892a 0x9bc48c4d2d86fe 0xc5c10049199a5a 0xf32696c37f06fa) (w 0x332c3f3495d92ba 0x29c6538882a9997 0x1ffa69ac5451991 0x29c653881d50392)))) (q (q (q (w 0x230a69ec3ad1a59 0x350646788c71a42 0x197a6aec1f10835 0x2fb26b2c31b099a) (w 0x8a415c4bed8142 0x2b046964d6b85ce 0x1a6e34d86d89583 0x197a36cc33517f1)) (q (w 0x10f25fcc105020e 0x76c3db447788ee 0x7043f54d2d83ba 0xb0412886e69ae3) (w 0x9d41c046e7857e 0x119e31184669aeb 0x18f2311ca1d15c9 0x26326c0c5bf0b82))) (q (q (w 0x18c24c6c967059e 0x2e5c4584d83859e 0x361e3da85e89b0b 0x1a3a092c1251b95) (w 0x1fe26a1c25b1a86 0x1d926ccc7d303ae 0xf226d2c17502f2 0xe2c43f46b98d72)) (q (w 0x23dc66c89149b4f 0x2f8c4874dad9266 0x109c13189a8921f 0x36c60af852697c7) (w 0x319a6dac9490eb2 0x1f0c16d808b0932 0x319e0f581e91152 0x71c3f88d8f1069))))) (q (q (q (q (w 0x230c0ee87c8838f 0x6dc41541dd91d6 0x1f626dbc8090fce 0xe4c43f4db98382) (w 0x36fe2138dbd82aa 0x1652613cc27118d 0x2344d449af935e 0x368c08f89429353)) (q (w 0xf841f185789b47 0x2e165c285989b83 0x2c026e2c497011a 0x75c3e74dc78cd6) (w 0x1eda696cd2d0fe2 0x26d466c4dcb8382 0x32cc41e49b594be 0x36e60dd8db89967))) (q (q (w 0x20ea662ccc51239 0x18040a947518ea2 0x37462138aa29b9f 0x98c0aa838910fd) (w 0x55648d88131afa 0x232440981bb1069 0x36c43a84a7194e2 0x23246cf88348ea3)) (q (w 0x8d45fe4a7d94fa 0x2dbe3068b6e9b3f 0x20f259ac3e11669 0x25426d8c82f092a) (w 0xb3c1e44dd3881e 0x37562ed89bc8793 0x332e6968ccb1191 0x2d82557c263155d)))) (q (q (q (w 0x23223a8c75102be 0x25ac468415582aa 0x2d8624a8b1a92d7 0x36e43ed81cd0ffd) (w 0x53c50a4db79b6e 0x20345a9882e9b73 0x109c24c89a89baf 0x18a446788d10f8a)) (q (w 0x26ae4d58d9c9353 0x24bc41e870d1101 0xc5413487a09103 0x21d618488749bb3) (w 0x37661bf8dd906f9 0x1e9a5f4c23717d1 0x1f413f4ddf92ee 0x8026f2c4f100ee))) (q (q (w 0x34fc37b806d02da 0x339e67388b29bdb 0x23dc478860f0bd5 0x16ee11685ba91e3) (w 0x25dc0b6820106f5 0x259a43ac30910ea 0x374441e4b819702 0x24826f7c8411076)) (q (w 0x26ac52f4cc5998a 0x1b7e16786de9357 0x19426f8c777001d 0x228c41e87f9023e) (w 0xb0c1c18c5e823f 0x76c3884df38796 0x37fe1c184f09bf7 0x380604582db1425)))))) (q (q (q (q (q (w 0x1e1a6f9cdf3079d 0x32f441d4e038dca 0x32669780c8997b 0x381637b806d1a7d) (w 0xc3663d8c790619 0x1bba6a4c02b1a91 0x21941c046ef9a96 0x8cc11482bd0362)) (q (w 0x4843fd41b18572 0x352e373801c90cb 0x21c04682bd0039 0x2bc64e48af09c0f) (w 0x4960978125104d 0x36f2704c5bd0961 0x19ac54c4dbd8a96 0x19ec44a4e0b950e))) (q (q (w 0x316a707c8e71c1b 0x362a708c35f06ba 0x1f2a6c5c1a11292 0x22c0d24dbb9b76) (w 0x385613b8b649c27 0x385e13b8d370bf9 0xb3c4b386fb1425 0xe6434846fb8136)) (q (w 0x386e13482a09c33 0x265259ccb390ee1 0x1ce270ec08b05b6 0xd8270fc5130a2a) (w 0x8845bb4e218676 0x254c4f882ad08e2 0x32040eb83cf0e42 0xbcc243888b0faa)))) (q (q (q (w 0x334459082c305c2 0x23d456b821f0c22 0xcec36185810ff6 0x2c041ad8bb311a6) (w 0x175438488a506b2 0x87c2c08bbe96ef 0x17544948b77176a 0x2a462558a9096ef)) (q (w 0x1b0c258861b1641 0x29a4580835b0ce2 0x24a45bb83571522 0x2eea548c709114a) (w 0x2ed64b78b779282 0x267a640c5d116a1 0x1fec4cfc2cf0136 0x160447a8a91126a))) (q (q (w 0x1fea711c905107e 0x20fc7118e258382 0x31cc136821e9c47 0x389e16f8be90572) (w 0x38a638483571149 0x389c715c35b0d85 0x38b638488a5046a 0x38b43ea88651c01)) (q (w 0x2a4449a89051c52 0x742c088f5107e 0x219641f8e251c46 0x2194548c35911a5) (w 0x21962c18709114a 0x22941ac82cf11a5 0xa440704e238e12 0x131a712caa70d86))))) (q (q (q (q (w 0x2412263c4d509ee 0x219467444d599d2 0x38c604d84709c5f 0x2412719c4a91551) (w 0x1f470d4e359c5e 0x2a444524e1b8752 0x2b47164a918e12 0x38b638488a506ae)) (q (w 0x320c7168a830fa9 0xd5c361890519d2 0x247c3fd81db06b6 0x22941a68a9110ca) (w 0x186c6684a838e12 0x2a0c49a4e3785c2 0xd6c1ab86c31c6e 0x24d2541c709114a))) (q (q (w 0xb0c16d82b912ae 0x21c7168a130faa 0x45c4368c83107e 0xd6c1ab86c306aa) (w 0x1c2445287fb03b6 0x8d45488865123e 0x1c244528a8310db 0x2a0e1e083ce92af)) (q (w 0xb6c15b80a70fa9 0x23d424a8a830586 0x31b43a189350aa2 0xdec1bf8d73069a) (w 0x1b0c4ab82690756 0x1fec0ed835b06ae 0x219448f8709114a 0xeac26242b79522)))) (q (q (q (w 0xd6c1ab86c3000e 0xf024abc709114a 0xb7c1e78935164e 0xd5c36182c305c2) (w 0x22943fd81db06b6 0x2a44432891f0e12 0x1b0c13589c09507 0x1c24452835b06ae)) (q (w 0x282a541c2b71506 0x9ac5418c6d8162 0xd6c1ab86c3056e 0x2292541c709114a) (w 0x20fa71bc7091416 0x282c04380af14a2 0x2d9c40e87210db6 0x22f454183830776))) (q (q (w 0x1b0c15b826b12ae 0x1fec0ed835b06ae 0x219448f8709114a 0x9ac50542b79522) (w 0x22941ad83570d86 0x37fc40e49578e12 0x1fec0ed8aa10796 0x2a0e5488865123e)) (q (w 0x46408e85151bc5 0x2684709859b0b32 0x2a0c39087290db6 0x7cc47a8b27107e) (w 0x19c02f80af0faa 0x13c4ab80a10162 0x21ac4718927001a 0x1fec0ed8357078a))))))) (q (q (q (q (q (q (w 0x219448f8709114a 0x13e15b89391522 0x241202fc1190d65 0x76c41f81a50242) (w 0x2a44432891f0ff6 0x255e39086db010e 0x162459384d50b35 0x247c3fd81db12ae)) (q (w 0x1ca44d08a9110ca 0xc5c1bc44d59c5a 0x1d0c01682b886f3 0x22f41c1826906f2) (w 0x2eec1e582c3103a 0x1b0c26a83cf1542 0x1fec0ed835b06ae 0x219448f8709114a))) (q (q (w 0x13c15b89391522 0xc1c43643799c6e 0x2eec390871306d2 0x96c13488bd0716) (w 0xadc49c804f06f2 0x76c1ad83570d86 0x247c38488a50ff6 0x34ea027ca9110ca)) (q (w 0x14c0d242b782e6 0x1b0a1bcc08900a7 0x1356128828d1c52 0x259c6498cd11269) (w 0x1b6c390835706b6 0x22944948087034a 0x13c4458a910e12 0x324c668486d822e)))) (q (q (q (w 0x11c447a49579252 0x19046d083ef090e 0x176410f85f10b9a 0x229471489571596) (w 0x1f5449a84d50e12 0x1d2c15582cd1c46 0x2a440d286e10dfe 0x96c08b804f1116)) (q (w 0x1c00681368be3 0x255e253859a8c83 0x12142e785f5043d 0xd5c1ad8e248beb) (w 0x17d638488a50bea 0x12a449a8e2312ad 0x241471785f5090e 0x22404d87d511ea))) (q (q (w 0x247c41f886d0be2 0x13c4458a9110ca 0x9cc6b144d589aa 0x4d42c48c73043e) (w 0x1c2445284d51922 0x135638488a506a2 0x247c2f8c1db0ff5 0x13542faca9110ca)) (q (w 0x12542c488f489ab 0x21b6432891f0b36 0xe0c5488c5d141d 0x388c253886c9507) (w 0x17d4027888b1522 0x20fc432890519d2 0x2d9e1ab84f090db 0x14f40c9833d1c55))))) (q (q (q (q (w 0x2d9c1c185491386 0x247c0b481df00ee 0x33a438488a51522 0x244a6d0c865120a) (w 0x2a0c4e185450b0e 0x17d4548891f103a 0x4cc09a874309aa 0x20fc432890519d2)) (q (w 0x2c9a26ac709114a 0x255c432891f0b12 0x2a4448f84d51b42 0x4cc09a87430bea) (w 0x24d4432890519d2 0x1c24452883f10da 0xffc1a885cc89ab 0x19143ea84b50952))) (q (q (w 0x175426a82c3059a 0x20fc09a886d126a 0x222c5488709114a 0x364c2cd4351809e) (w 0x19146c8848711ea 0x13c4458865123e 0x13561a885f5022e 0xbcc17c83570d85)) (q (w 0x1c2445285d509aa 0x2a4226ac9051c5e 0x17d47118743894e 0x28e2436c04f1116) (w 0x244a079c4d701e6 0x1cec2c286ab02b2 0x23d443588e3044e 0x14144a58754844f)))) (q (q (q (w 0x25404780f3044e 0x238c49381a1034a 0x9847118a9110d6 0x165c027888b022e) (w 0x21b42cd849b093e 0x247c2fa83511c5e 0x17d4548894d10ca 0x3ce027888b1c46)) (q (w 0x24d2113c48712ad 0x3ce48284d501e6 0x135626e80eb1471 0xd440798c850fa9) (w 0x13c44581171522 0xd461e78a9081e7 0x219448f87430b35 0x1f541618e3289af))) (q (q (w 0x2a44027888b059a 0x51c20380428beb 0x1b2409883cb0656 0x1a9c00286c1176e) (w 0x3b46b7802100b6 0x1944718846f0346 0xb242fa88f50136 0x1b3c4f884d7059a)) (q (w 0x1dc43b3872b0dca 0x21ac47189270b36 0x2a44432891f0e12 0x2aa2021c04f1116) (w 0x4c602184870586 0x1ce42a7853f02c9 0x16400286b30da6 0xaac4b880ed003e)))))) (q (q (q (q (q (w 0x254c32881a3055a 0x24c41a887210db6 0x21ac47189270c1a 0x222c04d8865123e) (w 0x1643594005809e 0xab415580ed003e 0x1b6c4a986510346 0x24e46e181e30136)) (q (w 0x21ac4718927000a 0x123c027888b1522 0x247c02188f50912 0x121c590813110ca) (w 0x129c2cb40058086 0x247c0988005003f 0xf3a002ca9110ca 0x165c3b8872b0bea))) (q (q (w 0x145488865123e 0x87c57c86c280b3 0x2c84306861b06ae 0x5962c289128263) (w 0x4c40f1c9390a86 0x219448f8709114a 0x1640028043090e 0x2c02002ce35107e)) (q (w 0x1cac51340438ce2 0xd142cd87d50ee2 0x24a40988043090e 0x219448f8709114a) (w 0x38d4027888b1522 0x4c65958b2080b3 0x1f5445e81df1045 0x1dc43958a271776)))) (q (q (q (w 0x207409884870b36 0x13cc36185910a92 0x2c045d883570cea 0x247c49485d506b6) (w 0x13c4458a9110ca 0x38d438488a5000a 0x255a02cc0591272 0x38d4432891f164e)) (q (w 0x13c44587d5059a 0x162400243519522 0x87c4b68d62800b 0x22940028bbf06a2) (w 0x162ea80590e12 0x1449a8e2309ad 0x28e202cc04f1116 0x51c08d812309ba))) (q (q (w 0x15c48287fb028a 0x91c12082ad0552 0x388c43588e3124e 0x1b3402c849b093e) (w 0x1ca44d085970e4a 0x222c002893512ce 0x219448f8a91009e 0x1bac29f81648237)) (q (w 0x46c091c5d30ef6 0x126c24f88e3124e 0x165c02c849511ea 0x24d44b387291342) (w 0x2a44027888b000a 0x24e208dc865123e 0xe0c2ff868b0d46 0x46c31841478a7a))))) (q (q (q (q (w 0x1ca44d08597028e 0x222c7118a9112ce 0x24d4432891f009e 0x388c54882d5000a) (w 0x1449a804f1116 0x222c7118a9103ca 0x46e0028935009e 0x244a0a3ca570c61)) (q (w 0x113c2fd853f086a 0x17fc49888e30d12 0x244c21a85fa82cb 0x17fc0b28939143e) (w 0x388c5488865123e 0x24c412d8005126a 0x596027888b04c6 0x20741ab8bcd0d85))) (q (q (w 0x244c50f8bd51272 0x18c42db823d0b0a 0x21ac131893102ca 0x388c5488709114a) (w 0x23d424f804f1116 0x219448f8059092a 0x90629e8005126a 0x154078801b0f79)) (q (w 0xdb41b4895d147a 0x1c2443588e30482 0x388c432891f1386 0x1c9c50e87210e26) (w 0x1449a8a911b3a 0x2f02120c04f1116 0x372402a80f10036 0xdb41b4895d147a)))) (q (q (q (w 0x59409186308037 0x249c12082090036 0x127c384886b11c6 0x16424a88f50936) (w 0x388c432891f1386 0x2874390871312a6 0x24d45488d9d0e4e 0x156027888b000a)) (q (w 0x154103825d0035 0x388c384886b11c6 0x3674390871312a6 0x222c00289351522) (w 0xeac0a3401b809e 0x150c29f89390006 0xd6c2c28d331226 0x24a44ae822106aa))) (q (q (w 0x388c0798865123e 0x36743938a1d0a7a 0x222c00289351522 0xe38488a5009e) (w 0x2a4c40e814917cd 0x1fec41f891315d6 0x78c2c48585120a 0x6c45e800304b6)) (q (w 0x36744e187210db6 0x127c24d88f50236 0x219448f8059092a 0x1449a8e231522) (w 0xe71a804f1116 0x4640a180eb0341 0x2a442f88002800b 0x2fd2001c865123e)))))))) (q (q (q (q (q (q (w 0x9dc527401b815e 0x15604d89d6809f 0x11da02cc49513e9 0x150c29140eb88aa) (w 0x3ce119878881e3 0x46e2a880b10405 0x351a091c9f70a55 0x2e441a34147869a)) (q (w 0xe0c52f416584ce 0x321c527800e83c7 0x1984545420384ea 0x125c5c242078a0e) (w 0x90611a85ce8413 0x385a01ec03d1191 0x15fc2c18ca70612 0x8e4579425d8b02))) (q (q (w 0x21c04d8d4a8613 0xa5414d80e686a3 0x22142d18a8a880f 0xec5e286e2886b) (w 0x12260e087fc88ef 0x89226bc4570879 0x137619b8a8b051e 0x682190cc790641)) (q (w 0xeb4225454f824a 0x17c60e086568ba7 0x12c22fac4b10c79 0x87a31ecb210b86) (w 0x17844fe8af517a6 0x57c544896e8bc3 0x2c04021863c8ce3 0x289c2a987288c7b)))) (q (q (q (w 0x23ac0ee82e110f6 0x18f466884870f92 0x186c098834b0a92 0x178402188c310ae) (w 0x27120eecb010ce6 0x3c0058619104a 0x4c45908d2f0022 0x170c33981dd148a)) (q (w 0x10e58080430bc2 0x232445987a31025 0x2ee46c588b083bb 0x13be30684ee8aa7) (w 0x368a2f0c2e118c1 0xb3c5a846198382 0x19ce13b8df28c7b 0x18ca33acb5b15ad))) (q (q (w 0x8b4007468b85b6 0x1ac6a78a4d0666 0x16c45b28c0504ba 0x97613b857f0b02) (w 0x3832199c58118b1 0x1ace2c088e706b2 0x2eec1c1844b11ed 0x2a4c3f546c18796)) (q (w 0x23dc2b9880c8d87 0xf2c5dd86c10712 0x1b0636186db0e42 0x1b022efc26d0bbd) (w 0x239c35988c31ae2 0x160c41788ad02be 0xccc2bf858111d2 0x1b060e08a928d67))))) (q (q (q (q (w 0x2041d480f917ed 0x203444a8d631b52 0x1d543728aeb0cf6 0x1b0e34188e711d2) (w 0x36a4504877d17ed 0x19ec282889507de 0x3832364c50711ce 0x1b0c36484bf1b52)) (q (w 0x2ebc3f58a9f0242 0x167428c8a690d06 0x239c477857f0b4a 0x1acc2c18581105e) (w 0x25f436046c38666 0x70439586e50796 0x1ecc6a188f08d93 0x1b4e47b860f0f0e))) (q (q (w 0x19ec46183591129 0x160c41788e70d92 0x16b42d886530da6 0x1b0c4fe86870cc2) (w 0x1fac2c086b30666 0x19ec47346d38b02 0x210c3d446eb8b02 0x263c54a8d67020e)) (q (w 0x215c37588950632 0x1a1c33586d315ea 0x15fc2c083330d86 0xeac61c43338d66) (w 0x26f43df88570d87 0x160447785db0bba 0x2a12369c3330d66 0x19ec00188950b62)))) (q (q (q (w 0x1acc2c088e70cee 0x23da375c3330d02 0x160470746d38da6 0x23c41d48d308e73) (w 0x1e1c36986891bae 0x16b425f86c90ec2 0xc5428da90632 0x215c46187eb0cee)) (q (w 0x1bac39c835706b2 0x1acc19982570d02 0x160447488e7105e 0x149a199c5830afe) (w 0xdf435181490a7a 0x14aa364c3ab0d2a 0x235421381bb0eae 0xe7c4208933103e))) (q (q (w 0x1b4e1c183ab0752 0x5243648c630a55 0x327449946c998e2 0x1b243ae8a4b1a46) (w 0x1b4c1bd825b0526 0x31c40a483330b06 0x3272364c5ad0632 0x682369c3ab0d2a)) (q (w 0x1c8436d86eb8a02 0x207c46a81bb0796 0x1ce61c183a9073e 0x1d340d384ff08e5) (w 0x1e1c3c2809b0dca 0x96c1348d23111a 0x31c40a4873906f6 0x21044838933084e)))))) (q (q (q (q (q (w 0x1b4c2d683330b06 0x245227fc3190d92 0x1b2618c857f0da6 0x1b2427f8bf91acd) (w 0x13fe2bf831918e2 0x30fc3148a291351 0xd640718db7003a 0x96c1468291017e)) (q (w 0x304c6b9859f0b42 0x160c1d586950d46 0x3400485810666 0x3fc1aa822102da) (w 0x7b458846c998e2 0x1ce661589068da7 0x351435146c98d92 0x1ce41d5856b0d2a))) (q (q (w 0x86c2c1857f0d92 0x23e22b5cc7109fe 0x15fc2b589130cee 0x33ac4de456b89fe) (w 0x13fc2b5821f0436 0x13fe10982190d12 0x1a8c10d861f0f7d 0x69a30fc3ab0ad7)) (q (w 0x48470946c98136 0xe8402847398fb2 0x1cee4a588c480a3 0x794155825b0bf5) (w 0x18cc2ff89e110fa 0x1264462873b0f2e 0x109c48084250076 0x19d20f2c8c5185a)))) (q (q (q (w 0x175434b8611043e 0x1a5e4818cd10262 0x19ce51386730039 0x6239dc1cb0fd9) (w 0xd741c2474386b2 0x1d0e0da87431622 0x23123aac5711305 0x23146ee87430186)) (q (w 0x1cec40740c38e86 0x203c54b88308e77 0x1fb429781cb037e 0x30c3e588ff06ba) (w 0xf4c12883590032 0xe8439d41cb836a 0x1f2c1ac80190396 0x30c3e5803f0186))) (q (q (w 0x30e2138b14807f 0x19120e5c3a91461 0x35cc4ce473b8bb2 0x19ec45047438142) (w 0xd244f7477b9202 0x1f2c6dd82cd0856 0x152419b86e30652 0x20c4481803f0706)) (q (w 0x99c08382108857 0xd261a48a288f53 0x180448383ab1939 0x174416c87bd8bfe) (w 0xfc54586870dc6 0x26c1a48a128f93 0x10ac51281508693 0x1c2431585d51b22))))) (q (q (w 0x2974146874482a3 0x344c3bd442b8032 0xdfc64e827118a6 0x2aea3a2c3a90736) (w 0x11e41fe897704aa 0xc5437185dd0b9a 0x346c10381e08fab 0xe0c1d681cb18a6)) (w 0xe5c03f0032 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282280554095039643588122443815),(1,1982578),(2,86448526675461624815624211),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,788217355763310608),(12,12483739734),(13,8892118868581959327883),(14,1425454),(15,3579082729848245190688),(17,62871522110316105037914252),(24,96768768532615),(29,12886425686),(30,1008911881928704047),(31,704545),(33,1139543211372970062),(39,1058448728514699406),(40,869297544165040273),(41,14508844018487257410486286),(42,23879015370789649801011226),(44,34155733468823776454246414),(46,720663361888641039),(47,1012654900665982928595003195398),(48,544755279439118145865691332752),(58,8782736492798451267549151449448495),(66,435806883542358030672054009992),(72,14955417426364607916704153666395979791),(78,1032515441575152628214060523546),(93,927837191354318991),(94,12215107735),(97,32342344757422828875407377),(98,130869430062562644857184281),(100,9335147001362890719400),(101,6973711533059362496566),(116,1139543212648169648),(117,981899631356141706),(119,2312459641490674747247342876098591),(120,12765709902292852555850),(121,8670811988390866698375),(122,1139543209426657434),(124,8117414157133615882380),(128,103366643605651),(132,9003105606937009897652),(134,136125575894832257351907518491613175422997),(141,62568515887658852229988495),(143,708174244735740868142135894048),(145,1878051077896093722),(146,12215107607),(149,1094503915893080198),(150,8296213655892576140887563882840074),(151,12214067223),(152,16174940333),(156,1099011912359174291),(158,133606435012781),(159,5760432135305116150217077826986007),(163,6899906538518059737227),(168,40047192294845879511862189368508080175),(169,109411771653779054783848495),(170,318541518243955762372604826296927750938671),(178,601705659992725826765627555994),(207,1134992874514653270),(212,1017927327051800742),(214,824254950418817166),(216,56524034386059593308782751),(220,34156102417216046910119953),(222,3579078226246335963158),(227,123155906691105),(229,940940822302704097603273580630),(232,11806208973588706598929),(233,85771571437601),(238,96722330575308749361905696),(241,14020376745075893166172),(242,3894502445856234809379096686108686),(243,106114483200145),(251,1324087979945549830),(252,2170465435547780508135207559380998),(253,5821333838919109726230351664373774),(254,23757471843),(255,91819019944070),(256,94018043199622),(257,68915671611061580860604555),(258,124804368777350),(260,29319845682389374684241934),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,16242262243),(273,12282331222),(274,1026919682631098536),(275,7711175920357321605152),(277,792729753027223687),(285,819750800968704134),(287,747786512751789650465547075598),(288,124258102993071),(290,1139544311153000629),(300,15637487750),(302,8966176091094700744879),(303,8965959893569615552647),(304,279803768576604364068803043350),(307,133604757168309),(318,837765199746654346),(319,1053937981860438154),(320,1053944578930204810),(321,1053944579064422538),(325,601711705544278207633254908049),(338,1059696320886729280101571313679),(339,139104530292918),(347,68916852234211894783967389),(349,66498926925102680015872140),(362,202864257794080),(364,4169450606597081792544),(378,10671046742),(379,1139544311555899604),(382,864788446912544912),(384,1080969475564880016),(385,106695673137442950270910544),(388,124257096319111),(389,15100198990),(390,68915671624572380950904982),(391,1139543211641364653),(399,837769598330101906),(400,1089974476467519658),(401,8929061901822569136274),(402,129206173704365),(404,132505044066449),(406,63140865383266934065693321275441217602),(409,16107970638),(418,1085492868750647441),(419,76169411027718040785748122),(420,23878683261842879380979743),(421,132505379643537),(424,68915671611056628024205327),(434,13577366650333239771184),(435,8670811983992216232071),(437,708163969013848120573620240416),(444,14508844018487257410486289),(450,106114953085014),(451,122406174417886809864421391),(454,14206428078128464511811598),(455,9335137989216303423643),(456,9335151504965135564988),(461,130304678666394),(471,6493907013966452818001),(478,1139544311153205436),(480,794833976715789493584905240608),(481,564566551271195428713596698780),(483,708148853788291766816807837724),(484,1441214007528095791),(494,35365286459720864111280180),(495,14794739153262386675778),(501,1139544311757291745),(506,1058442130840871051),(507,212947450041573385342862573574),(509,133606434652190),(513,18136064199188363872485390),(515,7674696810111240904840),(518,16242311280),(525,53198934889708114599313542),(526,119310502117542),(527,1080911193931391023),(528,138554573168781),(532,15034163405),(533,594269254011736109784335859798),(534,12175328513094859710491),(537,139104530137289),(538,134156593668265),(547,133606435037354),(549,139104530170044),(550,1058458625931436205),(551,307042076882487431396084695084),(552,71335294353922738880110792),(556,129207784546474),(563,5111761502069355881076333819035788),(571,9335043398779714994262),(576,1135036860281618544),(580,1134975280180633631),(594,1661881594719895584),(595,194068164771872),(600,1085492869623087313),(610,6936818045462169100422),(611,34458075608697675058839570),(617,124258706972807),(618,16617236399593237087901235419493253126),(619,995415378242396298),(620,1094503916228755635),(621,127556637876359),(622,1099003667901030571),(626,133605831123122),(629,133605831155925),(630,85767947010076),(631,76473450479740094089068732),(632,56826155070416369027793036),(639,626470204061668954770253471917),(658,1099011915513610422),(663,1026919682966642856),(669,986403777450582091),(676,16174784685),(678,9335110961021469434012),(679,10552357352157611286554),(680,932341341542989959),(681,86446239720617418101612566),(684,1026944424931451080),(685,86871888756769),(689,128105319366710),(690,1139536064883155144),(691,1139543208487010334),(693,76473413581743948392005805),(694,1026944424931295389),(699,1080977169931051089),(701,106389051186294267465375761),(712,563003285641371677),(727,8412526041763226640530),(729,1090000867430719627),(730,8633913992795529773222),(731,3874140543242431954978),(732,981871590654828571),(733,13288988841),(745,1139544311152992413),(747,842273747780231325),(751,1058442131310518414),(752,1085470876840091821),(755,153824247165813226898073070772647151149090),(760,86441406191734919298015257),(762,8892393620598714802388),(769,12214525976),(770,100062068416599),(771,13577366650333038387277),(772,842269349196734606),(773,1058442681200550027),(775,8855491110951476633678),(779,7600878300365559554063),(780,2398346975798534291481),(783,76473413581743948391997613),(784,1135039063399416012),(785,1914144748181749864),(786,1080994218401956012),(787,72842392754699580916334624),(788,1080969473349263407),(795,1067481219825541326),(798,4169432579004432769056),(799,1026921332435476652),(800,10604437643),(803,53199119357155448965939336),(805,138546787393625),(806,8670987639222433071242),(807,9335061411529963667552),(808,10551893420373096783894),(811,86441406191725022686732313),(817,8560307163784455504039),(818,1675403390463148084),(822,1445717610041507888),(824,27506087995559712257204238),(825,11806974655895244636177),(826,127558517137614),(830,8892357563211104788625),(831,8043694749126906568850),(837,13577312604387119996945),(842,1139541010403442861),(843,8929016860327327694934),(844,139104060137653),(845,76473450448211049077776560),(850,9335151509912937783469),(851,14351864145614343323654),(852,105565331497128),(853,14499438098204019736582),(854,8633923006042299809964),(855,76472638611309126447677608),(856,122407096840672632358789126),(857,15101018190),(858,15089887040847405711394),(859,1139544312226996402),(860,202864257892400),(861,3514655),(862,3547451),(863,309519165923766794971811274812),(864,10551929459065653248025),(865,1139531665762640045),(866,1139539910891774106),(867,111225344855148633803726895),(868,10551893420373029634070),(870,3449113),(871,3547417),(872,1062978719373934731),(873,1013416031581216913),(875,3416349),(876,139102986346675),(877,3383583),(879,279805884528888647386187292704),(881,98967590600790),(882,3547423),(883,8412557569709665730702),(884,14794739135668052885538),(885,10551929468961325047834),(886,219909976670262),(887,842269349196906635),(888,50180385215554181418736295569766285346),(890,18943669321190374361728577888852500514),(891,1094478076094898330),(892,222108999925814),(893,34155069282441135797829663),(895,3481903),(897,3547439),(898,9298140884736309698590),(899,9298239962829606625341),(900,1982519),(901,8043492070650799079567),(902,8855419025868774957083),(903,29319845686869884500394006),(904,34155733486838174628306976),(905,3383611),(906,3416379),(907,29319845736439718850330655),(909,14020088509751603503133),(910,72846045714492014896480400),(911,80273610948675),(917,3547457),(918,16241623068),(919,139104395444254),(920,14647165200672710262850),(921,8633724794875492786192),(922,14942313105852063088706),(923,711649014735487006),(924,708148853788291758570403495953),(925,132505111232681),(926,86444025922138906705526810),(927,4612122915974116933661),(929,465521978510509595534057062486),(930,60152495897845717805615576414451154986),(931,3023183),(933,3481935),(934,3514703),(936,38883123725234639562891388470669000718),(937,3449175),(938,68009641239055374371422353),(939,190769629986848),(940,2842911),(943,3514715),(946,1080944184179867760),(950,8966144560396730990760),(951,9335151509361906786461),(953,127557241856135),(955,102815948316811),(956,1008911880251637793),(957,15704965226),(958,9003105611335123452051),(959,2974017),(960,32644945066125572801159182),(961,13577312602188029632529),(964,1058448728514674830),(965,10551929440373620023313),(966,27808651518889292021841934),(968,1139543212648267957),(969,842259452384034902),(970,76472675437228434505547921),(973,981871590655615111),(974,1876184),(975,96768768680078),(976,1026919683100868776),(977,1441187618846146589),(978,96723363809133160428855328),(979,8633918497494601515146),(980,8965959892469365686406),(981,133606837854421),(983,3416445),(984,1562766664964194318),(986,3383659),(990,73449143403057154993512534),(991,76473413581748347780825288),(996,40546383031820242374167229313927618608),(1002,22199054082211028575700032741957977406462896488534),(1007,80273610948632),(1025,1012662457632960654842441908230),(1042,15168299209),(1057,1058470169796780186),(1058,34155991763778151360233489),(1060,819754099772031030),(1062,837768498281513018),(1064,864771402066083904),(1065,133605831188693),(1069,14315123807345938333762),(1071,981883686357368922),(1073,1008905284121591904),(1076,1139544862318100653),(1080,1135006073687965820),(1082,8965964399368870273158),(1087,27808651491857247890653210),(1088,2676407964343780667517497733288232014229774350),(1089,72846340947973834312122568),(1090,16174940329),(1091,9335151511563211866289),(1092,34156139337730741036646417),(1111,102261091672122),(1159,940906974040123966614305194044),(1164,76472970648196653763477643),(1170,1080962878159519856),(1181,1139514620849135674),(1182,12322934001327489499206),(1183,125359158403281),(1184,2629919),(1185,1445673074652561430),(1186,8707921672962785788108),(1187,1292568831210160160),(1188,10551947470165694996502),(1189,238048629882912),(1190,157784281055264),(1191,34155991763778153507848224),(1192,133606435258566),(1193,3383599),(1194,12986944725439260139551),(1196,1103507265045233832),(1197,100617260703894),(1198,19647258394225192691089440),(1199,1508768004556062768),(1200,12765561280206010277917),(1201,309519165923712734181814820878),(1202,103366643761179),(1203,1441214007527989280),(1204,981886983952621703),(1205,8855301932278463569979),(1207,10551947470165694996494),(1208,11142315338119512449038),(1209,435807790716392139002450395270),(1210,8892199938323725557814),(1211,1094477525801844870),(1212,1441220604597854256),(1213,13423141001),(1215,91583030719768197303885838),(1216,10551974489564368805902),(1218,139104596893867),(1219,1445688469694529562),(1220,37782510941182860168790047),(1221,1139544312159510685),(1222,4169256920475211399182),(1223,127558516924591),(1224,132506319249583),(1225,139104530088114),(1226,19647258394216945615552526),(1227,1982488),(1228,37783211944481459865616416),(1229,134156593594569),(1230,80273610948694),(1231,279800745929950883774311161881),(1232,3514721),(1233,2892097),(1234,1445708812874547232),(1235,130304678666267),(1237,309519165923766780676683456544),(1238,3383643),(1239,1562802403186245712),(1240,96768768458887),(1241,8966176078997254119558),(1242,309519165923766794971609792538),(1243,71335294308875746952953994),(1244,1134987379708313724),(1245,134702255218834),(1246,1139536065151606984),(1247,9298240007366338158752),(1248,100617126535338),(1249,29319845722916825407553568),(1251,1414228693312036890),(1252,16980418780),(1253,12886392896),(1254,12215107614),(1255,869290946961080477),(1256,13892272158),(1257,100617260753046),(1258,16980418748),(1259,23879015370781403396653070),(1260,133606032556210),(1261,16309330098),(1262,103366643826827),(1263,824241204979908742),(1265,9298140900131283918875),(1266,16241918016),(1267,123157516910679),(1268,15033876576),(1269,139104530219186),(1270,133606502391978),(1272,3383631),(1273,34155733468823776722681870),(1275,3416411),(1276,133606435078322),(1277,138554102481008),(1278,139104530268376),(1279,2744607),(1280,24181431293125797785845777),(1281,15637282902),(1282,1085473624679514269),(1283,6040436766),(1284,127556637876399),(1285,100617059385486),(1286,1134992872366907451),(1287,8929061886975671803965),(1288,12322934001327489499150),(1289,2398292919958622093326),(1290,10551785325185745502233),(1291,8265123215508995563547),(1292,1022417731935420554),(1293,132505715417264),(1294,3481969),(1296,1135030266030686301),(1297,129206173802669),(1301,6494024117452704669832),(1302,3023211),(1303,1135039612953428137),(1305,9298244509318241452204),(1306,12550840474),(1307,1135039612953829577),(1309,2028404384168011861222355525255174),(1311,1085466478122491990),(1312,864791745313177664),(1313,8707921672960839467182),(1314,1085492868750647503),(1315,129207784136843),(1316,129207784038539),(1317,3481963),(1318,103915594293390),(1320,10551803340134145040398),(1321,100616858042432),(1322,3416427),(1324,1139544860908855483),(1325,1080959577744744497),(1328,13577366650333239574576),(1329,7084252354570109820987),(1330,8855301946026721869968),(1331,7084401006900703273116),(1332,125359426838732),(1333,927827291655487521),(1334,71333707672649395509747776),(1335,1026942225236975816),(1336,1008911880251736097),(1337,1135040162575352020),(1338,2292152473388911681105456876044358),(1339,1094477526070509718),(1340,1094477526070542490),(1341,869297544030929050),(1342,123158188507169),(1343,954875282531164297),(1344,119310837670022),(1346,1099011914909311159),(1347,1099011914909565140),(1348,1292583126337929242),(1349,16376332457),(1350,6715398548333900587023),(1351,869289845569798172),(1353,10551929440923711389721),(1354,1094498968359362743),(1356,73450656274819708553101480),(1357,14027399334),(1358,139104597278893),(1359,1094503917638238408),(1360,1441220604597633053),(1361,13356005721448725102666),(1362,13356040329),(1363,1630345),(1364,16174940336),(1365,12986944727638752886807),(1366,2398346963154150572054),(1367,264948790484262719457119920175),(1368,9335151511563212128460),(1369,1292586425275514912),(1370,29319698112917294823981070),(1371,846779546229530781),(1372,86441406101644783734988825),(1374,5801348568476083368658189708288032),(1375,1008893188419747873),(1376,6936818045462168944774),(1377,1589814654229102662),(1378,29319698112943136233275424),(1379,29319698112917294823981078),(1380,13577312604388730871887),(1381,132506319249577),(1382,133605831123154),(1383,871610736541905742518072639502),(1384,98967590600819),(1385,119861331779735),(1386,37782916796576828725092377),(1387,127558517113032),(1388,8966144539505473159327),(1389,1589839395724034140),(1390,1080994218401956011),(1391,8966176068551625236614),(1392,139104530301148),(1393,1058448728716075162),(1394,1657439569421631592),(1395,4612172457219889520669),(1396,72842392754699580916326432),(1397,10551947485558790660121),(1398,8855491099955487432747),(1399,1562802403186180128),(1400,9335147008512400982216),(1402,1851561),(1403,16980517057),(1404,15168102569),(1405,133605830877365),(1406,238048629981216),(1407,7600896314764337471503),(1408,16376537304),(1409,8855274904080005603375),(1410,71032435610616092207415434),(1411,1441249191900184608),(1412,133604757135541),(1413,544757696995555425099690688652),(1414,86447051377357769155674144),(1415,819708462119526429),(1416,869297544030847121),(1417,1508759207657734176),(1419,10551947470165627813902),(1420,869297544366383261),(1421,1080969471202172961),(1422,1585386379872575520),(1423,134705342693576),(1424,16175169744),(1425,10551893412126692425745),(1426,133606837780693),(1428,104576695564619044209549341),(1430,105559626096671),(1431,157784281153568),(1432,37782289463144990367801366),(1433,1950076232918024206),(1434,1008927827197239452),(1435,27808651527870649867649046),(1436,194076486410272),(1437,1139544860908806301),(1438,9298253519816232632522),(1439,792729753094414482),(1440,1878069771875745852),(1441,1085473625619144864),(1442,13577366650333239771216),(1443,15168037033),(1444,10552235715935009497113),(1445,1094477525197996179),(1446,132506319438024),(1447,86867928686625),(1448,4169432579004432777248),(1449,12765709898993713274909),(1450,264946977058585738679398121486),(1451,66498742345067554189582476),(1452,29319845722916825407553565),(1454,1139536064882999453),(1455,6641625096034969722911),(1456,8855301899840790323233),(1457,86871888371745),(1458,133606435012778),(1459,56826265750880811285102732),(1460,14020088509751939129436),(1461,869297544030838929),(1462,279803768576604378913216659487),(1463,1139543212648112304),(1464,76472970675220451356410024),(1465,1085495067505336465),(1466,133606502392010),(1467,1292601816894627872),(1468,1504253408134668358),(1469,9335147005764158841032),(1470,1139516820207952017),(1471,1085496717980573866),(1472,34155733486843122430631968),(1473,194068164870176),(1475,1026919682631073959),(1476,14020088505352482938909),(1477,16241639454),(1478,15168250022),(1479,819750801304248454),(1481,927803652155514904),(1482,29319845722916825340444701),(1483,309519165923712737481087778833),(1484,1139543212648243401),(1485,8043618171433854951451),(1486,1080981022584717456),(1487,1445681871819456526),(1488,8965941876972485672984),(1489,123615100291544634567647238),(1490,138554707157193),(1491,10588913033502559690766),(1492,1044959370579132584),(1493,111225787599529899735777297),(1494,942104),(1495,127558517203150),(1497,1135040163179331785),(1498,37782289463144990367801358),(1501,1441220604597854240),(1502,11806479192865622065184),(1503,132506319528142),(1505,1139539913106481325),(1506,139102986395829),(1507,1085492869622997168),(1508,842273746773524627),(1509,842273747780214938),(1511,122407096840658888262115334),(1512,16175169705),(1515,1441187618846318624),(1516,133606435135689),(1517,124257096310953),(1518,76169927396920719559073873),(1519,8966176069101918019757),(1520,131948912320601),(1521,264946674421302480245042307086),(1522,128657893703769),(1524,96768768483463),(1525,827014676003959742973000204302),(1526,1085463728873414795),(1527,1058449279075868826),(1528,133606435135701),(1529,8892380107049778143374),(1530,1085463729074946190),(1531,119861331779730),(1532,133605830647955),(1533,8633913992245169733770),(1534,1085463728604979342),(1535,127558516859049),(1536,29319845736440270149992480),(1537,1094478076094881962),(1538,8670987648019868237962),(1539,819740900598399009),(1540,1094478076094660755),(1541,7121294492848293650486),(1542,8597119583838905966732),(1543,133605830910133),(1544,96768768688297),(1545,103366643761299),(1546,12215050379),(1547,10551947455322220896270),(1548,85768417255452),(1549,8265082710607321956496),(1550,19647258443765338347929626),(1551,9298023808193931911324),(1552,6936818041062713122950),(1553,8966135548799832473746),(1554,1017922379652120710),(1555,981890278393331745),(1556,702630267856855129),(1559,15167774855),(1560,8892357583554284716208),(1561,824246153117778006),(1562,16175087782),(1563,76171182140358783877128334),(1565,584376614251204040031361687691),(1566,134156727967954),(1567,711647911263723535),(1568,927828394320977935),(1569,13577312602188029493265),(1570,34154552692529633180172302),(1571,36558191914892600202963949795669016714),(1572,8264843975289668640829),(1573,4612208486566060097565),(1574,7600896314770914394139),(1575,12987070831177165439005),(1576,14631223386),(1577,16912924796),(1578,15033172023),(1579,7600923336362504347663),(1581,8412526042313250930856),(1582,846779545692659851),(1583,846779546095444138),(1584,846779546095444141),(1585,9298212923638247186507),(1586,810742502202261534),(1587,306285038045603313554438016910984563081247),(1588,864790096045736000),(1589,58035339234529919429312576),(1590,932345739925078155),(1591,7084337941660231131200),(1592,102816283992218),(1593,124258639724678),(1594,133606434980006),(1595,133606435258534),(1596,12550840490),(1597,11745444009),(1598,76473487157030168680571050),(1599,121510666330258),(1600,8596691689091371499552),(1601,6862977020473640075402),(1602,292759816382890001),(1604,12322861933837510909966),(1605,1008923428546789520),(1606,8264857502583775559738),(1607,8892375604000980631728),(1608,824252750724522122),(1609,1067478468093370536),(1610,12322906976431257542726),(1611,12322906976431257542670),(1612,837748702038147105),(1613,986391685037899935),(1614,139104530301116),(1615,6715263404610951700495),(1616,9335151511563211866284),(1617,626471413208682846405227020459),(1618,15167963241),(1620,1032515441575152628765896966170),(1621,1876174),(1622,1135028616763613340),(1623,1630427866926506026),(1624,1053939631262097546),(1625,8855491084563197567006),(1626,623994626140594960057253593254),(1627,121510196109458),(1628,123709286932626),(1629,124256626532487),(1630,8634058098081557733406),(1631,1026944424327389329),(1632,113256207949902),(1633,1085496717980590253),(1634,9298240005718076661856),(1635,130303873360038),(1636,12987016787981905813536),(1637,123158188392481),(1638,70729023428980979902259366),(1639,128655344132265),(1640,16175169712),(1641,12147998750),(1642,1053965465221275735),(1643,16980345013),(1644,12765628834750780792858),(1645,842273747645841542),(1646,1139544860908757149),(1647,13355929156955920621615),(1648,594281947880267333963476230187),(1649,981871589849776161),(1650,8117274542246028476477),(1651,1008911882129981473),(1653,124258304319667),(1654,96768768655499),(1655,106114416099358),(1656,129203220398110),(1657,8375632554165831827623),(1658,1876192),(1659,7121262966551994310710),(1660,1080950782457413665),(1661,12987016787981637378080),(1662,76171182140359338062487722),(1663,7600761199081552486428),(1664,8744810635517526139046),(1665,15637733513),(1666,981899631557959818),(1667,8412733224389119934632),(1668,129207985979598),(1669,16175112368),(1670,1094475325906346131),(1671,601696894284332867983982583872),(1672,4929100957977402469016370397888576),(1673,13356005721448725102634),(1674,7084252339176946802713),(1675,1026933976819138728),(1676,8265069165717538734161),(1677,12987070831177367224352),(1678,9298240006267967209642),(1679,15033327712),(1680,12765628834200420999194),(1681,13355924648408021327914),(1682,8043492070650799120522),(1683,8264843959342521901081),(1684,8892389116999019921579),(1685,100949475383920686996774982),(1686,123154966519841),(1687,124806650757288),(1689,8412557571359201657000),(1690,106389641527147222668673053),(1691,65893947393870761792094364),(1692,1058449279075877039),(1693,68915671624569631903293594),(1694,76471457997153916479946886),(1695,1094478076094898346),(1696,856725237389638869256136818714),(1699,842270998598623371),(1700,824254950485975175),(1702,1657454962584387632),(1704,9298240006267967250602),(1705,1017926777765699718),(1706,96768768655375),(1707,10604142622),(1708,133601266843678),(1709,86869069873182),(1710,37222278540427220104779435308137676934),(1711,1022419931495760042),(1712,15235293356),(1713,15235211436),(1714,1094498968963309715),(1715,1094498968896159890),(1716,824246153117777944),(1717,1085468127255675049),(1718,98967590600728),(1719,10551929462364255281166),(1720,927784408554151967),(1721,846779546028318867),(1722,842270998598467723),(1723,981870484633411611),(1724,86446239585456102966550542),(1725,1085491767225467048),(1726,8265123242997524987979),(1727,8633913996085943459883),(1728,16175112400),(1729,13577312604388730609711),(1730,36225235722844402671085378305479933969),(1731,1860046026913366090),(1732,711654509138894875),(1734,102265185058839),(1735,1008885483583037465),(1738,279803768724178316658479456278),(1739,12322780866295170981919),(1740,1080943082922844193),(1741,869298093987979409),(1742,11806425149670160719904),(1743,1085468127255470222),(1746,8855279415932480438384),(1747,309512818472836928721450778650),(1748,1099011913835569335),(1749,1085463728873529489),(1750,856730678146176996341057290266),(1751,130304410247341),(1752,8855364983771751915550),(1753,6936696433977169379421),(1754,27808651527885493341773846),(1755,105563720744993),(1756,10551947467966604615705),(1757,711647911733485583),(1758,4612095886679368613917),(1759,309517351981630540618521722909),(1760,1135030266232520905),(1761,123315045737123898500644930),(1762,29319845682389375690997777),(1763,133606837780661),(1765,648554082684100624),(1766,711616025426518031),(1767,896306371543924372040243961903),(1768,109412398870107956041179215),(1769,1094503917638262985),(1770,1139538814132035805),(1772,73450656103665879947215002),(1773,15772442679),(1775,73450877460084016599351430),(1776,124258639724687),(1778,38883732415425284521873329400270962833),(1779,86444025660926280027340826),(1780,824255500577259655),(1781,13892272214),(1782,8965964399369407144070),(1783,7342856270845887489854323978526750),(1784,8412557569709195894923),(1786,9298244509318241452203),(1787,133606434791593),(1788,106114416181334),(1789,34155733486838174628306969),(1790,1094507215904841937),(1792,34155069282428490340286481),(1793,2973983),(1794,1094478076094898315),(1795,792726998207307791),(1796,1085492319867273425),(1797,73450656274819710700585128),(1798,113261912186958),(1799,13825917006),(1800,1026926829725147308),(1801,10551893412126692392977),(1802,1094503915624816815),(1804,14020088509750529499165),(1805,71333523232276441975726225),(1806,279798327561780294207553060881),(1807,123314123386405014953541657),(1808,134703060795560),(1811,8929151969417539928209),(1816,12322785372643577421855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049251 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa43a282210fa9 0x72c1bf837d04b6 0x7f40a889030856 0x5245e7880f0eea) (w 0x1ebc4d081a11b72 0x25436d89530f6a 0x1c843918729010e 0x32141e78a130f96)) (q (w 0x16143f6812518a2 0xd24473858111f6 0xfc46c8859033a 0x6444b87090cf2) (w 0x314a0a8c2a3078a 0x125466483c10a86 0xfc2c488e712ce 0x78647d81511062))) (q (q (w 0xa2c6f242079206 0x2343e581df0cfa 0xf3c39089530556 0x1474103858911ce) (w 0x54441882a311fe 0x1dc41be83151812 0x1c241bf825b1296 0xbd401f88970032)) (q (w 0x20c42c181511062 0x22141b0420782a2 0x166448184870517 0x161c628854503c2) (w 0x81c407858311f6 0xdf418a894b0ee2 0x6444b8709007e 0x7860a88831078a)))) (q (q (q (w 0x240c24383370515 0x203c2a28cc90b32 0x162462888e70396 0x20c41e288fb0b0e) (w 0x268439187af02a2 0xfc1c183cd0e52 0x81e0a888310b06 0xaa60a885831061)) (q (w 0x12fc24382670515 0x26b44d085270b32 0xf3c48187210e52 0x16243f688e71bf6) (w 0x314415488fb0a8a 0x5240b5817b101e 0x544418820703c2 0x225c384803f0032))) (q (q (w 0x252c3b04151878a 0x24042128e1483c3 0x1b8a103ccd90a52 0x16c46fb8843181e) (w 0x16b46c387668517 0x121c33a85ff0b32 0x99c51f8aa919a2 0xfc2138523097e)) (q (w 0x2402154c5d511ce 0xaa40a482f58516 0x239c01f81e1040e 0x241c2e9880e840f) (w 0xaa629e85430a8a 0x240c1a4c4a71991 0x314447382a9040e 0x7401f85870b12))))) (q (q (q (q (w 0x225c384801902a2 0x9d41fe8200840f 0x37641bf8c090b76 0x16ec24186e6875b) (w 0x54400e88ff045a 0x141c18143c18032 0x128c4448c530b32 0xb7c14c87cb193a)) (q (w 0x35cc3bd8b3f0f7a 0xf04371813d04d2 0x14a425f842504ce 0xeb40a4803f0a4e) (w 0x225c3848151003a 0xfc0f0801911fe 0x68409384c683c3 0x127c24d814f0a4e))) (q (q (w 0x26840e58599101e 0x1ca436d89ad0f5e 0xf344e187210e46 0x14742c581e10706) (w 0x225c33c803f11fa 0x49e47d82071062 0x23e42c2834911cd 0x49e47d803f024e)) (q (w 0x121c6e38a3f1551 0xfc2cb85990a0e 0xfc0938903094e 0x54400e88970e12) (w 0xfc2a7412791f6 0x2c7444241cb9062 0xfc187847713fa 0xb9c1d28dd883c3)))) (q (q (q (w 0x28ca181c8ff147e 0x67c1818cd10736 0x72c0a4828b03c2 0x1dc41e787210db6) (w 0xf1401f85d51296 0x23ec093853d040e 0x1c2400c8151003a 0x5cc17a41cb912e)) (q (w 0x2b84629819f14c2 0x125429e86330bfe 0xaa447c858511ce 0xb5444b87090032) (w 0x23ec09381cb1206 0x49e0a8801d007e 0x1ef448386990dc5 0x18c40e5c5ff0c02))) (q (q (w 0x1774501894b0f2e 0x81e384803f0ba2 0x198462985470d19 0x1dd43e489fd0e6a) (w 0x16b40fe8c0f175e 0x18cc2f484910916 0x19e446c88fd0396 0x31442c088e7084e)) (q (w 0x9743bd82070afe 0x74384812711fe 0x1e1c00c889702a2 0x4e45fb428b8f66) (w 0x19ac6e3833705ab 0x1eac6478a3f04ce 0xd4423942f591fe 0x85411685bb07de)))))) (q (q (q (q (q (w 0x239c213874f0516 0xbd44818c510b02 0x23fc12e877b040e 0x49c2bf85831062) (w 0x225c3848151003a 0x1c9c3958a1d0032 0x317a093c03f079e 0x546134839f05ba)) (q (w 0xe12103c02f07fd 0x2b6c68d428b82a2 0x129431942f58a86 0xd7c4624303892a) (w 0x72c1814349824e 0x269c5634303807e 0xbc42438cd1024a 0x67400c803f0262))) (q (q (w 0xbc4181890285e3 0x1614473857f11f6 0x231400c88970e12 0x3742181c507024e) (w 0x240c3288c531c06 0x167409881250896 0xfc234858b0b46 0x31440ce88970e12)) (q (w 0x22240f387ca8783 0x240c0de81cb101e 0x160447d82f1024a 0x2ea42d683c111ce) (w 0xe7c0ce801d007e 0x1b8c1818c510a0e 0x23141ae828b0692 0x6444b8709024e)))) (q (q (q (w 0x29540e585ea8607 0x68466886dd1206 0x52412d82930a5e 0x16b43298c7106f6) (w 0xc0c34381251752 0x6741a486e3073e 0xd7414588ff007e 0x225c3848127118a)) (q (w 0x2dac1c243038032 0x109c1548dc50f96 0x162462888fb11ce 0x7401f85870b06) (w 0x6444b87090516 0x109c64d88f88553 0xd26155846f04b6 0xc0c154c2a91061))) (q (q (w 0xc0e09388c506ba 0xa2a1a4c08d0691 0xd2400e838586ba 0xe741cf86e28783) (w 0x1f2c5b58df88857 0xd221e0c42b0782 0xfc3e5873d0932 0xd245b58de68693)) (q (w 0xf044184349807e 0xaac2f6809b08d6 0xd240a4837f04b6 0xd74371801d0396) (w 0x36ea1a4c42b070a 0x1fb44c08db9151e 0x23ec62885891062 0xd2447385810b0a))))) (q (q (q (q (w 0xe1400e835d0dc6 0x1c0c37289f10f6a 0x72c31887970f1e 0xc0c2e885dd1406) (w 0x231400c88970e12 0x111c1f64303824e 0x2ea437185db04e2 0x2314607828b11fe)) (q (w 0x14943348019024e 0x1c2418189010b62 0x49c462835f112e 0x1c242d88af4824f) (w 0x28bc20f4303912e 0xb0c1af89fd118a 0x1bec46243498bba 0x239c418835f1206))) (q (q (w 0xfc2c08583191e 0x17321e0c5dd11fe 0xf0428d84110496 0xc0c1a485dd0586) (w 0x225c3848127003a 0x112c59c81e08783 0x23141678903145e 0x13ac27488fb1ac2)) (q (w 0xfc1a483c10a2e 0xb0c00c88970e12 0x742ee8213024e 0x49459941e18606) (w 0x17ac05587871062 0x240c16d86010f96 0x2a044fe8c53145e 0xafc0438483005e)))) (q (q (q (w 0x23143bd85ad04b6 0x2d1c6088cf30b76 0x17740f0828b1bee 0x1c2401f82150426) (w 0x49c1618019112e 0xa2e710868683c3 0xcdc09c89dd0421 0x239a108c66b062a)) (q (w 0x3144056854b136a 0x314c0a4817d0ef6 0x25dc407834713da 0xea414e83ab133a) (w 0x18243a180a10706 0x2fa410886e304d2 0x49c16182db0f96 0x1c240f08385118a))) (q (q (w 0x1782108c019112e 0x138461843038a92 0xc0c37182671b8e 0x23fc6688aa908be) (w 0xd2410889028693 0x6444b870903c2 0x304a108c1270586 0x1b821a4c77d04e2)) (q (w 0x17fc50a80e10c46 0x29ec150814900ce 0x9644ce826f00f2 0x79c4078b6b1062) (w 0x36521c2c5d10fda 0x16141c888e7033e 0x314a1c8c8ff007e 0x18b424d87af065a))))))) (q (q (q (q (q (q (w 0x1c3c36e8515130a 0x15146dc81bd06fe 0xe446288181029e 0x1a041a48385000e) (w 0xfc46c88fd0bb6 0x10ac44b87090cf2 0x79c407883103c2 0x2dac16181250fda)) (q (w 0x6458881ed11f6 0xb3c46282d10f96 0xd26108801d024e 0x9840de8deb11cd) (w 0x1b9450a4385807e 0x1c6c63887b30292 0x1a1c62986610ca6 0x376c3bd81cb13fa))) (q (q (w 0x1fb40f083491752 0x7b447d83850a0e 0x79c40781251622 0xb3c4628b6b1062) (w 0x7409382d10f96 0x6444b87090422 0xd8417882a88397 0x2c0428385a311f6)) (q (w 0x324c3bd837b0ca6 0x334455485491bb6 0x1b8c0e589031af6 0x6444b870911fe) (w 0x8440f081270586 0x86419b86ac824f 0x49c6078ddb062a 0x225c00c87090422)))) (q (q (q (w 0x259c04d8b9e8033 0xa6469c4127859e 0x160c6e641cb853a 0x49450941e18666) (w 0xa6464e832083db 0x34d447d4211851a 0x161c2c188e711f2 0x2eaa154c03f0b12)) (q (w 0x32dc32e42f185b6 0x4e410a83151bb2 0x14d408384ce8643 0x19dc00c434989c6) (w 0xabc6708b02870b 0x19ec00c42ad855a 0xf4c128852e8723 0x107e287859a8783))) (q (q (w 0x5c143832b1475 0xf3c00281430486 0x3012121c1a5028a 0x6ec3d142878b62) (w 0x31ec14a89248377 0x8d4195c3370572 0x19c560442b84ea 0x9d421580070582)) (q (w 0x30bc505442b846a 0x24941348a77043e 0xc5c3b2831106b6 0x2c8a235c2350856) (w 0x20f40a486731282 0xcac5f787d31b32 0x11ac3c483670166 0x2494134855111e6))))) (q (q (q (q (w 0x1d941ac88d106b6 0x10ac11a83170622 0xf2a195c23506aa 0x36946ba42438486) (w 0xcac09981350eca 0xb04050830486cf 0x2492215c27519da 0x2ab2235c35706b6)) (q (w 0x20f41c181490382 0x45c1b3837b0702 0x11ac134832b069e 0xcae3fc835911a2) (w 0x22ea1b3c6771205 0x23221c0c91102be 0xb9c608446b965a 0x10dc13c85fc8923))) (q (q (w 0x129627381988947 0x1c2a245c48b0e69 0xd3411d44a7820a 0x3aa263c02d0496) (w 0x9ec62e40eb80d6 0x17ec03284d68a6b 0x9c430a8bc30542 0x153e2978cd08a8f)) (q (w 0x154616d89471645 0x1e822e9c1c51c39 0xc446b582b905c2 0x2f0c187861e8bc3) (w 0x187e44089108c2b 0x1b142b28b5d0301 0x19dc00146239786 0x19ce28787b68c5b)))) (q (q (q (w 0x231233ec2cf14c1 0x32cc318468d8cee 0x9fa318c83d1082 0x1b0a34cc0e10522) (w 0x9d42f0456f8ade 0x24746628d828bc3 0x2f8448e46c39192 0x203c1cc89aa8df7)) (q (w 0x280c48088c5120e 0x1c63947098c5a 0x76c5c9470b843e 0x1cd613782a08e37) (w 0x1d0e49b82cf11a9 0x20bc41a86df1055 0x1b7e41a8705107a 0x194632889ff1b2d))) (q (q (w 0x2472382cc491191 0x1c223a2c5771a32 0x37c06e8475064a 0x1e45388a2103e2) (w 0x16142ee87a11be2 0x74003858104b2 0x1ff4167836484b3 0x9621b2c7f90fee)) (q (w 0x33d41ac83190622 0x36ec60b42598b02 0x18b45c5872d11f2 0x37c423ac7210db6) (w 0xf43148257079e 0x16140e38359003a 0x962384c58119ea 0xc4418c87090146)))))) (q (q (q (q (q (w 0xdfc2d985ca84b3 0x9bc14a82990e13 0x1df603c841a8ecb 0x11d41e747bd800e) (w 0x160453885850c52 0x11d4051877c88eb 0x740f8803d0eca 0xd6c1a687a11be2)) (q (w 0xc6467a825906b2 0x28e2c080070622 0x28e051827518d9 0x17542e684790261) (w 0xd6c18887a1069a 0x28e2c080a319ea 0xc441ad85490f41 0x1a6034806706fe))) (q (q (w 0x1a468580cf1b01 0x172a034c0a30176 0x9662de80cf8b7e 0xa5414c863b0e11) (w 0x1a042e6470984de 0x167c1ff84d109ea 0x12ac2588a690afe 0xdcc39a44d1800e)) (q (w 0x306c30e807b00e6 0x13440f887bd0976 0x9bc0348ba50e12 0x9646f881130f42) (w 0xc5c051834d06b2 0x4c4188831906b6 0xd6c1a682590f42 0x168c25d40698622)))) (q (q (q (w 0xf941f4879d1b02 0x1cc11a85e080e7 0x28c034827517da 0x1ce11a86ee80d3) (w 0x85c1ac834d0855 0xd3c13a8073061a 0x358c06787a080e7 0x1ee1a6831106b6)) (q (w 0x33e41e82cf0c61 0x44e6db87a513c9 0x9bc0bf839b0da1 0x11b41d78c3e84b3) (w 0x288c212806b08e6 0x2e2a186c29b183e 0x68c5c5437386a2 0xc341bf814906e6))) (q (q (w 0x9bc10d83110632 0x2a9c1f787771b6e 0x1c346648a16861b 0x1b7c51083510346) (w 0x23e40f08c1686e7 0x17441b9872d1716 0x18b4473830d0b9a 0x1b6c4f889a104b2)) (q (w 0x1c2c08987210e52 0xd341ac8db7003a 0x1cc03d821b0eee 0xc4418c80a300d2) (w 0x1cb4154869680d3 0x1e9439489a10c5a 0x15240d981b503ea 0x1ddc2c185fb00d6))))) (q (q (q (q (w 0x5e4137837f0736 0x15244d5890280e7 0xe0c31689071202 0x34b404f841a80f7) (w 0x1ea051c007036a 0x7401e80a300e6 0x288414d8c1f0362 0x84c137877706fe)) (q (w 0x160c0bc834f0622 0x1ce18c80690b0e 0x1ca03dc3110c7d 0x33d403d826f14f6) (w 0x1a603481790b06 0x17e2039c7111205 0x14b4543407b84ee 0x3302051c8530cb2))) (q (q (w 0x36c20d8c6fb092a 0x30a0f0c4870c86 0x180446740c38a86 0x18d43178743059e) (w 0x20f404d861e83eb 0x96647989371036 0x1b6c0a786eb16a5 0xfec659426f935a)) (q (w 0x1c8c3d7869304de 0xaa62a5862d0e42 0x153a186c6890f49 0x34943d4895b1926) (w 0x1bdc69f8e050f36 0xe0c1c588070632 0xc3618683cb102e 0xc6437b8337068d)))) (q (q (q (w 0x1b6c54985530292 0x1ffc090830d0e42 0x36dc40287d91012 0x1a2428e862d0cf6) (w 0x17fc28b85f4861b 0x1a4c58085d5106a 0xe6433082a90c4e 0x1ebc41588391c32)) (q (w 0x152c390872304de 0x2a146de88a88553 0x2dd42d8825b084a 0x1040a2431193da) (w 0x2c0428387e70242 0xc44467860111a2 0x19941ee87990dd2 0x137c19785ff0cc2))) (q (q (w 0x1a4c348828908a6 0x213c2a5818b0312 0x1060a788cb1182 0x19844678b6911a1) (w 0x14bc32e85b119a2 0x41c5fc895b1926 0x1e6c0c08d250f52 0xc6469f86f71c0a)) (q (w 0x1041c183931152 0x9bc36586d50f5a 0x2a8444888cd1056 0x19ec0c2854b0552) (w 0x10628e86770c5a 0x1f1446180c31191 0x23341a28a450962 0x36a438b88a88187)))))))) (q (q (q (q (q (q (q (w 0x2c9446484e10a86 0x2c8406187ab0cd2 0x30e2ff860111a2 0x132c271867f0331) (w 0x16c461e8a8709ce 0x6644128a6e8303 0x19c408380fd18ae 0x233428e84bf099e)) (q (w 0x14aa0c2c4251056 0x6263af81a10a02 0xc1c1b787190d76 0x60433481850cbe) (w 0xa3c00e88a902be 0x61613682710522 0x109457c8afb1532 0x27b45ba85b104b6))) (q (q (w 0x18b42ff80c3119e 0x224402088090a3a 0x30e41588cd0cf6 0x1094415825b0309) (w 0x2be44668a99027a 0x19ec44885b115f6 0x720c2c62d0a3a 0x263c46183ef00aa)) (q (w 0xfb42ed882512a2 0x604454866902be 0x116414f829d17be 0x4f421281850bf2) (w 0x16c457c8afb1532 0x19ec448851d0c5a 0x62202ac82b119a 0x17b43c387850dca)))) (q (q (q (w 0x6262c088c2830b 0x62e33d867701de 0x96c0c284270311 0x19ec44888cf1416) (w 0x109c27e8472830b 0x1d2c2c088c31a82 0x68c36e86e113ee 0x62c43b8185010e)) (q (w 0x14740af89891192 0xea469f4185919e 0xd6c1ab876d18d6 0x32bc6b34189919a) (w 0x1bdc69f816d04b6 0x31a20c5c62d0632 0x1f9a137c6ad074a 0x62c3c386e51692))) (q (q (w 0xd6c13783a90dee 0x61445483190312 0x20ac0618055119e 0x18b433d88091122) (w 0x20f202ac0410a3a 0x1cac37289670342 0x1bec4aa8cc48187 0x23cc2428333090e)) (q (w 0x344c6918cb3084a 0x96c344818b0bde 0xcc01585ad1a7e 0x359c102823914ee) (w 0x1bdc0b6851d0632 0x259a0c2c62d1c0a 0x614497883b1286 0x45c06187710f0e))))) (q (q (q (q (w 0x3344102823914ee 0x324c2978d67003a 0x34fc0a4816d04d2 0xea45ef86f71c0a) (w 0x86c10982190a3a 0x34920c2c62d0632 0x720c5c9d31a8e 0x6141a3818b061a)) (q (w 0x15402086890a3a 0x61631683190432 0x10b20c5c2130d51 0x148c29386010e82) (w 0x142427b832d0e62 0x165c664849b093e 0x1d843b887b30b32 0x19ec44e88930cee))) (q (q (w 0x259c00e426f8a86 0x6160c2818a8513 0xaa610d8dfd0261 0x2a62186c49908e1) (w 0x11ca188cc0f168e 0x1e14372874d1ade 0x22842138dd10f0e 0x18b42c0889504ba)) (q (w 0xeb2196c67b113e 0x1da444a87af03c6 0x13ec555814900b2 0x1b940d281a31ade) (w 0xcb444d854304de 0x78e33d889f0c5a 0x19ac13382d51b8d 0x28cc17388490196)))) (q (q (q (w 0x22840f188a30ac6 0x18b418885ad0b62 0x19ec44f86890a3a 0x28cc16181ec83c7) (w 0x16c441386890baa 0x31120f6c67b0c5a 0x209c0f688a3025e 0x2bd43b6412f8cf6)) (q (w 0x78c00e812f181e 0x227c413862d0a3a 0xca444a412f8cf6 0x78e00e8a8d0136) (w 0x78c11682e71969 0xe0c43a41e38bba 0x225439583fd079a 0x1f04689808b0f0e))) (q (q (w 0x228416182e504b6 0x16ec2d682bf0582 0x18b4188822d009e 0x78c4518087113e) (w 0x682027c67b0d12 0x82c0fc8bcf0252 0xf341ca83970de2 0x4a639587030dca)) (q (w 0x4a413783331135 0x224c3168c771142 0x228c167889d108e 0x7a407241ed8cf6) (w 0x9bc33e889b090e 0x211c44981290f2e 0x4a6167867b113a 0xfb4210846319c9)))))) (q (q (q (q (q (w 0x11444ae816d01fa 0x9ec100865f09ca 0x347456f882504b6 0x934094877b0b62) (w 0x7b411082490462 0x26c04a82cf112a 0x228c027801d151a 0x147411e85dd03c6)) (q (w 0x19ec44f862d0d12 0xc54356404f810e 0x344a094cc0f0b62 0xb0c45183cf0efe) (w 0x2fdc12d89b11b8e 0x4a443a813906f6 0x99c2d685b11142 0x32c3358315181e))) (q (q (w 0x4bc043804f1092 0x147433d8827100a 0x256c705404f8c5a 0x359c27285c30206) (w 0x358c18c8a85152a 0x28d411240cb8c5a 0x32c02741298496 0x154020851d030a)) (q (w 0x90c02b85ea809f 0x1b9436787b5034a 0x165c3b887670e56 0x22ac4258543115e) (w 0x2b9202bc7e5116a 0x319c3da85ab0f1e 0x1acc30084271ba2 0x180402b88b30ada)))) (q (q (q (w 0x176c2ea86851176 0xd52065c8b70ba2 0x25a4278412f8ca6 0xffc18d87c3080e) (w 0x17341aa8e01154e 0x1acc2c085a50b46 0x1a1c28c8a690102 0x180402b88b3025e)) (q (w 0x36340658219116e 0x147433d888f1ac6 0x16b431685b11172 0x13c02088071052) (w 0x1b3c12140cb80aa 0x1dc40ae872b0dca 0x150c45785990e1e 0x4c415484871166))) (q (q (w 0x1f9445a88ab1096 0x740438c82825f 0x1cac3728967034a 0x1e1c6e886b28273) (w 0x15c32088b30272 0x4bc45d86010196 0x16b441480551b1a 0x223c6b185b11172)) (q (w 0x32e316804f0cf6 0x15c57f85811165 0x4bc45d8601131a 0x16b441480551b1a) (w 0x18b46b185b11172 0x32c11a801d0442 0x15e027867b111e 0x2132065c4690d65))))) (q (q (q (q (w 0x175433a83570262 0xb34113412f9596 0x12a445987c3115e 0xd5c42681310552) (w 0x2b2c4c7801d025e 0x150c00f412f8baa 0x22ec4c7801d059e 0x18b433d888f025e)) (q (w 0x7e06588b3115e 0x20a4456899f0fc9 0x22ec4c7801d003e 0x18b433d888f025e) (w 0x32e16782d8803f 0x19a40c041399176 0x10bc148828f07da 0x180445c813d0bf2))) (q (q (w 0xb020aec8b70bfe 0x173c0d48483051a 0x57409c801d046a 0x176c2e8812f1176) (w 0xd5c00f85dd109a 0x18b428e867b111e 0x1c6178c828273 0x4f20aec23518e6)) (q (w 0x140c45c8d97084a 0x252c62286010e9e 0x741678aff0196 0x213409c88ad02ba) (w 0xd5c00f85d10bba 0x20a402b812f1176 0x19ec027888f100e 0x7e02a80410c5a)))) (q (q (q (w 0x13e15e82691c21 0x15e62d82290b69 0x29da065c667110d 0x97a097c0350066) (w 0x35c44174139805a 0x61669789d88303 0xc6453c828f0252 0x802094c3370496)) (q (w 0x1bda080cd3f0202 0x4a618c83550252 0x1b9406181a11055 0x189410c8c7c8187) (w 0x170464941a995ba 0x6160c2822483c7 0x24ba0f6c97f055d 0x199c32c41f999be))) (q (q (w 0x10e57b80428417 0x2f1a113c27116fd 0x6dc55c422987ca 0x6e135801a8463) (w 0x40211ec1e90ea9 0x16f41f541019c0a 0x97e2a58dbe849b 0x1ef203dc1cb00f5)) (q (w 0x33e458641cb8426 0x9ee01f873c84df 0x1882108c2950421 0x5e410141a98352) (w 0xb5610989728407 0x188a0aac1551211 0x71470042d98436 0xca63ce84dc8623))))))) (q (q (q (q (q (q (w 0xb52101c0af0405 0x6743a842d585be 0xeac1d38d2e865b 0x1a842318c9c865f) (w 0x17742ed832f07da 0xcbc35043458cce 0xe561618d5486e7 0x48a1cbc7811051)) (q (w 0x48e36e89d709fa 0xd52122c3b10489 0x2e1c00587a1026e 0x27545b840118022) (w 0x3424007439b8746 0x5246d943a7960a 0x18b21d6c52b0a46 0x115421d43af993a))) (q (q (w 0xf7603381ca8763 0x1fba1f2c50f1589 0x1664287864b0a86 0x349c3f843e98b36) (w 0x1b643d043eb96c6 0xe9c2ec8bfe87f7 0x1ec4293442b9986 0x29246a882bc885b)) (q (w 0x3014523837e8877 0x21044f18dac88a3 0x245407788be88a7 0x12a647b88411266) (w 0x12ee1d586950d45 0x20bc474815f1159 0x13760af8d2089a3 0x244449780ef1175)))) (q (q (q (w 0x138e136828689bf 0x116e232845b0bed 0x13d66bc8b9b0345 0x3012280ca470305) (w 0x19c0c1443b8876 0x2fec13582c08a13 0x24cc21386708a4f 0x23dc4208915117e)) (q (w 0x1ae03584408a9f 0x1106004800d0171 0x318c48a4553822a 0x2b8414e87a08ac7) (w 0xdea2dac9eb0896 0x4c22e0c39f0782 0x79c0e345e1890e 0x112c14e8ae08bdb))) (q (q (w 0x11bc5088d188beb 0x187e1318d228c3b 0x8aa305c2df0c15 0x7c4042422b85ca) (w 0x7c61098d62810b 0x188e08b81490251 0x3332313c54311ed 0x1f3a317c21319e6)) (q (w 0x22fa318cd8f1c26 0x18fe50688070732 0x23a2321c66f19b9 0x46c16046278c4e) (w 0x17dc0f185fc8237 0x13a449f88828bef 0xec1ac80188bfb 0x1996167801c8077))))) (q (q (q (q (w 0x19fe2cb8b610b29 0x1a5e2d88af50bed 0x1aa63358afb0a49 0x4144c946b38bee) (w 0x123c6e146cb820e 0x1fea247c5970b36 0x36dc55046d19742 0x325236ac82b0ffe)) (q (w 0x13f426087750916 0x109c6e8852303fa 0x1ed436a855f1066 0x1eb439589f1135a) (w 0x21043308b690f66 0x10042ed89fd0d0e 0x14f43248837105a 0x592245c3591ab2))) (q (q (w 0x20a425f81490632 0xe6457386bf136a 0x21043ff84270c02 0x15644de856d1066) (w 0xd64415853d1072 0x59428c848a82cb 0x160441741659ab2 0x20f441889cd02ca)) (q (w 0xaa41ad8c6482cb 0x27345c5816506ae 0x13063ac8aea8917 0x20143e081b91141) (w 0x18b400c41b99146 0xa5414c86a28ab3 0xa5414c83ae8d7f 0x240466c830a875f)))) (q (q (q (w 0x26b429484250bf6 0x231401f83cf0e42 0xdfc0a4801906b2 0xb0c1d7803b11f2) (w 0xa542ae853d051a 0x201a185c6bf0532 0x35dc458814f1b12 0x1afe1ac89cc875f)) (q (w 0x13fa36ac62d0075 0xeac098830b0a8e 0x1b5431680190dc6 0xc2e2bf859f0b02) (w 0x26c60b83c7101d 0x18b41ad8018878f 0x10ca185c30b09ff 0x93612689bd0b3a))) (q (q (w 0x37544fe430b8616 0x151e3338a8a8867 0x93418583570ab1 0xe0c2258a0e849b) (w 0x1b6c390824d0796 0x15fc1d7803b1526 0xec33b85831b6e 0x1b6633b803a8617)) (q (w 0x17d436fc3370191 0x272c374c35b0896 0xc2c36c88d30dd7 0x1f8a185c24d1392) (w 0xec4e4867b0dd2 0xec126830b0c5a 0x2e2c37489cc8617 0x9344e4830b0db3)))))) (q (q (q (q (q (w 0x272436c430b8b06 0x151a36cc583049a 0x1bbe12689c914d2 0x199c54e835f0ed9) (w 0xc2c12289c90afe 0x16047064245849a 0x914316430b8076 0xd040ca42458076)) (q (w 0x1e5442f83b90d42 0x1f3404381e9035a 0x17c470981a5003a 0x22641ac88c70382) (w 0x16040a484d102be 0x160c01d824d0afe 0x6b400e44d1848a 0x21c4488c570f8a))) (q (q (w 0x2a74350876d076e 0x1e2c33386431392 0x48426886c1034e 0x160c01d857f0b02) (w 0x1b6412682450daa 0x9341db844a89a3 0x112c1c183ca876f 0x13440e086db0e42)) (q (w 0x9141db86eb0db2 0xede12689c90daa 0x1f8c1ad85f50191 0x93432189c9076e) (w 0x1bba122c2450daa 0xede1268ae10c26 0x91601d867b0489 0x19ec44786e90c59)))) (q (q (q (w 0x91401d824d1392 0x92410385cc848b 0x119406f80e704a6 0x1542103c3e108be) (w 0x7143e04465838a 0x151c06444d19122 0x89449d837a8aa3 0xd8c4e483c307f6)) (q (w 0x27242a884fe844b 0x9341228bc5044a 0x31421e1c5830afe 0x6e64e6867b0372) (w 0x18b437783b7040e 0x10d459d80190666 0x1a0c1ad82550d3a 0x914126857f0b02))) (q (q (w 0x8941e185a50b06 0x9342bf8583178a 0x45c5564207848a 0xede35c8632844b) (w 0xf0e1bd865308a1 0x81a1fdc4990d15 0x10d612682450c2a 0xc3c2b7844b0351)) (q (w 0x9341d586a31786 0x33aa0d4c245040e 0x6a418c8435043e 0x9141038bc30976) (w 0x37c18041a9849a 0x6044614207852e 0xa6c1488d3e8303 0x9363248bb2848b))))) (q (q (q (q (w 0xdf41bf83150781 0x334422f8aa886fb 0x151c3ce86de8783 0x3fc4e944358896) (w 0x16c45fc44518636 0xe244c381ba8977 0xef62ba83bc8aa3 0x1f643f881d50fcd)) (q (w 0x15d60e688128adf 0x10d2205c40b09a9 0xe7460144358bea 0x314433d8bea89ab) (w 0x27c4155825b0bf6 0x16963cb878f0e06 0xfb2268c4d1104d 0x65a2f8cbf117b2))) (q (q (w 0x3403b8115067a 0x160401e801c867b 0x8e41ac8037016a 0xb0c422461387fa) (w 0x232400e850f0062 0x23442e88581007a 0xd643f387730baa 0x1f9c02681bf0c26)) (q (w 0x1f143b985dd0bb6 0x624404404d86b2 0x7428781bd17f6 0x161401e88c9118e) (w 0x2a43f381210b02 0x31d42c4882b009a 0x23144f2823907fa 0x29f2026c35910a2)))) (q (q (q (w 0x14aa0c4c3590b12 0x2d4079461382be 0x20ec36087f681e7 0x32c434c46159202) (w 0xd642c487788c67 0x34941d4819a8d07 0x31c4267834909ce 0x36a418c824514ee)) (q (w 0x134c340821f1ac6 0xd640f982390ee6 0x16242c280070012 0x18b413d468b8b02) (w 0x1c8469d86db0292 0x296c13883cf08ea 0x16fc1ad85d51ac6 0xff43b98c7509a6))) (q (q (w 0x2402683590472 0x743418589000e 0x3ce2c0868b01e6 0x166a13dc5810311) (w 0x121c36181f517c2 0xdec13889850c66 0x30c1d487710f2e 0x9463881491a4a)) (q (w 0xd641aa8117026a 0x200a061c01d000e 0x10942948e1f02b2 0x121430385431a36) (w 0x23e447d87ed120e 0x268447e88d910b2 0x18b424389ad143a 0x1c8439387291716))))))))) (q (q (q (q (q (q (q (q (w 0x1034167896716a2 0x162418c821f05b2 0x1a046b185810186 0x134c2ed85d10baa) (w 0x9ec11c83fd0ee6 0x1c004804d002a 0x7407980a90b0a 0x18246b184d28187)) (q (w 0x30e07980a90186 0x30c6418cf50015 0x3ce05a8233000e 0xafc07982530ee5) (w 0x642079c0b50466 0x3ca06dc0db01ae 0x1b043fc40f386ae 0x1dca0acc83d0702))) (q (q (w 0xe0c225427b8baa 0x1aec0fd853d054a 0x740ac8a7d0e2e 0xd641a180f3123a) (w 0x19dc0038009009a 0xff463a892f1176 0x244401d862d0472 0x9ec0618381033a)) (q (w 0x29f44c442a58b02 0xa9449b8581123a 0x22ec01d8359033a 0xa9613d89110186) (w 0x9ec15285891079 0x6246408772854b 0x1c004804d059e 0xda16cc0f3003a)))) (q (q (q (w 0x143c1a781450072 0x1b0c067865d0242 0xf9c2fa84cf06ca 0xd64242843f08ae) (w 0x31d4061803b0ba2 0x1a042c483fd0472 0x1b342698d630ee6 0x259c3938a1d0e4a)) (q (w 0x2402682d9090e 0x624079801d000e 0x363201cc27b0b0a 0x8fc0d28abd04c6) (w 0xe404380a90556 0x259c39086db12a6 0x13406182cf0b12 0x8e463a80070012))) (q (q (w 0x624079801d07fa 0x16042c282a50b0a 0xe6061803b0c5a 0x1ff442089e31525) (w 0x2a61c586f4809b 0x253a061c3971075 0x40c09440cf859e 0xc6454a8d67020e)) (q (w 0x9a417082b881e7 0x16cc4db41898466 0x8ce308895104e2 0x18b45c583c711f1) (w 0x44c39086db047f 0xd6400e8db70666 0xa9633b880e84f7 0x17ea16cc21514c9))))) (q (q (q (q (w 0x19ec402434f8c22 0xe0631e801c86cb 0xe5e4b389a319f5 0x34721feccfd0bf1) (w 0x2e5c415407b80f6 0xd0c1c8440d907a 0x10fe22f8b748723 0x30d222bc7ab1c11)) (q (w 0x7e223acb871a5e 0xb6c3eb41f98f6a 0xb6e5dd83cf126e 0x2fea242c3310a5d) (w 0x1212269c2050166 0x3002242c35504a2 0xc4c6b345b38a1e 0x121615884848bf3))) (q (q (w 0x1ea2fdc7471885 0xb441bc407b84ee 0xde65b784ee85a3 0x13be09885d50ce9) (w 0x37d202fc05f1c3d 0x8d45e446078baa 0x3a61bc80e88c13 0x357a1bcc08b1769)) (q (w 0x31e46344683852a 0xae41ac849105c2 0x1a0c1bd4491846a 0x257a341c2350572) (w 0x12642e6846f0ba2 0x131421287c5005e 0x34cc14a832505be 0x1e2404388cd04a2)))) (q (q (q (w 0x46c46182b90586 0x12444688235062e 0x214208dc35904ee 0x1a0c07f8d49148e) (w 0x9dc08d89d315c6 0x19044e9411b86b2 0xd645058c6f10a2 0x231c26186708923)) (q (w 0x27b40df85850006 0xa6421287c50172 0x34043832505be 0x23143f38a411056) (w 0xae463d84910266 0x46c45482351416 0x279208dc9d306b2 0x9e4428810313f2))) (q (q (w 0x46e1ac89d30236 0x46c0198c7513c9 0xce11a835913a6 0x344208dc35913c9) (w 0xd6415c8cbb04ae 0xa644f64279846a 0x9e4129852f18d2 0x233463b85b10626)) (q (w 0x46c019823506b2 0x384a019c35910ee 0x17ec1864253837e 0x16b46b288c684f3) (w 0x327446a8d1300aa 0x31a412d81e3051e 0x1614463431386b2 0xa5406588d500aa)))))) (q (q (q (q (q (w 0xd5c63483130572 0x233c11a862b06b6 0x1b7452a8033118a 0x45c3f381bf034a) (w 0x2c4428831b13a6 0x2dc415811b016a 0x282202ac35910ee 0xd6c23a813108f6)) (q (w 0x15446883570baa 0x1561ac8877119a 0x1c7205ac3591a1d 0x4c417082a91536) (w 0x23341ab835b08ea 0x15408d8877046a 0x2d1205bc3590f8a 0x2352189cd13145a))) (q (q (w 0x17441478313193a 0x16b45048d0100ae 0x214465d802f0272 0x233415c8ced04b6) (w 0xcc4678877046a 0x15e1ac88d10236 0x23146b7857f0ef1 0x1b944f88c97118e)) (q (w 0x310c13c87970f1e 0x234424c882b0ba2 0x32c46a42798f8a 0xc344f8878f14c2) (w 0xa5413c8a0907de 0x233c1618251060a 0x8d408d80b50066 0x2dc468849910ee)))) (q (q (q (w 0xd643e280551186 0x86409c828084f3 0xae4676805710a2 0x2d4220803304f2) (w 0x126443b82350236 0x15446180b711a2 0xc1202ac3590f8a 0xafc505828d04a2)) (q (w 0xd6443b823500aa 0x15c1738a4080af 0x15415f8a0b051a 0x1561ac8877046a) (w 0xa3452981f117b5 0x15404382bf1416 0x1561ac8877046a 0x21dc16f82e51481))) (q (q (w 0x36da02bc05506b2 0x1b940d281b50322 0x235430085eb0f0e 0xa446688c9d11a2) (w 0xd5c6b181e3051e 0x20ac043825b119e 0x45c0198451016a 0x31cc2d689d301ee)) (q (w 0x33b408d88510636 0x8d415f80ad0572 0x21dc02a805717d2 0x2c5a019c35b06b2) (w 0xb2c000405583f6 0xdbc4b882af064e 0x1b7437087150dfe 0x613181a70806))))) (q (q (q (q (w 0x1bcc0ad81570d55 0xb2c16381f70002 0x61318053071a 0x54a02bc4330869) (w 0x2fcc4a240b58bfe 0x34a456b40b78c6e 0xe9461040b7816e 0x59c0d980b70502)) (q (w 0x2fa411687df1ada 0x191c25785890b0e 0x2ff425a897b1456 0x15bc6d582ed0156) (w 0x1fc45a783c5036a 0x340c07240b79a5a 0xbb45fe80b70c8a 0x2d3c69680ab036a))) (q (q (w 0x4cc30140b78fe2 0x1f7c0b381b301ef 0x38c01380770237 0x6d42b782bf01ca) (w 0x34b405587ed078a 0x37020abc7f1169e 0x43c0c881930772 0x282c60a410f82ce)) (q (w 0x43c3ef81690366 0x161c068802712f6 0xb7c1728d6d0156 0x46c2b740278562) (w 0x2ac3f681b5078a 0x8dc69687f1169e 0x15bc01380df00ee 0x34b405583c5036a)))) (q (q (q (w 0x9e0ab87f1169e 0x1fd40d784850c05 0x9c16081570fda 0x1fc45a78d2d0156) (w 0x6cc6b4860281a3 0x1fb40da800701a2 0x1fc45a78d2d0156 0x37e63a800281a3)) (q (w 0x802087c6030fd9 0x2d9a08dc16902ce 0x35a4099833700c6 0x34408d81b3021e) (w 0xb946b680270582 0xf142b7815705be 0x2d3c69680ab036a 0x32842bc40278fe2))) (q (q (w 0x65c088834108ba 0x161c1fa833701b6 0x106c6b6823500ee 0x1f7c09d8077035a) (w 0x9c05b83c50ade 0x34b405581b505aa 0x3463f88b4f035e 0x2d3c06880f70fd9)) (q (w 0x59c3ef40d18fe2 0x6d406881b302d2 0x34b405583c50ade 0xa068c7f1169e) (w 0x103c33c84b9087e 0x36424280370fc6 0x1fd416082bf17f6 0x161c0038d050156))))))) (q (q (q (q (q (q (w 0x6cc0b582370b12 0x2ac1e281b50ade 0x1fc45a780b71a5a 0x180a013c0d1004e) (w 0x34401380b7826a 0x9e3f88b4f0fda 0x1fc45a780b70fd9 0x34633d87ec816f)) (q (w 0xb3c2f780750f0d 0x1fdc3fc842704c6 0x173c63a85d50b5a 0x3443f183230b9a) (w 0x1f842c487eb184e 0x5ac6738009004e 0x2940da80b70366 0x161c1e2856f1a5a))) (q (q (w 0x1ff203ac7f1169e 0xa1c06587f70152 0xb0c179828d052a 0xd541ad86d10c8e) (w 0x18b433b867b0fc6 0x161c2c487e90fba 0xa40da8b4f0fda 0x1c01387e100ea)) (q (w 0x2dc0d9816b19ce 0x15bc69680a5036a 0xa63f88b4f078a 0x1fb401482390c05) (w 0x98c14387f68053 0x35440e5407584b6 0x1e3412d8075010e 0x150c1c5871b10fe)))) (q (q (q (w 0x262c27787fd0ff2 0x1acc6738ad9084a 0x16c44d980f315f6 0x6d4696856f0fea) (w 0x1f842c487eb184e 0x19ec3f1862d004e 0x1fb41e285870052 0x369a03ac7f1169e)) (q (w 0x2d434f40a58a86 0x21fc3ae83831496 0x2a6131842719b2 0x14f42fa864315b1) (w 0x1ff4333835b0152 0x1fd46738263014a 0x18b401387e10ade 0x109c3f6867b0fc6))) (q (q (w 0x16243f580750fee 0x1fc45a78587184e 0x37c46ef40a5878a 0x2940b5835b0bae) (w 0x18b433d87e300ea 0x9c3f6856f0fea 0xf143f88b4f0052 0xd6c6388ad880eb)) (q (w 0x1fd430185d70632 0x15bc31681490fda 0xf143f88b4f0fda 0x150442d40a580ea) (w 0x109435940a98a7e 0x1d9c2ea867e816b 0x354c05a8523135a 0x1fdc2d88951184a))))) (q (q (q (q (w 0xfbc3f087eb155e 0x1dd40fe80a909fa 0xfc41f986b10d4e 0x1fb43f987e90fba) (w 0x19240b181610fd6 0x2d656185948153 0x4c455482f915b1 0x1fe433d87e31612)) (q (w 0x147c05a84870e36 0x309c3fa84bf0a42 0x1fac3f683c50b0e 0x141205acb4f0b12) (w 0x1d2c3a9847300ba 0x176291875d0eb6 0x359c0d983531829 0x16c4326800d013e))) (q (q (w 0x109421387f70256 0xd6c3f1409f8fd6 0x1e54321867b15b2 0x17429e85430ffa) (w 0x1fb43fa80a9016a 0x5244cb809f0fd6 0x161c2c483c5184e 0x148a02ec1b5169e)) (q (w 0x2a63a489f709ee 0x163c05484f908d9 0x265c04f805d0b26 0x1d40a480a519ce) (w 0x309c0da8d2d0ade 0x9c2c487eb0fda 0x1fc45a785870052 0x2d7c1e94027878a)))) (q (q (q (w 0x35b2014c1b506be 0x1761af81e706ba 0xe8c4ea81511c21 0x1f04045889480eb) (w 0xd2432a8a58813f 0x13543378ca2814b 0xbac17182dd0736 0x6431683a300ea)) (q (w 0xd642ac407586b2 0x244416887cc8153 0x199c4c240b59066 0x27542d48056816f) (w 0xf4a068c0a90746 0x3661d183590422 0x36406883a30895 0x6ac53d40d18152))) (q (q (w 0x121c38789cc81b7 0x1e6c253804b01c2 0xa7c29e83d1166a 0x6340f78125193a) (w 0x524109844b01b6 0x3640da80d114f6 0xe8c05480b706f6 0x91c2db404b86b2)) (q (w 0x2b2441087ff0216 0x2a4c08f8143028a 0x1dac37286cf143a 0x165c3018e0f0ee2) (w 0xd1420086870a0e 0x12c2b085650b0a 0x17fc29e828513aa 0x49403a801d193a)))))) (q (q (q (q (q (w 0x82c33380db031a 0x52457b844b014a 0xdec06c81b514f6 0x641d180a9016e) (w 0x6406889e706b2 0xa9c650404b86b2 0x12c1d183590cce 0x1d6054804b95ee)) (q (w 0x29600c867b1afd 0xa05bc5c312b1 0x32c00140d18cbe 0x36633185ca8197) (w 0xa06dc5b11aa1 0x33dc64f40f79326 0xa085c359112a 0x371c23a410f9696))) (q (q (w 0x10446a41118262 0x23142bf81a9118e 0xf601e80328237 0x36dc08d811f9396) (w 0x104473411b9012 0x4ae47b88e9101a 0x240c00e8d9f0f95 0x26d4043809b0116)) (q (w 0x152c00c890116aa 0x4ee0a780410732 0x282c15f83570a5d 0x26c00e835b046a) (w 0x48c60b4157810e 0x314c2b1890702ae 0x15fc0a7813b125a 0x188c0d241238352)))) (q (q (q (w 0x1c8436d81a309ea 0x314448a81571542 0x4ac08d8123121a 0x36dc2c0857f0352) (w 0x19c427e89d68247 0x109c40285b902ae 0x207c40c867b003e 0x48c40b880f1022)) (q (w 0x15fc2c08db70256 0x10442041238352 0x4ee3ff88311066 0x6a42bf8db70246) (w 0x15fc6db813a8247 0x55c0d1413b8352 0x34246db812b165e 0x6a408d863f0b02))) (q (q (w 0x48c2d880f3075e 0x10ea08dc13b0afe 0x17643b6412384da 0x4ae2d88c0f044e) (w 0x314c62880411009 0x6a408d80190cf6 0x2eba020cdb70afe 0x272421a85b50bba)) (q (w 0xd8208dc6670146 0xe84014404b8096 0x6740e4846b07d6 0xfa014c3150b1a) (w 0xfa09dc3190c06 0xdf20b3c31906ca 0x6d40b3816b0742 0x4ec0e7858d19ea))))) (q (q (q (q (w 0xa618c8029139a 0x47a09dc0270fcd 0xa40b3c13b03b6 0x1440e340298b1a) (w 0x13a028c58d16c6 0x2c640e980ab05d2 0x276c2c6816700a2 0x16340b3404f8052)) (q (w 0x5a61af8ad880a3 0x74c5b586ad073a 0x1ab20c6c9db1632 0x6345b183a10bda) (w 0x1634014804f00a2 0x1740e18cee8053 0x16345b181c70bda 0x228c0858962809f))) (q (q (w 0xd6433d877b18a6 0x32643a283d30586 0x2b640f38a050766 0x33d401f835d06be) (w 0x16340278589036a 0x223a02ec029003a 0x314c052880504be 0x42e33d877b18a2)) (q (w 0x16242c3805d14d6 0x7401f8359009e 0xa62c681670052 0x6d41ae89cf02d1) (w 0x176027858d19ea 0xd6402e867b180d 0xa6014803f00a2 0x325c3008b410e91)))) (q (q (q (w 0x168c3ce84b080a3 0x59e2c0867480bb 0x20ac42089791051 0x272c26883ce82d3) (w 0x11c43a7872b0cf6 0xafc00e8c410c52 0x16042e683ef005e 0x63619980190b06)) (q (w 0x171c15c810b0039 0x2c441e981090652 0x641b082ef03ce 0x1a1c0d483330b4e) (w 0x15fc545876d096e 0x2342084c5a30f3a 0x29b4463410b82b2 0x1cac4f8846f0792))) (q (q (w 0x15fc0fa87970f1e 0x137a0d5c3330352 0x6ac46887f90382 0xccc324857f02ae) (w 0xeda0d6c3590686 0x210441e8cb3059e 0x270400e81ad1056 0x6a41c182950652)) (q (w 0x17443ce84870b06 0x6b61ac85a30d0e 0x38c40ab8503034d 0x1cac37289f102d2) (w 0x160c0fa87970f1e 0xec1ac81a90666 0x22ec0ab8be282d3 0x5a441e892f1222)))))))) (q (q (q (q (q (w 0x72c16a82c3003a 0x524284818312d2 0x15fc0d680f9032e 0x1e742d3859f090e) (w 0x12b40d486210666 0x168c34385d1096e 0x160c1ac804100fa 0x36a4273819a82d3)) (q (w 0x10403e81690752 0x2a2c3b6810906b2 0x167c2bf85830cd2 0x32fc2d1879d0b4e) (w 0x106a084c5a30f3a 0x1c43348a8b01b6 0x3ac03283ed000e 0x12b408486971a0a))) (q (q (w 0x15fc2c084b70966 0x168c3ce85a70352 0x65c139818281b7 0x2e7207cc0f90542) (w 0x36c2c081098f56 0x5a42d88a8682d3 0xf4c02041838afe 0x11341928a2301f2)) (q (w 0x160c22f845508c2 0x3e62d3859f0afe 0xa5c682806f032d 0x167c2bf8581064a) (w 0xe7c020406f8b4e 0xf0c0d3c5830752 0x6ce2bf858104e2 0x3e402e8dd30979)))) (q (q (q (w 0x45207cc6690b02 0x11840308083001a 0x92c63b406196ae 0x60c34080f90eda) (w 0x36c2d1879d0afe 0xafc2a981928107 0x16042c1827f06ea 0x3e62cf85a700c2)) (q (w 0x634106816d1bbd 0x92c24380f918f6 0x94412b8a330082 0x3e623085830352) (w 0x3e400681711615 0x1042d3859f08c2 0x2a6c25e40f98b06 0xd6c519866901f2))) (q (q (w 0x95c12582511516 0x1e742c0876d06be 0x15fc04180db0b46 0x2e745ab40f98352) (w 0xd84079824508ae 0x15fc2c085830082 0x84c06d85a70b3e 0x1a1a08ac0f9034e)) (q (w 0x59e2d181670ca6 0x174412c85a50c69 0x59c4df855b1882 0xa5c16e8b57003a) (w 0xf4c00c8b9d0586 0x4541ac8b430b82 0x160c0d480f9034e 0x1e742d3859f090e))))) (q (q (q (w 0x20c1d880db0b46 0x2d5a07cc5810afe 0x6e41d983d3052e 0x169c2cf84b10666) (w 0xec2bf85a30f3a 0x160408483590b06 0x42607c808301b6 0x233c08ac1210621)) (q (w 0x20ec3fb87d1125e 0x94c0458ba682cf 0xe2c0ab80508307 0x1f0c3eb87d30f8a) (w 0x1192028c3330352 0x1fe43f3838b02be 0x60a0c6c7e50ffa 0x6a4028818d0242))) (q (w 0x1032028c3330076 0x21043dd882903ae 0x2d5a0c6c7db1056 0x12f422f8461035a) (w 0x167c2c086870832 0x64e02e85a70b46 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,85315250616269783067056964401563119205455799825580038),(1,1982578),(2,86448526675461624815624211),(5,1026919682631073927),(7,1026919682631073931),(8,8412539555310954938526),(9,788217355763310608),(12,1491030),(13,1085463729074856075),(14,1425454),(15,58034269075629479643529248),(17,62871522110316105037914252),(19,123149664657432),(20,1135040712464408609),(24,96768768532615),(25,12281446446),(28,13893034119),(29,1523798),(30,123158188712000),(31,704545),(32,1094498417395351708),(33,139104395919438),(37,9335146978823036633256),(38,708177872841491411418101768224),(39,106113476075553),(40,2676399798730738737526633120094353758280613919),(41,14508844018487257410486286),(42,2312459641489936854962546992660494),(43,1139544311690174680),(44,34155733468823776454246414),(46,132506252378321),(47,136129065463146919049809389030130734678022),(48,4462655062553335355883543346782352),(52,1135009922716950667),(53,1053962173398212751),(55,71032693878548321405345949),(57,594240538702696449274649370656),(58,16980123835),(61,9298240006267967332527),(65,1094503917168500916),(66,37222278540428429030599049937312366728),(72,14955417426364607916704153666395979791),(78,1032515441575152628214060523546),(79,7600878292668978028559),(81,134156727894237),(82,1053944579600277547),(84,1982657),(90,4868318094491412269968084883996694),(91,134702188298408),(93,927837191354318991),(94,12215107735),(97,4746544408705659745456456798027790),(98,130869430062562644857184281),(100,9335147001362890719400),(101,9335133493863080403058),(103,279805884528870633537433624608),(104,124258908258418),(108,1044959370579157166),(109,1094498418536382609),(111,129205905178738),(116,9335137998015148032176),(117,119860794843279),(119,2312459641490674747247342876098591),(120,12765709902292852555850),(121,1094498968896233655),(122,1139543209426657434),(123,139102315233394),(124,1094498418536439988),(128,8965964399369407094918),(132,8966131044650919035053),(133,708174246064059604523786567767),(134,136125575894832257351907518491613175422997),(135,842266599142613106),(136,8966203112691861160104),(137,792357796398584198723158638639),(138,34155364493402206418182161),(141,1139544311555801268),(143,15033958464),(145,623994324019996184319509258413),(146,12215107607),(147,34155069282436737415774239),(148,1094477526070411414),(149,73451135930706271206588603),(150,8296213655892576140887563882840074),(151,1094484123408851079),(152,16174940333),(156,1094477526070321287),(157,123158187483160),(158,133606435012781),(159,5760432135305116150217077826986007),(163,6899906538518059737227),(168,106115422871725),(169,109411771653779054783848495),(170,38884462676264131148999612585073926191),(171,1026921325656268815),(172,708174246064032567529772343361),(174,8338856165106819391661),(178,8966198607443301482526),(179,594281948101691359975843749967),(180,1094498418805055668),(192,927847086958428193),(193,264946674421302464850335809553),(194,8965928365623847772328),(196,8892172917275381571719),(197,12886393005),(198,5111761489374380171312192385843230),(201,2721021707565866119273204831752422478197268624),(207,1134992874514653270),(211,1094498417194262701),(212,2072801),(213,2676410689262531037183765128981189919934636046),(216,8855446074953323716689),(217,9039999100034848612525),(220,4868357726707958955210626092949583),(221,1441187618846138397),(222,3579078226246335963158),(229,6494033124651959435403),(232,11806208973588706598929),(238,96722330575308749361905696),(240,71334224208541891988955166),(241,130304208887976),(242,3894502445856234809379096686108686),(243,106114483200145),(246,3793251322183626716508730083762190),(252,1022611016632481673851699683375),(255,91819019944070),(256,94018043199622),(257,8412557569709665673355),(258,124804368777350),(259,4868293345967713892567445568340104),(260,29319845682389374684241934),(263,95117554827398),(271,16242262243),(273,12282331222),(274,5571209477223560241178),(276,132506252288176),(277,96218610016391),(280,10551929455767118389273),(281,328071252490241979401540918296033333977243),(285,819750800968704134),(286,8301958157414907936913),(287,708174850526816272953066774560),(288,124258102993071),(289,29233222134314316329596799642261265991261227237386),(290,1094477526070567053),(294,1135039611745673331),(300,41875550224951558840868848560834469920),(302,8966176091094700744879),(304,279803768576604364068803043350),(307,133604757168309),(311,10552618576337618305136),(317,5111766455643086264484014039744668),(318,837765199746654346),(319,1053937981860438154),(320,1053944578930204810),(321,1053944579064422538),(324,1441247545854009376),(325,1044953873692147880),(338,10469924892),(339,139104530292918),(340,133606837854381),(342,747788327911460538984306098190),(347,68916852234211894783967389),(349,66498926925102680015872140),(362,6457139636504540332166),(364,1080969475833340048),(365,96723363809126563359186976),(376,111225787599529899735916561),(378,37783211994024354503131168),(379,1139544311555899604),(382,864788446912544912),(384,1080969475564880016),(385,132503701938349),(388,124257096319111),(389,123707541864526),(390,12322933991431280402446),(391,1139543211641364653),(399,837769598330101906),(400,604188189827517859368984289455),(401,8929061901822569136274),(402,129206173704365),(405,1080966727188471920),(406,4746311655727807407251948566659086),(407,1139535512979595432),(409,16107970638),(414,544757696257672149702823518347),(419,76169411027718040785748122),(420,14832787611),(421,132505379643537),(423,1085496716369961130),(424,68915671611056628024205327),(435,16107069552),(437,708163969013848120573620240416),(441,9335151504415446753448),(444,309512515798619631598134616081),(448,6419975901588790714400),(450,1491059),(451,122406174417886809864421391),(455,9335137989216303423643),(456,55),(458,96218407903247),(459,34155733468823776118824992),(467,8670951612624034693288),(470,856711332602670283501880361034),(478,1139544310683238557),(480,16174915760),(483,86443951896467983325986847),(484,1441214007528095791),(494,6494033124652630548619),(495,14794739153262386675778),(498,240186664709775268365698596889),(500,106394770266938567907999776),(501,1008893188418838559),(507,212947450041573385342862573574),(509,13577312604387052888081),(510,9298240006267967348906),(515,7674696810111240904840),(517,136128400686889749762659555718424179056646),(525,53198934889708114599313542),(526,119310502117542),(527,12986944724889504055321),(528,138554573168781),(532,15034163405),(533,72846451619429427644367023),(534,27808651527870649867649038),(538,139104530170072),(547,133606435037354),(549,139104530170044),(550,1058458625931436205),(551,307042076882487431396084695084),(553,7018337715373481954060030612308060),(556,129207784546474),(557,129207784546445),(562,34155069282443883503108113),(563,5111761502069355881076333819035788),(570,1085492866602860712),(571,9335043398779714994262),(576,1135036860281618544),(580,1134975280180633631),(581,123709890478110),(583,8276094665860160089353458796740640),(593,1058470171138973835),(594,66498779342142890883367052),(596,343043510197258061073494111458073199894560),(605,133606434627731),(608,12802450262551355957273),(610,6936818045462169100422),(611,98417968996495),(617,579424551788798115483334361226),(618,1094480824873951402),(619,995415378242396298),(620,1094503916228755635),(621,127556637876359),(622,104576031409769848825667615),(625,73450914493201346062557322),(626,133605831123122),(629,133605831155925),(630,85767947010076),(631,132506319437997),(632,56826155070416369027793036),(639,1982633),(640,71032730812567764683939986),(658,1099011915513610422),(659,8633913992245639692430),(663,1026919682966642856),(666,1058449279075737739),(669,986403777450582091),(675,139104530137257),(676,16174784685),(678,9335110961021469434012),(679,41875428490876228158385511650449162254),(680,2398342465052081365018),(685,86871888756769),(689,9298212975317508284491),(690,1139536064883155144),(691,1139543208487010334),(693,76473413581743948392005805),(694,1026944424931295389),(698,8264843959344669401113),(699,1080977169931051089),(701,106389051186294267465375761),(712,563003285641371677),(727,8412526041763226640530),(729,240188176272914189469111025689),(733,13288988841),(745,34155069282443883503075345),(747,842273747780231325),(751,1058442131310518414),(752,16174653521),(755,153824247165813226898073070772647151149090),(758,8265010634868321919009),(760,1094503917369893068),(762,139104530170029),(763,1058470170803470504),(764,8966135553197677650066),(766,8892375604000712237256),(769,12214525976),(770,100062068416599),(771,1135039612953428139),(772,842273747377504403),(773,1058442131310518411),(775,8855491110951476633678),(777,12765556771658043711519),(778,10552591539343200886810),(779,7600878300365559554063),(780,2398346975798534291481),(782,827011653689239581708784320526),(783,109411734719758510718410799),(784,1135039063399416012),(786,1080994218401956012),(787,9298140911124588765262),(788,1080969473349263407),(790,1982551),(791,70730536107033769406750889),(792,708169407630230618701450911766),(793,579418808948415062281202778248),(798,4169432579004432769056),(799,1135009371148263485),(801,1139544311152943261),(803,53199119357155448965939336),(805,138546787393625),(806,8670987639222433071242),(807,9335061411529963667552),(808,23879015370789649801011222),(811,86441406191725022686732313),(818,95665095450673),(822,1445717610041507888),(824,27506087995559712257204238),(825,648571678628700176),(826,127558517137614),(830,111225787599529898595065903),(831,106394327427987208902737999),(833,8375664083211715469482),(838,12885844032),(842,1139541010403442861),(843,133606435012788),(845,76473450448211049077776560),(850,9335151509912937783469),(851,14351864145614343323654),(852,133606435209397),(855,76472638611309126447677608),(857,1094503917235552424),(858,15089887040847405711394),(859,1139544312226996402),(861,3514655),(862,3547451),(863,12953305118),(866,1139539910891774106),(867,111225344855148633803726895),(868,10551893420373029634070),(869,139104529637523),(870,3449113),(871,3547417),(873,1013416031581216913),(874,1982650),(875,3416349),(877,3383583),(881,98967590600790),(882,3547423),(883,8412557569709665730702),(886,219909976670262),(890,18943669321190374361728577888852500514),(891,1094478076094898330),(892,222108999925814),(893,131956428636249),(897,3547439),(898,8265006121920630620221),(899,9298239962829606625341),(903,29319845686869884500394006),(904,34155733486838174628306976),(905,3383611),(907,29319845736439718850330655),(911,80273610948675),(917,3547457),(919,139104395444254),(920,14647165200672710262850),(921,8633724794875492786192),(923,711649014735487006),(924,708148853788291758570403495953),(925,132505111232681),(927,4612122915974116933661),(929,9298239982621621100591),(930,1080987069696835665),(933,3481935),(934,3514703),(939,190769629986848),(943,3514715),(950,8966144560396730990760),(951,9335151509361906786461),(957,15704965226),(961,13577312602188029632529),(964,1058448728514674830),(968,1139543212648267957),(969,842259452384034902),(970,76472675437228434505547921),(973,981871590655615111),(974,1876184),(975,96768768680078),(977,1441187618846146589),(979,8633918497494601515146),(981,133606837854421),(983,3416445),(986,3383659),(991,76473413581748347780825288),(1007,80273610948632),(1042,15168299209),(1060,819754099772031030),(1064,864771402066083904),(1065,133605831188693),(1069,14315123807345938333762),(1073,1008905284121591904),(1076,1139544862318100653),(1080,1135006073687965820),(1082,8965964399368870273158),(1090,16174940329),(1091,9335151511563211866289),(1111,102261091672122),(1159,940906974040123966614305194044),(1164,76472970648196653763477643),(1170,1080962878159519856),(1182,12322934001327489499206),(1183,125359158403281),(1184,2629919),(1186,8707921672962785788108),(1188,10551947470165694996502),(1189,238048629882912),(1190,157784281055264),(1192,133606435258566),(1193,3383599),(1194,12986944725439260139551),(1197,100617260703894),(1200,12765561280206010277917),(1202,103366643761179),(1203,1441214007527989280),(1204,981886983952621703),(1205,8855301932278463569979),(1207,10551947470165694996494),(1208,11142315338119512449038),(1210,8892199938323725557814),(1211,1094477525801844870),(1213,13423141001),(1218,139104596893867),(1220,37782510941182860168790047),(1224,132506319249583),(1226,19647258394216945615552526),(1228,37783211944481459865616416),(1229,134156593594569),(1230,80273610948694),(1232,3514721),(1234,1445708812874547232),(1238,3383643),(1239,1562802403186245712),(1242,309519165923766794971609792538),(1244,1134987379708313724),(1245,134702255218834),(1248,100617126535338),(1251,1414228693312036890),(1253,12886392896),(1254,12215107614),(1255,869290946961080477),(1256,13892272158),(1257,100617260753046),(1259,23879015370781403396653070),(1261,16309330098),(1262,103366643826827),(1263,824241204979908742),(1265,9298140900131283918875),(1266,16241918016),(1267,123157516910679),(1268,15033876576),(1270,133606502391978),(1272,3383631),(1273,34155733468823776722681870),(1275,3416411),(1277,138554102481008),(1278,139104530268376),(1280,24181431293125797785845777),(1283,6040436766),(1284,127556637876399),(1285,100617059385486),(1289,2398292919958622093326),(1292,1022417731935420554),(1293,132505715417264),(1294,3481969),(1296,1135030266030686301),(1297,129206173802669),(1303,1135039612953428137),(1306,12550840474),(1307,1135039612953829577),(1311,1085466478122491990),(1313,8707921672960839467182),(1314,1085492868750647503),(1315,129207784136843),(1318,103915594293390),(1320,10551803340134145040398),(1322,3416427),(1325,1080959577744744497),(1328,13577366650333239574576),(1329,7084252354570109820987),(1331,7084401006900703273116),(1332,125359426838732),(1337,1135040162575352020),(1338,2292152473388911681105456876044358),(1339,1094477526070509718),(1340,1094477526070542490),(1342,123158188507169),(1343,954875282531164297),(1344,119310837670022),(1346,1099011914909311159),(1347,1099011914909565140),(1348,1292583126337929242),(1349,16376332457),(1350,6715398548333900587023),(1353,10551929440923711389721),(1358,139104597278893),(1359,1094503917638238408),(1361,13356005721448725102666),(1362,13356040329),(1364,16174940336),(1366,2398346963154150572054),(1367,264948790484262719457119920175),(1368,9335151511563212128460),(1369,1292586425275514912),(1370,29319698112917294823981070),(1371,846779546229530781),(1375,1008893188419747873),(1378,29319698112943136233275424),(1379,29319698112917294823981078),(1382,133605831123154),(1383,871610736541905742518072639502),(1384,98967590600819),(1385,119861331779735),(1386,37782916796576828725092377),(1388,8966144539505473159327),(1389,1589839395724034140),(1392,139104530301148),(1396,72842392754699580916326432),(1398,8855491099955487432747),(1399,1562802403186180128),(1400,9335147008512400982216),(1402,1851561),(1403,16980517057),(1405,133605830877365),(1406,238048629981216),(1408,16376537304),(1411,1441249191900184608),(1412,133604757135541),(1415,819708462119526429),(1417,1508759207657734176),(1421,1080969471202172961),(1423,134705342693576),(1424,16175169744),(1426,133606837780693),(1428,104576695564619044209549341),(1430,105559626096671),(1432,37782289463144990367801366),(1434,1008927827197239452),(1435,27808651527870649867649046),(1437,1139544860908806301),(1438,9298253519816232632522),(1443,15168037033),(1446,132506319438024),(1448,4169432579004432777248),(1451,66498742345067554189582476),(1452,29319845722916825407553565),(1454,1139536064882999453),(1457,86871888371745),(1458,133606435012778),(1460,14020088509751939129436),(1462,279803768576604378913216659487),(1465,1085495067505336465),(1466,133606502392010),(1467,1292601816894627872),(1468,1504253408134668358),(1469,9335147005764158841032),(1470,1139516820207952017),(1471,1085496717980573866),(1472,34155733486843122430631968),(1473,194068164870176),(1475,1026919682631073959),(1476,14020088505352482938909),(1478,15168250022),(1479,819750801304248454),(1482,29319845722916825340444701),(1484,1139543212648243401),(1486,1080981022584717456),(1489,123615100291544634567647238),(1490,138554707157193),(1492,1044959370579132584),(1494,942104),(1498,37782289463144990367801358),(1501,1441220604597854240),(1502,11806479192865622065184),(1503,132506319528142),(1506,139102986395829),(1509,842273747780214938),(1512,16175169705),(1515,1441187618846318624),(1518,76169927396920719559073873),(1519,8966176069101918019757),(1522,128657893703769),(1524,96768768483463),(1530,1085463729074946190),(1531,119861331779730),(1532,133605830647955),(1533,8633913992245169733770),(1536,29319845736440270149992480),(1538,8670987648019868237962),(1541,7121294492848293650486),(1542,8597119583838905966732),(1543,133605830910133),(1544,96768768688297),(1548,85768417255452),(1550,19647258443765338347929626),(1553,8966135548799832473746),(1554,1017922379652120710),(1555,981890278393331745),(1556,702630267856855129),(1559,15167774855),(1561,824246153117778006),(1563,76171182140358783877128334),(1565,584376614251204040031361687691),(1568,927828394320977935),(1571,36558191914892600202963949795669016714),(1573,4612208486566060097565),(1574,7600896314770914394139),(1575,12987070831177165439005),(1576,14631223386),(1577,16912924796),(1578,15033172023),(1581,8412526042313250930856),(1584,846779546095444141),(1586,810742502202261534),(1588,864790096045736000),(1592,102816283992218),(1593,124258639724678),(1595,133606435258534),(1596,12550840490),(1599,121510666330258),(1601,6862977020473640075402),(1604,12322861933837510909966),(1605,1008923428546789520),(1606,8264857502583775559738),(1607,8892375604000980631728),(1608,824252750724522122),(1610,12322906976431257542726),(1614,139104530301116),(1618,15167963241),(1620,1032515441575152628765896966170),(1621,1876174),(1622,1135028616763613340),(1624,1053939631262097546),(1625,8855491084563197567006),(1628,123709286932626),(1630,8634058098081557733406),(1632,113256207949902),(1635,130303873360038),(1637,123158188392481),(1639,128655344132265),(1640,16175169712),(1641,12147998750),(1642,1053965465221275735),(1643,16980345013),(1645,842273747645841542),(1647,13355929156955920621615),(1649,981871589849776161),(1651,1008911882129981473),(1653,124258304319667),(1654,96768768655499),(1656,129203220398110),(1659,7121262966551994310710),(1661,12987016787981637378080),(1663,7600761199081552486428),(1664,8744810635517526139046),(1666,981899631557959818),(1667,8412733224389119934632),(1669,16175112368),(1670,1094475325906346131),(1674,7084252339176946802713),(1675,1026933976819138728),(1677,12987070831177367224352),(1679,15033327712),(1681,13355924648408021327914),(1685,100949475383920686996774982),(1689,8412557571359201657000),(1691,65893947393870761792094364),(1693,68915671624569631903293594),(1694,76471457997153916479946886),(1695,1094478076094898346),(1702,1657454962584387632),(1707,10604142622),(1709,86869069873182),(1710,37222278540427220104779435308137676934),(1713,15235211436),(1714,1094498968963309715),(1715,1094498968896159890),(1718,98967590600728),(1726,8265123242997524987979),(1730,36225235722844402671085378305479933969),(1734,102265185058839),(1739,12322780866295170981919),(1741,869298093987979409),(1742,11806425149670160719904),(1748,1099011913835569335),(1751,130304410247341),(1752,8855364983771751915550),(1754,27808651527885493341773846),(1755,105563720744993),(1761,123315045737123898500644930),(1765,648554082684100624),(1767,896306371543924372040243961903),(1768,109412398870107956041179215),(1772,73450656103665879947215002),(1776,124258639724687),(1780,824255500577259655),(1782,8965964399369407144070),(1783,7342856270845887489854323978526750),(1784,8412557569709195894923),(1787,133606434791593),(1794,1094478076094898315),(1795,792726998207307791),(1797,73450656274819710700585128),(1801,10551893412126692392977),(1805,71333523232276441975726225),(1811,8929151969417539928209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049251 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x338c3e68d851221 0x198402888c7122a 0xccc0b3818d0326 0x1041b0816900ba) (w 0x121c2c182130212 0x20c06d85a30f3a 0x3e401d81a90afe 0xefc334806080a3)) (q (w 0x1db41af8a8b0082 0x160c06d80f900a2 0x169c2cf81a90afe 0x345a028c5a30f3a) (w 0x441b040618b02 0x14436a40118b06 0x36e02884fe8107 0x175433a8233043d))) (q (q (w 0x2418b83ff18e2 0x6a45d2857f0b02 0x184410f40f98956 0x2d5a084cb4d19a2) (w 0x2d444f241698752 0x17440b4855b04b2 0x29cc22a8461089a 0x16045ce84bd0c52)) (q (w 0x169c2d1859f090e 0x6a400e8ba50afe 0x13cc62341698b06 0xdfc1bd868700d2) (w 0x14bc14b82950c76 0x5a407c810900ba 0x167c2c1857f0b02 0x2e942d1879d0b4e)))) (q (q (q (w 0x51c05c40f98352 0x6241708bf50572 0x51e13485810b06 0x8d4505821f1bc1) (w 0x51c25e8455089a 0x6a45d2858104d2 0x36c1b0801101f2 0x1442d1879d0106)) (q (w 0xe12041c0510152 0x3ac0e540db86b2 0x14405440eb9a0a 0x31c408589028153) (w 0x174426383dd0356 0x3784617801d017e 0x15fc35d89c10cea 0xd842d384870b06))) (q (q (w 0x6a431085810426 0xa541c184b7095a 0xf2a07cc087051e 0x1ca431689e5007e) (w 0x25ec2e741478706 0x51c07c80dd154a 0x84c2d3829b052a 0x37a416a40f9843e)) (q (w 0xa441bd86d4828f 0x169c4bd834d01ba 0x746db823e81bb 0xd541bb896882d3) (w 0x65c150841b004a 0x15fc2c1807d0c8e 0x62610985a70b3e 0x44e089894102d1))))) (q (q (q (q (w 0x51c00e80dd0312 0xccc2d385830afe 0x12dc25681a90c42 0x160c61780be81bb) (w 0x1b520a3c581043e 0x30ec150814704d2 0x168c3ce80dd019a 0x12b4310821306c2)) (q (w 0x20c05480f9096e 0x37602881a9174a 0x279401f863d1205 0x13cc34385d10c5a) (w 0x167c2438b570336 0x44c0a3c5a70b46 0x37406b82df003a 0x2e942c1857f01f2))) (q (q (w 0x12dc19981a900a2 0x1b5206bc0a90106 0xa54192806f1a6e 0x1e742c1857f0a5e) (w 0x51a037c2130b46 0x6a400e827b00fa 0x288c1b084b70b06 0x144054806f01d6)) (q (w 0x35c2c0857f0b4e 0x2702041c0830426 0x35c037808304da 0x2a4028821306c2) (w 0x1bc27f801080df 0x168c3ce80510152 0x41c01b82048023 0x171403b80cd01a6)))) (q (q (q (w 0x19740cd81950b8e 0x167c2c180410cb6 0xcc41ae862d0b4e 0x2f400c83370672) (w 0xcec343858306ae 0x18b201bc5a30022 0x12f4230819b0082 0xd742d3859f0b02)) (q (w 0xd5c00c83370672 0xcec34384190b06 0x2c0401b85a30022 0x462d180110676) (w 0xde14b829516ad 0x1eea028c3790fa5 0x7143ed406f9b96 0x62037c06f03ae))) (q (q (w 0xdb2041c03b01e6 0x27b400140a98716 0x34e2d886a8819b 0xa06bc3911145) (w 0x196400140dd8cd6 0x3e632e800281d7 0xa089c5b10005 0x192410f414792ee)) (q (w 0x626333800282d3 0xa0c6c4c90005 0x133400141938996 0x66e18c8002832f) (w 0xa0d5c6690005 0xc6c00141ad863a 0x72e3248a72838f 0xa0e7cae10005)))))) (q (q (q (q (q (w 0x2c2400141d394ee 0x7be592800283af 0xa0f8c7ab0005 0x214c00141f592a2) (w 0x7ee272800283ef 0xa0fecb750005 0x13ac001420b950e 0x8463248322841b)) (q (w 0xa10fc5250005 0x2a7c0014227967a 0x8de54280028467 0xa11fcd3f0005) (w 0x36a40014247993a 0x966133800284a7 0xa12fcc230005 0x2f7c001426796f6))) (q (q (w 0x9ee225800284f3 0xa143cafb0005 0x32a400142979ace 0xa9e15380028537) (w 0xa157cb650005 0x1adc00142c19bee 0x4f609e8002858f 0xa165cad90005)) (q (w 0x2fe400142d19aca 0xb8e43a800285bb 0xa175ce050005 0x376400142ef9bda) (w 0xc4626c8002860b 0xa189ca790005 0xbdc00143158eda 0xc66705800285ef)))) (q (q (q (w 0xa18dc9fd0005 0x1924713431d95e2 0xc9660780028647 0xa12ec25d0005) (w 0x111c001432798ee 0xc8619080028653 0xa1a0c6f70005 0xaa400140a38146)) (q (w 0x27604e80028553 0xa0c2c1850005 0x40400141298252 0x4e609c80028203) (w 0xa1a2c9db0005 0x2b34001412f825e 0x5960b2800286a7 0xa1b2c5f50005))) (q (q (w 0x138c001436d8d96 0x326064800286df 0xa1bac6970005 0x151c00143798c86) (w 0x916122800286fb 0xa1c6c6b30005 0x13540014391877a 0xe762fc80028737)) (q (w 0xa1cfc4bb0005 0x10d400143a18be2 0x3ce07980028747 0xa1d7cd0d0005) (w 0x444001405780ae 0x4ae09580028223 0xa020c0410005 0x12c001411b8236))))) (q (q (q (q (w 0xa601480028097 0xa0d3c1a70005 0x192408441b38366 0x20e04180028213) (w 0x16aa001c0d30005 0x25ac45d40d38022 0xab662082ac8763 0xece11a8d1f075d)) (q (w 0x9a1dbc49f0bcd 0x31a4431802783b6 0xef624a8ac48773 0x22844518d2b1129) (w 0xd7c6058d9a8787 0x70c0ed88271122 0xf762878ab287a3 0x6dc3f143f18cae))) (q (q (w 0x2c3c44d41b7904e 0x20140db8583100a 0x41e0838cb8836f 0x1f040f3835f1091) (w 0x209c0e081bf1122 0xfd63f181b70b06 0x7643e08cf707a1 0xfd444d81db1122)) (q (w 0x3aa0dbc1b70fc6 0xd7444841d9897e 0x1f8c44d81db07a3 0xf421fac583036e) (w 0x1f8c1fa88270382 0x273c14541b7836e 0x63c17143d19092 0x12416080e7199e)))) (q (q (q (w 0x16ac2b68be907a2 0x37444f801103d2 0x16ac2b685db0d0e 0x12644f801103d2) (w 0xb941e8c5db0515 0x16ac2b6804905d2 0x12600881e9113e 0x1e1c3958bbd003d)) (q (w 0xc2d688a11ba2 0x224442483191146 0xba417282df05da 0x640db889f0586) (w 0x2a042dd42e99132 0xba40118be907eb 0x1464534851700fe 0x160c0f4889f0092))) (q (q (w 0x15fc2c088950022 0x119a024c1a9114e 0x84c39d823300d6 0x1fc0118c0d01c6) (w 0x7a428c8a690b3a 0x15fc00885810352 0xe0c1e9889080d7 0x1ebc390869112ce)) (q (w 0x1f8c32b86dd0db6 0x642ed86870cc2 0x15b411488a30a7a 0x124439806b0b56) (w 0x160444a81a9114e 0x7a40db8583104e 0x7a035c89f0022 0x44c67b88a101de))))))) (q (q (q (q (q (q (w 0x176c34380d901ba 0x6dc44f85ab0ada 0x1ac44a88270022 0x229c02488730b02) (w 0x160c2bf88990352 0x33da06cc01903d2 0x294077801f0736 0x14c12d83291142)) (q (w 0xb0c06c8a69024a 0x124439861700d6 0x160c41381b7113e 0x226400c8581112a) (w 0x19dc0d488a70afe 0x4942e940498032 0x1ae2b9827b0706 0x11940af857f1131))) (q (q (w 0x2962c188270716 0x209c052806b114d 0x1243e083850b06 0x21cc00088a080d7) (w 0x22742ee85bb0466 0x60db8893108e 0xd74424808116ad 0xfbc1f980011816)) (q (w 0x384c370874b061a 0x29a428b8019024a 0x6dc44f80d30a32 0x22440f587c1070a) (w 0x209c024809f00d6 0x2802000c8950b06 0x57c00c842d09fa 0x429e855f1132)))) (q (q (q (w 0x160444a809f0932 0x160c41381b71146 0x602487c1111e 0xe2c1e08721160d) (w 0xc7470988a70db6 0x29a428b81250ada 0x1f040db889f0a32 0xe1444a88270092)) (q (w 0x944145406b8b06 0x1ac0f885d5191e 0xe14447889f1122 0xd744ba406b8002) (w 0x7c42ea8c8f0103 0x41c2889f00d6 0x1ec5d440018b02 0x44c2ee838c80d7))) (q (q (w 0x11bc1f7842503ea 0x60c3a588a1061a 0x384c04584990dc2 0x6dc45181250666) (w 0x1243e08583104e 0x1f8c1c2857f1132 0x7c0408aa88093 0x6dc0d48011114e)) (q (w 0x22642c1801906c6 0x12602480010afe 0xd9412382950d35 0x20d203dc61b0436) (w 0x1072040c3eb16c6 0x19dc01f409f8822 0x34e0ed8574814b 0x4ec0698d151191))))) (q (q (q (q (w 0x36607e80d081a7 0x3be6ce82cf0cd9 0x99c0c48b991335 0xbb455441838c1a) (w 0x2aa40b4867483d7 0x5a2074c5d501d2 0xafc15c8de104da 0x3a42a484748453)) (q (w 0x8a462d40e99a16 0x9dc0b44229846a 0x9b61288af51822 0x14d41388d05069d) (w 0x4c4277854902d2 0x31ca145c5890b0e 0x2cc05782b3040a 0xf041f640af8b12))) (q (q (w 0x322c07481ca8167 0xd6c2ea8aa906ae 0xace33987ce81d3 0xd52114ccab0451) (w 0x270467683311922 0x259c43e42e9846a 0x1744343833b0452 0xd6c07489030f06)) (q (w 0x1cac50e88e70f96 0x125c2cc87710ed6 0x23ec3e588e70a8a 0xf433b880f11f2) (w 0x332c2c48587070a 0x8a2194c58301b6 0x79430e434f84da 0x3a44a589030e9e)))) (q (q (q (w 0xd3c43e808d059a 0xec3e588e70bae 0x332c2c4858711f2 0x160c06d803d0652) (w 0x1624174822881d3 0x3a633b80e88453 0xafc13b81691bc1 0x3a41c242cd8572)) (q (w 0x121c554874481d3 0x2aa464580b285d3 0xd6c11440b39436 0x2340f28c888453) (w 0x21f447c87cb11ce 0x1d9c4f886771206 0x141c66585870b36 0x2cc1148a5b05d2))) (q (q (w 0xf42c48cab01d2 0x347c2c180db070a 0xa2c17e408d8b06 0x36c15183010076) (w 0x2ba074c677011a 0x80c3738c330c12 0x32ac00c803b046a 0xb64074801d0b12)) (q (w 0x2be33b808d01b6 0xcdc4e989dd1921 0xec51f8d3318f2 0xb9c17086770032) (w 0x32ac074801d015e 0x11d2046c08d0b12 0x121c0d8813106ae 0x5ac3ca8476815f)))))) (q (q (q (q (q (w 0x150c152890703be 0x3a601d853d0a8a 0x1ca0d8c2230709 0x6c4109828b01d2) (w 0x23ec01f803b11ce 0x2341c2803d11f2 0x161c2c4858301b6 0xd5c6b18d0680e7)) (q (w 0x1ca074ccab06b6 0xc8c07440738cee 0x2341c282350b12 0x234039801c811b) (w 0x2d345df824c80e7 0xf8c2ed81ca811b 0x18fc53188d48363 0x87410d8ad08397))) (q (q (w 0x19ec37141e5842e 0x80e10b821d0436 0x16fc2de834d0b95 0x7941a28203113e) (w 0x40c01c813683cb 0x25240af8a888207 0x72c31f88a88407 0x2f608180bc8397)) (q (w 0x40e44c8203111d 0x31fa05ec5890179 0x7941f642178a66 0x8760f285648437) (w 0x29a2114c1e50b5d 0x794007424d83ca 0x2e0f2800a801f 0x24fa145c1e50f7d)))) (q (q (q (w 0x7945ae42d983ca 0xbf60f28a4485cf 0x34ea180c1e5191d 0x794133432383ca) (w 0xb2e0f282ca84cf 0x1b9a194c1e51231 0x794182434583ca 0xd3e0f28df0860b)) (q (w 0xd421aac1e50ad9 0x79418a435183ca 0xc660f28318862b 0x97215bc1e5056d) (w 0x794297425d83ca 0xc860f28320871b 0x3221cdc1e5170d 0x7942fe40c983ca))) (q (q (w 0xe860f283a08783 0x15a1e9c1e508e9 0x794095405783ca 0x1860f280608257) (w 0x4420abc1e502ad 0x7940c1411183ca 0x2ce0f280b28307 0x386a057c1e5015d)) (q (w 0x38c66541e585be 0x25c41e78087036a 0x1e1c167872b0e06 0x186c14f8cdf123a) (w 0x358c464801d0532 0x19ec44d83591412 0xbdc10d85ad0822 0x1a1c27482d911f6))))) (q (q (q (q (w 0x118c2ff891b0312 0x7214cc27b048e 0x34c680838901de 0x17fc45983591192) (w 0x7dc2e389e71026 0x32c173821b11f6 0x17442ea85db123a 0x91c23188b30532)) (q (w 0x102c0a240cb84f6 0x2362077c4490286 0x143c3f441438cf6 0xf641eb86128533) (w 0xf641eb80f0853f 0x12540ea8b1281e3 0x15a446e880b127a 0xf5c1ea853d0aba))) (q (q (w 0xb9e1ad83d283ab 0x73a1f5c58511ad 0x17a447285ff03aa 0xd6446083db1546) (w 0x1d2452a81431126 0xf5c2bf88dd127a 0x6341a941cf87aa 0x1c7c11c8b8d0436)) (q (w 0xa1c2fb84310872 0x237c08982d106b6 0x50c44983eb039e 0x5ec094418d91c2) (w 0x1fa4090865082f7 0x235c1eb83d510f2 0x44c4c841cf8b0a 0xd6446081c9039e)))) (q (q (q (w 0x15fc46e81431126 0x23642c3882d031a 0xb8430389c083ab 0x73c0ea80e900f6) (w 0x7240c688d90b0a 0xd644608587105a 0x15fc46e81431126 0x3c42a18aee80f7)) (q (w 0xd2c24388dd1996 0x23941e981110552 0xd5c0f7831b06b6 0x50c44983590baa) (w 0xb9a0c6c07b11b6 0x224c0e7c3570262 0x150c4d741d58286 0x7c402e42e181e2))) (q (q (w 0x75424382e111ba 0x141c03d88db11ca 0x358c106405d831a 0xb6420b831d06ca) (w 0x1740c681431126 0x4c412880c8831b 0x1740c683571552 0xf9202ec1431126)) (q (w 0xf5446e8495004e 0x224c1ac88c107ae 0x1fa402e88e10286 0x7562c1882c831b) (w 0x24f423988dd02ae 0x237c55187850e9a 0xf6c1eb83d50226 0x17447081431126)))))))) (q (q (q (q (q (q (q (w 0x23940d4818c841b 0x224c07988d9041a 0xdca106c07b0286 0x2f4600895b0a7a) (w 0xf5c0c480f70532 0x23640cd88db07b2 0x20b40e4807b01e6 0xd6446088d70b12)) (q (w 0xccc46e81431126 0x1fa205ec05d041a 0x2f447285430b66 0x162446e882d0392) (w 0x236410688d70666 0xd6446083d907ae 0x224c02e807b11b6 0x11fc64140bd8286))) (q (q (w 0xa1c2fb84a3062a 0x8d408982c10482 0x2f42418bfa841b 0x282c135800e8533) (w 0xd6c1ab82990162 0x50c44982350482 0x282c1358d62801f 0x2c60a188930162)) (q (w 0x20b433881c50f8d 0x2fec1d78087015a 0x83400780b10e3e 0x23041ec83d7046a) (w 0x22ac03d88db06b2 0x50c4498039017a 0xa7c2c4882c801f 0x98c2f787850ebe)))) (q (q (q (w 0x2f445583db07ae 0x7ea056c07b11b6 0x10bc38f821b038e 0x20941ad85f7086e) (w 0x2b446f8113050e 0x224c01c800f10f2 0x2a2007c8d70286 0x6a450588e504b6)) (q (w 0x1af40af83591182 0x238449e88dd0ec2 0x1d2c6cb887900ba 0x1ec46d829f0eba) (w 0xf5400780bd1156 0x2a60a1889307ae 0x160c007818d11b1 0x752054c0a9105a))) (q (q (w 0x11cc3a489f7053e 0xf5400780a9010e 0x22ac03d88db07ae 0x141c1d140ad817a) (w 0x3c44728027077a 0x148c29e80ad11ba 0x21c239874913ee 0x174470800f0152)) (q (w 0xf5c1ea807b11b6 0x224c1ac88c107b2 0x19dc46c400f8286 0xe540d2400f801e) (w 0x17639586e5079e 0xcd405b81b3063d 0x93c089821f052e 0x37c11c800903ea))))) (q (q (q (q (w 0x97c188829680f7 0xc1d340a98226 0x974054800d06de 0x93c0898c250b02) (w 0x2a603d80df03ea 0x71c16e80d90331 0x17cc100845b1486 0x1934602843d09ae)) (q (w 0x85c25240ad81e6 0x26ec0cc40b19972 0x2f42ed8354817b 0x2dfc1fe80b101d6) (w 0x17dc1cd806500e2 0x2b40068a47073a 0x160c2c081a90082 0x1ec0fa824f0226))) (q (q (w 0x37c054823506b2 0x7ec0e381fe80cb 0x1ee675821a80e3 0x1aa054c11308b2) (w 0x97c0d48af50222 0x3414b84cf0152 0xfe42078413087a 0x11641d082af0436)) (q (w 0x102035c0650226 0xd642c185010332 0xc4427382370842 0x6ac02b83fd0326) (w 0xe8406681f106a6 0x1ac0fb81fb08b2 0x10bc10d40578226 0xa3c1df406b87f2)))) (q (q (q (w 0x1a0411940a9867e 0xf84058c1130416 0x194089806b128a 0x16044a2406b83fa) (w 0x1ae089806b07ce 0x18e409582bf0c99 0x8cc0038c2f006a 0x16041f1806507fe)) (q (w 0x17cc0d483e7044e 0x366089805700d6 0x3413e40b18162 0x2dc5d4829701e6) (w 0xc0410582490562 0xf845c68413044e 0x17cc0d480650226 0x36402b806b0526))) (q (q (w 0x15c2c080b080af 0x9fc0798b8e80af 0x2bd411d40658506 0x2f42d084f080d7) (w 0xd6407980a90082 0xcd4114858300d6 0x340368063052e 0xa0a031c20b000e)) (q (w 0x102036c0f3046a 0x1a045d440a986aa 0x1b4105827f0426 0x8b418240b180ae) (w 0x97c1bb83710162 0x18c0368297099e 0x31c40c240b180ae 0x2de16e8325035a)))))) (q (q (q (q (q (w 0x2f62d081910af9 0x2f605e81990371 0x366199858301fa 0x36406880fb0179) (w 0x176c2e4841501c2 0x2c841998b1f07c2 0xa041498291149a 0x8b415882b5016e)) (q (w 0x2c400482dd00ca 0x18c2c1801100da 0x82c04180570b02 0x71c1e8821a80c7) (w 0x15fc6568b1e80cb 0x2036c0a30b02 0x2da408540018cf6 0x27dc3d786bb08a6))) (q (q (w 0xab40b386fd0e02 0x172420a820701ca 0x7405f85db0632 0x41ac8235045e) (w 0x1b41aa8a370666 0x31cc1108063021e 0x133c0838009001a 0x160400881f70a7a)) (q (w 0x19842c180830b42 0x62bf80570146 0x1b44e7857100c9 0x240e38c7300d6) (w 0xcd403085a10b02 0x457a80a301a2 0x2c7a032c59d03ee 0x15fc1bf8063171a)))) (q (q (q (w 0x18e03081a70b02 0x2e3463983550f35 0x28c2c08b1e80d7 0x172401a814680db) (w 0x1b465685db069e 0x16042c1857f00d6 0x18c57a80a3066a 0x28c068833504be)) (q (w 0x1940fb800115ea 0xd6467580a8806b 0x160c00080d1006a 0x125409888a28003) (w 0x1f8c2878ac7090e 0xd7c0a68849024a 0x226c402889506ba 0xec33d89cd111e))) (q (q (w 0x15fc2c2858706b2 0x101402d83f6806b 0x16455a80ed0042 0x125404d8b6d04c2) (w 0xa5417f4021801e 0xd6c005405b8046 0x277c0e082248017 0x52439b88510fbe)) (q (w 0xd640b5817102da 0xe0c1d283a90016 0x25340d14063847e 0xae404382c300cb) (w 0xa8c01982770f12 0xd6c628406b846a 0x2a62ee832680db 0x70448485831065))))) (q (q (q (q (w 0x2c646387ef184e 0xd6405bc67b036d 0x6fc41540bd807e 0x1be03787e70f8a) (w 0x39c0178077017d 0x29fc2f1842301ca 0x16ac0d5857106aa 0x160400885831516)) (q (w 0x19c19e823c80ef 0x39c0718045017e 0x167428b824d00fe 0x104037825100ee) (w 0x6d42c180110b02 0xd6c44d4045817a 0x47c01380678cf6 0x11605e8045007e))) (q (q (w 0x332c17280ab0f3d 0x8ac1fa407794fa 0x1dc2c1858100de 0x18ba03fc045017a) (w 0x63c1608b4705c6 0x15c41158a7f01ce 0x1042d5825100de 0x8540da85830022)) (q (w 0x1fc03b8a8b0356 0x122022c0bd008a 0x1041ad80190cf6 0xe8203bc35f0b06) (w 0x47a03fc0770852 0x121c4f4859b1706 0x9ec1458383110a 0x11404f851b09d2)))) (q (q (q (w 0xdf4214850706be 0xe8403b824b06b6 0x2ae03b837d0852 0x18042c48ad5003d) (w 0x228c3f185430786 0x19ec629877b1136 0x28bc2e683ef023e 0x11403689f100fe)) (q (w 0xd7c055801900ee 0x1fe128824b04ae 0x19ec6298d1b1135 0x1fc3b380bd8032) (w 0x11403b80ab0a0e 0x2bd203fc35b00da 0xd6c62940bf8226 0x2fc3bd40d98156))) (q (q (w 0xbd433d88a30c02 0x6454586610a1e 0x2b6a05fc0190c06 0x121c5e883e90bfe) (w 0x19842a180bf110a 0x1fc1ad80191516 0x1b406c80450156 0x1dc1ad801913ce)) (q (w 0x1b60e687a2808b 0x3c04c80930d4d 0x44c0fc876680ff 0x17fc17b867f0b5a) (w 0x9ec12383910a7a 0xe2c4b589370cee 0xe0c28e83c51206 0x24dc0b5801e8127))))))) (q (q (q (q (q (q (w 0x9fc14982470e0e 0xd04079823f0226 0x19dc33d88a305d6 0xe0c28e8903078a) (w 0xa8c04980999176 0x24741e28b1b0df6 0xd5c00540938b1a 0x10ac09182ca8017)) (q (w 0x162415381130006 0x27a2055c587008a 0x2fe00c86050b06 0xbbc1d283a90629) (w 0x32cc2c480ae81b3 0x2684349859707d2 0x2eec39187290f5e 0x1141c5871715d2))) (q (q (w 0x47c01485430a3a 0xfa2014c3590b1a 0x3862c68597015e 0xd6401e80270795) (w 0x38e3b8872b0b1a 0xc5424381311175 0x13f40eb8c95077a 0x22b42138523097e)) (q (w 0x22bc00f8589008a 0xec071838b1172 0xf401385430a3a 0x26b44f8858d06b2) (w 0x259c04c40e38ece 0x358c3038269003a 0x8fc1e782c306c6 0x147407986890706)))) (q (q (q (w 0x1dc439580e30796 0x16341ac803d004e 0x1fb428983de8133 0x38e00788fd0dda) (w 0x1a240718029003d 0x2bc2c484090686 0x121c08886fb0936 0x165c283851d008a)) (q (w 0xf401380990b32 0x9e2a1858d06b2 0x31c41c181490535 0x2b3a014c19b04f2) (w 0x1ce427640998e9e 0x384c5288d8c81c7 0x1afc41540e58116 0x166c3b8872b0f46))) (q (q (w 0x20a43ed84970a1e 0xdac07180e5106a 0x2afc01d85850a3a 0x1f6a071c5870afe) (w 0x39641a8a070af6 0x774073c35913cd 0x61a076c03b083e 0x31c16982d7021a)) (q (w 0x1b5c1c481d117ae 0x3c36d87210dba 0x31c07388c8818f 0x218448b88b3029a) (w 0x3b424b8493091a 0x1b6c3b387210076 0x1fc424b809881cf 0x394372808b01ce))))) (q (q (q (q (w 0x2afc07186db0ece 0x14742c3857f0076 0x31c57b88c28117 0x313c24e84a111ee) (w 0x22b4626841f0aee 0x33043f588ed10aa 0xec2c2808b11d6 0x1d9c2bf8587157e)) (q (w 0x1f62045c0e30db6 0x22c4098cff083e 0x161407186db0ece 0x15fc2c38abf0076) (w 0xe2458382e88117 0x165c5ee8af70f8a 0x1b6c3a287210ece 0x5340908231158e))) (q (q (w 0x1edc3e187bb0f72 0x2afc04587cf0566 0xec2bf85870b0a 0xbe466b83d28117) (w 0x14f404cc1311552 0x72c1e688d4818f 0x27ec5548b730586 0x6ec01e40c7818e)) (q (w 0x15fc06388a306b2 0x1c8424a84870116 0x1b6c3b38c4f0b2e 0x2102063c03b0cf6) (w 0x161c2c28db10e5e 0x22ec04c88be81c7 0x313c29e80e3018e 0x22c36d87670b2e)))) (q (q (q (w 0x7204cc495090e 0xec414865703d6 0xbec5ac882a818f 0x2e242ff81e10586) (w 0x313c1c987690f5e 0x31c11880e30aaa 0x161c2c2809904de 0x1254243808b0076)) (q (w 0x20640c181ca8133 0x14c13189950cee 0xbb4404801d0136 0x48455482c305f6) (w 0x26427688071036 0x121c045803b0a3a 0x1e443fb4053892a 0x307413187fd0a7a))) (q (q (w 0x35b41c4873f172a 0xbe417987e7003a 0x2aa416182fb05da 0x1f643ed87f9029a) (w 0x121c24a80530fca 0x90a029c08b0b0e 0x2b1c1f8803302b6 0x201c40088050242)) (q (w 0xec28e84ed102a 0x1dc436786e50e56 0xf2045c00f0b36 0x273404cc3590f46) (w 0x52c12140c78462 0x223c5638359007a 0x22d4414884b1b1a 0x1cac2bf808b018e)))))) (q (q (q (q (q (w 0x161c01d867b0d9e 0x3c2cd87710dca 0x1f6404c87e28117 0x1cac33d808b0fca) (w 0x15fc029859b0ee2 0x1a466d40538076 0x23441d8861880d3 0xe7c57685508117)) (q (w 0x206c45d883d0292 0x5bc0bb88d102fa 0x247204cc367003a 0xd6406b40c78afe) (w 0x228c04587f881c7 0x524071809913a6 0x20f40be810501fe 0x2e2045c17702de))) (q (q (w 0x7450589c105be 0x34004825b15da 0x17bc29d86908133 0x26457e87870f66) (w 0xe2c2c2835b124a 0x62406e892f126e 0x3e42d681130cc2 0xd640e382d111a2)) (q (w 0x35c0cb88bb0116 0x1e9a04cc19d06ce 0x34408980d70656 0x241b38147032e) (w 0x20f2006c08b001a 0x3600680990b0e 0x234441e81c9018d 0x35c00683590b0e)))) (q (q (q (w 0x22e4d28bba801b 0x4b204cc1571769 0x3c39840b9801e 0x35e007885a818f) (w 0x2e8a071c00f0d4d 0x3c37a40e5801e 0x3b60078dc281cf 0x113a078c00f070d)) (q (w 0x3c04840fb801e 0x3f600782428123 0x123a07fc00f076d 0x3c02f4105801e) (w 0x3e00780ee80bf 0xea031c0630625 0x160c02040ef8f26 0xf61ac803c8083))) (q (q (w 0xfc201bc219006d 0x1cc05541078386 0x12540e789368157 0x3f2085c8f7090e) (w 0x56c39586e50d9e 0x255407ecac70ee2 0x1ff432581210216 0xd8c01d886f1256)) (q (w 0x42e1ac88d50392 0xc0c3b88cfb126d 0x23dc11a80e900ba 0x241c090835911aa) (w 0x24dc09880e880bb 0x740838261090e 0x42c09088bf00ba 0xd6459687fd0c96))))) (q (q (q (q (w 0x161c420890718a6 0x15fc490858511ee 0x158c4f189d680bb 0x42e1ad8870820f) (w 0x4361ac848911a9 0x1a0c13a8c9113a5 0x19407886f8821f 0x1d0c36d8a930232)) (q (w 0x2ab466887210ffa 0x23541a1886f0796 0xa541a3814906b2 0x66c10c83a9053a) (w 0x3c61c1801d06b2 0x3c607883370215 0xe447b81270901 0x741ac88d50202))) (q (q (w 0x8fc0f1838d04b6 0x42e078835706b6 0xe42c080d91ab9 0x22447b87d70b0a) (w 0x8840f680870136 0xe34122810b03a6 0x96c1ab835b10e2 0x66c00e80f1047e)) (q (w 0x2260ce835911aa 0x524556811713a5 0x9a41bd83130706 0x66c1ab835b10e2) (w 0x226044835911aa 0x5d40d78a1903a5 0x286407940f182f2 0x74c094817902ea)))) (q (q (q (w 0xd1a085c0891082 0x4044dc83a902f2 0x66c1ac8133026a 0x4040bd810a8203) (w 0x21041ab835b10e2 0x76c49040898112 0xd6446a87fd0b06 0x226044810d1082)) (q (w 0x182c03c8c370541 0x6e135801b05be 0x22ec41e80511221 0x1cac16d4051926e) (w 0x1f3203ccd230f0e 0x4063f78833022a 0x1e603c801f117d 0x1b6c3e1896f0f75))) (q (q (w 0xf3c5a887210932 0x1e412d82b90586 0xa8c01980510202 0x6d40f480bb02ce) (w 0x176c19983550b56 0x17342e885d50d0a 0x160400885830b5a 0x21c01d81a90afe)) (q (w 0xb41088041005e 0x1e61ac80090056 0x1f40f4840709e1 0xbc03c85ce8177) (w 0x8442bf8057005a 0xae004802b005a 0xb665e8cb30185 0x4046c6878702a5))))))))) (q (q (q (q (q (q (q (q (w 0x144509894b0c02 0xec1ac8a5b02ce 0x13c2028c01d0136 0x2ec03e804700b6) (w 0x2610c800903d2 0x12a462080510059 0xccc004806f14b6 0x6a41a180570552)) (q (w 0x160c4b485810022 0x19dc02283590082 0x320c00e857f0076 0x182004c02b000e) (w 0x8e4004802b86ae 0xec2bf8677008a 0xae1ad802a8013 0x373c33b8057119d))) (q (q (w 0x234436486dd14aa 0x48401581310066 0x20ac46387e702be 0x2446a88a91186) (w 0x15fc0d483590076 0x262c080110b06 0x94031863300dd 0x74c09c804100ae)) (q (w 0x160c0038677003e 0x8e400483630022 0x231c46281a911aa 0xcc15183590afe) (w 0x53c19182a4805b 0x49c032825b0292 0x2c0988903059e 0x239c47c809b06b6)))) (q (q (q (w 0x15fc33b8d57007e 0x242c080110b06 0x25940324047805a 0x2c1c68351052a) (w 0xfc473826d06ae 0xb3416186771aae 0x11c00e80518472 0xb400485810b06)) (q (w 0x20bc65e85ee808f 0x1b6c3da81a10c2a 0x16ac0da83cf0e42 0x52407c832115a6) (w 0xb0c19b8bcb0676 0x442c18031068a 0x4e40cd802d0b02 0x8e40e9811700ae))) (q (q (w 0x96c2bf80f30b5a 0x11c020800900c6 0x7c418403186b2 0x296c03780b51426) (w 0x32c43198aa91882 0x9412d8031003a 0x10402b8063022e 0x11c04481d30272)) (q (w 0x1c1ac8239005a 0x442c1857f0352 0x2600483630b02 0x3a012c66103b1) (w 0xeac533400f802e 0x26143b7869f1382 0xb611a8cc706b2 0x14a40d0844300bd))))) (q (q (q (q (w 0x15140a785970b32 0x268439089ad0db6 0x145407d40318e52 0x33ec2cc86c70a26) (w 0xb3c4a587710f2e 0xcc407c4047892a 0x44c5d4405b8676 0xc34399847280c3)) (q (w 0x1961ac877a80c7 0x6203cc09701c9 0x19dc0c4409786ae 0x2d63f8864b0fda) (w 0x2a2c66b8a9d1ad9 0xb41c086fa8177 0x2a2c58085db015e 0x358c1ab86870ba2))) (q (q (w 0x192c05d8bad0146 0x4ec28380b50fe2 0x1f6c2c483590fce 0x1fb41ac813b0e2e) (w 0x192c05a80bb0a7a 0x180c3f285070fe2 0x78c11f40c38fda 0xd2412c40fb86ae)) (q (w 0x1a7c07d804b146a 0x1fba025c0a3065e 0x2ec5d6804b0186 0x192c05a85071516) (w 0x176c10e40c38fe2 0x1a1c05d80c30203 0x1fc4283864b016a 0x13e027813a816b)))) (q (q (q (w 0x1f6c4c48359003d 0x1fbc3f686030fda 0x29d205dc0b50fe2 0x9c1ba86fb084a) (w 0xd5c3f384f915d2 0x1fbc2a187ed06b2 0x1fac5d680b50fe2 0x2ec05f80bb0b12)) (q (w 0x74c11c87de8187 0x31c40ba81af02f2 0x1141ab819b062a 0x30c45780bb175a) (w 0x2ee05d80bf0fe2 0x4ec05fc3590c05 0x1fc205dc7ed0176 0x1e40d0404f809e))) (q (q (w 0xf2c39086db034a 0xd6c057808b01da 0x14343ee87f309f6 0x16143f587ed0fe2) (w 0x2ec2c3804f0fb6 0x2d41ac87e70716 0x1e63f686030fca 0x5240b98c290e1d)) (q (w 0xd6c0578d6d18e2 0x2d43f887ed09f6 0x161c02787db0b0a 0x2eb40cd83570176) (w 0x14e451a404f80f2 0x13c301407984b2 0x131400c404f8fda 0x3bc2a6408b8076)))))) (q (q (q (q (q (w 0x34f205ac03b0d8a 0xa940a480bb869e 0x25436d80310342 0x259c5098721011e) (w 0x355c47c88fd10b2 0xeac045801d059e 0x1b8c1ac88c50076 0x1cc2c58039012e)) (q (w 0x23c15540318032 0x166424d805f04ca 0x1c8439489531342 0x2164018811d12ce) (w 0x741678d5711fa 0x231401d83ab0116 0x11a402186fb06b2 0x6401c80b517ca))) (q (q (w 0x25c37180730b16 0xc6027850f0a0e 0x2094018853d0ad5 0xe402180b502d2) (w 0x64039858b08d2 0x25c371803b0756 0xc6283804f0a1e 0xec00c80ef0175)) (q (w 0xc6018864a80bf 0x1b6c36b813f0341 0xe641e587210e46 0x31c40a480ef1832) (w 0x162c6ab803900d2 0xd64462803b00e6 0x23e42a186890032 0x1b8c018804f0a1e)))) (q (q (q (w 0xc6027850f012e 0xca2047c38f01e9 0x5a4652409582fe 0x7402385e50c7a) (w 0x231405780510472 0x1614473828506b2 0x267404786fb0b0e 0xeac3578317012a)) (q (w 0xd6c01880970dc6 0x143c00c803b0c96 0x5fc1074047809e 0x2d60348c7102fa) (w 0x1bec4a582c30211 0x6c42cc87110ee2 0x2314028801d015e 0x161c2c288e706b2))) (q (q (w 0xc40238689016a 0x141c04b835b0dc6 0x13c28780190076 0x49c30386fa815f) (w 0xadc12d8271051a 0x14400e80af033e 0x16144738359118a 0x1a2405a85871062)) (q (w 0xd6c3718031008e 0x143c00c803b012e 0xc60528d1f009e 0xd94023c1890095) (w 0xec1ad83570dc6 0x1c8c1e540af8032 0x36460c8399013a 0x231401f858b0072))))) (q (q (q (q (w 0x1b8c638814906b2 0x640cd835b06ae 0x23e4057864b0076 0x3cc078804f0a1e) (w 0xd6c1ab86e318e2 0x143c01d80190336 0x1984625409d809e 0x5cc1298c19033e)) (q (w 0x2bc325809d0a72 0xd6c46286e318e2 0xec1ac83570336 0x13c287803f0032) (w 0x2eec490409d8062 0x2cdc390853d0746 0x25240af84f70db6 0x22cc48485070242))) (q (q (w 0xb4557801c815f 0x13dc08985db19aa 0xc6c1ab809d11f6 0x28c2d6853d0a0e) (w 0xb601883650312 0x162447588b31212 0xd5c43180af106a 0x23ec1ac88c9008a)) (q (w 0x2ee04e804f0062 0x204c510875712c1 0x30e490838b1212 0x10946be813d17c9) (w 0x740ef82d481e3 0x38c03f8745002a 0x121c04380d70222 0x11cc5bc816302c2)))) (q (q (q (w 0x3c4291852b08da 0x2eec39089f1135a 0x218427c84f70186 0x24242858511122e) (w 0x20d42c488eb1166 0x141c1ab8863015e 0x23ec1ac88c9008a 0x2ec490804f0062)) (q (w 0x27447d89e7013a 0x193c34a8246802b 0x6bc11c81d280ff 0x23ec00f80af991a) (w 0x31c41ac83631212 0xd5c431807f1242 0xc402280150336 0x11c1d14015813a))) (q (q (w 0x23ec00a89e6808f 0x40418d4015813a 0x8d4293407f8746 0x21c00e85df0177) (w 0x1b6c0d286570c62 0x1fc02e8bbb0e42 0xd641ab88c910c6 0x161447580310a0e)) (q (w 0x542c388350242 0x27445988fb009e 0x27462a889b06b6 0x5cc3828aac8187) (w 0x66c4648c710292 0x1742c3883506b2 0x484023886313ce 0x23ec0278587106a))))))) (q (q (q (q (q (q (w 0xc40618079013a 0x23ec0338507002a 0x6c2694015813a 0x8d4526815d0bbe) (w 0x3042c483b30026 0xeb414e8a428027 0x24741e48721135a 0x6e00e811309de)) (q (w 0xb3c37d81ef0695 0x7400d8cd501ce 0x2484078838b0026 0x23ec43084f7005a) (w 0x23241a188b3036a 0xee40698ccb00fa 0x141c1ab8909008a 0x29f42c488eb0062))) (q (q (w 0x2dc04e801506b2 0xb604e801511f6 0x34c1dc816b18e1 0xd641ab819b14fa) (w 0xc4022802d016e 0xb600a809d11f6 0xd741af85ed10c5 0xb42c38a7d0102)) (q (w 0x155a00ac09d002a 0x31c3b18bbb00da 0x36d436d84450e42 0xb609082031292) (w 0x1ac36d83c70039 0x26d41e589010e42 0x152c01d81311206 0xd64462880f0732)))) (q (q (q (w 0xc6638814901de 0x241c1ad80690dc6 0x25c47c88e71062 0x160c0d480110076) (w 0x54004857f0b02 0x13e05283850cee 0x19e00480d90081 0x6401d806b86b2)) (q (w 0x36d400f406d8afe 0x15c27c84f7020e 0x1b42c181a902ae 0x14f41ac857f00ee) (w 0x24ba040c015009e 0x1d2c00f84dd00c6 0x1b74370810713ee 0x15c0d284f909ee))) (q (q (w 0x4428381570222 0x1dc03685830352 0x16ac0f483590afe 0x10400885070102) (w 0x18e027801506b2 0x22b446184f70059 0x16042c6806311da 0x1b4090850b0a22)) (q (w 0x54027807706b2 0x55c5bb81a4805b 0x245447488b1118e 0x16040d48359005a) (w 0x15fc03b806d0242 0x40a016c015009e 0x19ec27b877b084e 0x15fc03b806d00ae))))) (q (q (q (q (w 0x484016830b18a2 0x13c2bf807700da 0xfec3dd402d802a 0x1c9c2d58a1d03d2) (w 0x20f46598bbb02ca 0x20bc008811100ae 0xd6441580410b02 0x1dc0d485831082)) (q (w 0x27342c188290afe 0x13c2c18507005a 0x1dc035402d802a 0x1b4c18a406b8afe) (w 0x44402b835d0372 0x314c00f88950092 0x160c0d480110cf6 0x15fc03b806d0b02))) (q (q (w 0x3144040c06b06c6 0x141c016806b0afe 0x1f8a016c04f002a 0x1fb433d84fb00c6) (w 0x160c3ed857f0fde 0x542c0802d0fd6 0x141c01687ef0102 0xb602780150afe)) (q (w 0x13dc02b81570659 0x60405888a90afe 0xfc2c0858306b2 0x440da85ab0a7a) (w 0x542bf81410a0e 0x2dc01681c1009e 0x16ac245802d007e 0x141c008802d036a)))) (q (q (q (w 0x2da031c0150b06 0xfc027806300d6 0x1f92031c015005a 0x1ac02b8157065a) (w 0x19ec27b84fb036e 0x16ac29e803f009e 0x141c008802d036a 0x160c3ed857f0fde)) (q (w 0x542c080630fd6 0x1dc4062801c802b 0x13e07e841e805b 0x1d9c5eb86b50209) (w 0x1b6c16282c90e42 0x48404d8657132a 0xf8c10540638716 0x161c2c481130466))) (q (q (w 0x742d6861e80d7 0x2ab2040ca090b92 0xadc15240978706 0x54074859104e2) (w 0x642c2835b0076 0x26e33b857f11f6 0x17c1878b350781 0x10c2ea83570dc6)) (q (w 0x641ad81a90076 0x27611180188087 0x203c00e85451701 0x10c02f808b1206) (w 0x23e42c584690072 0xd6c10c819d002a 0xeac0d488fb0032 0x8406740438076)))))) (q (q (q (q (q (w 0x336c24a8051003a 0x23c35788e71206 0xeac0218585012a 0x540d4835b11f6) (w 0x216401d8019033a 0x8633b809d0432 0x4400480690061 0x640ce858b11ce)) (q (w 0xc647c89070076 0x3bc02fc591101d 0xe447d806918e2 0xec00c80150b02) (w 0x2344814069920e 0x7404d839702d2 0x15fc05a88fb00a2 0x241c03488e70062))) (q (q (w 0x6401d809d0042 0x67400a86770d1a 0x2f142988a348043 0xe406c880e8063) (w 0x1b447d858b037a 0x67400a88f906b6 0x4da028c03b0032 0x65c35281290016)) (q (w 0x62407b82c70a72 0x2e00c803b0336 0x274638817300bd 0x15fc47d800b0112) (w 0x66c0ce801500a2 0x1a2028c0190076 0x1b40ce858b0086 0x14408b822312b6)))) (q (q (q (w 0x10e00c803b0336 0x2c0b9805f0111 0x256c03688fb0086 0x66c02881170252) (w 0x5400c803b118a 0x562005c021033a 0x21c43482bd0512 0xf3c0d283830586)) (q (w 0x67439586e50796 0x57c04b4043930a 0x242445981130196 0x28c02187710b2e) (w 0x540c483650a7a 0x86c03880de8087 0x2094217843708fa 0x14601c8113027a))) (q (q (w 0x4c449b80ff079d 0x1c84243853f17ae 0x22fc36d8ac70e2e 0x21bc495804d13c6) (w 0x4840ce8015004e 0x243c0078144809b 0x1ebc3668131034a 0x1c940ad84870db6)) (q (w 0x2ab402787210e46 0x22c448a838b1776 0x54026885d1216 0x2482007c0510242) (w 0x3c48488b31662 0x162c1ab83150086 0x2c090819d023e 0x41a007c02106b6))))) (q (q (q (q (w 0x10e0ce854f09fa 0x1360ce8bb5003d 0x1c840268bbb1161 0x13609081a50db6) (w 0xcc4548dcf11a1 0x10c02688c7119e 0x55c0d286dd14aa 0x15c01582a90666)) (q (w 0x8400781a90b02 0x2fda007c00b0242 0xae02380f706da 0x288400f85971211) (w 0x1b6c3b3802b0112 0x36463881491526 0x162c1ab8039062a 0xd6c005819d002a))) (q (q (w 0x84007819b06c6 0x841ad800f00ce 0xe61ab80c8801f 0x3dc1a6809f00fd) (w 0xe41b2852d043a 0x1614074403986b6 0x3441a9807a8087 0x44c09e84310a6e)) (q (w 0x219c4918062808f 0x13609082611176 0x14456884b0121 0x1b943678bbb034a) (w 0x107c56387710e56 0x812002c5910242 0x57429380a1014e 0x125400e800d046a)))) (q (q (q (w 0x362c28577009a 0x39405c80170289 0x3b40ad86db0d9a 0x2b5455687210e4a) (w 0x183c1c58bbb093e 0x23b442a88ad11e6 0x142438131001a 0x4840108015008e)) (q (w 0x1742c2851d0016 0x21c05d801c801b 0x1b6c0d28657002f 0x11c1c583cb0e42) (w 0x8400688eb1166 0x15fc2c2800b0242 0x15fc08f804300ba 0x3600780210072))) (q (q (w 0x814097868109b5 0x14e40bf80d104a6 0x66c0218c7102fa 0x36010800f001a) (w 0x12c007c717111d 0x11444c83790a7a 0x262400f404d81ba 0x1341b04051833a)) (q (w 0x6f4402805118a6 0x19ec44c80151136 0x124020404d808a 0x2214243804e80bf) (w 0x15a41bc8ab11092 0x48400a888f00a6 0x161444a889d108e 0x2ca027c2a70312)))))))) (q (q (q (q (q (w 0x1c3128b3b010a 0x2a040178267043a 0x95412885cd013e 0xc442485dd0496) (w 0x226c4e5819d009e 0x10a415381890b0a 0x17c090804d00fe 0x84005867b001a)) (q (w 0x228a003c00d0316 0x12540f980d51552 0x14b40cc8195090e 0xcdc19c80050a72) (w 0x67400a805300b6 0x225428e889b1396 0x134003805d0b0a 0x2c090867b00be))) (q (q (w 0x13403c800d0042 0x484006867b00be 0x333a002c0210016 0x223c031801d0582) (w 0x19ec44e8847002a 0xfbc02c88a2805f 0x2a41a885cd145e 0x1774017824b04a2)) (q (w 0xd8433d889b002a 0x2254003805d000a 0x272c02f804d0b0a 0x484010867b001a) (w 0x1cc6ab40058016 0x57400e4007800a 0x37bc005cdcf0b5a 0xe2c1e587210f6a)))) (q (q (q (w 0x20c44e6801f06c6 0x20f4420882f1056 0x6a46698c650552 0x33c46ad88330b16) (w 0x360038045000a 0x31c4013802b120d 0x23ec074819b0226 0x6401d88f90106)) (q (w 0x14f46004021808a 0x5402d8cd7097e 0x300425f805a8057 0x109c0158c530a86) (w 0x19ec3bd889b112a 0x84001c003002a 0x1c006858306ae 0x24a015c35718a2))) (q (q (w 0x21a44e0801d12ce 0xf2c1e783830586 0x14f42cb87710e56 0x540c48365130a) (w 0xc61cb8936805f 0xef433080931331 0x300425f84fd01d6 0x109400e80310a86)) (q (w 0x4f4079815d09de 0xee00380150226 0x1d9c1f787b50101 0x4c4243841f158a) (w 0x27ca026c0150baa 0x13449b8031002e 0x2244998563117e 0x54017803b004e))))) (q (q (w 0x11401582cb0042 0x342c1811f000e 0x5544e0801c802f 0x22cc06583bb052a) (w 0x261429e804b0226 0x1140c483650236 0x148c01286908063 0x17446a68944804b)) (w 0x44c105806b07ce 0x77 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1135031366012608626),(1,554659403994990573598406271008),(2,105555264004121),(3,105560834048025),(4,15100993671),(5,4036715304512648653233657822777606235319033915),(6,8043708263224322555929),(7,3772978825773356313713970535202847),(8,1843409),(9,41875225587545077398193354635815821408),(10,89),(11,4422075382927441015826134237184025),(12,1491030),(13,11802324532696068261927671787588007445816923296779743963652156),(14,1425454),(15,58034269075629479643529248),(16,1008926177123778646),(17,62871522110316105037914252),(18,7708172372203741251956102604079164),(19,8633900453955006898267),(20,8458346693065245050021560651055195),(21,8043708263225866059801),(22,106694123439785276030050329),(23,5131902768068499059319982174773280),(24,42041379166253306347267797728103383136),(25,12281446446),(26,986394433749745696),(27,8117522252871595458717),(28,139102919254130),(29,7464530919915421592191282688434224),(30,15033884736),(31,704545),(32,123707944304754),(33,14698340524),(34,14631116914),(35,1058466321237647474),(36,123707273224246),(37,9335151501114697121906),(40,58033051464419825246535711),(41,66195551515311241358336032),(42,2312459641489936854962546992660494),(43,129207717544050),(46,16913227900),(48,8671014649824275660914),(50,15705055338),(55,105563720646689),(57,1302643),(58,16980123835),(59,15100878962),(63,139102919524466),(64,896338713445887838269869776955),(76,453123836667975379298577285151),(82,942113),(85,129204831510687),(86,39050656740556452604493141366824550514),(87,554653661634141835606975316026),(88,119859653066785),(91,12214525985),(94,106394770294006895184904224),(95,12952723480),(101,626468390303973108012899254368),(102,129758144053362),(103,279805884528870633537433624608),(104,124258908258418),(105,123158188490785),(108,65893357075531958716514418),(109,1581171),(112,58491143521560542189115287665757577248),(115,2312459633631955943477452344778786),(116,13825925292),(121,1017933375104016498),(124,134154512908402),(125,8744603470484892614770),(135,8375664083211715469471),(137,15772442738),(143,15033958464),(146,12215107607),(152,16174940333),(157,123158187483160),(158,129206173671538),(168,106115422871725),(171,100610615795727),(174,8338856165106819391661),(178,8855450586803382140958),(192,927847086958428193),(196,16980549746),(205,102816619585650),(212,2072801),(213,16443416690),(222,3579078226246335963158),(242,8707705472140105195665),(243,106114483200145),(247,132505648406642),(260,29319845682389374684241934),(324,1441247545854009376),(339,139103992987762),(340,132506252058738),(347,8080516178031825715357),(349,66498926925102680015872140),(357,810742502202269810),(376,111225787599529899735916561),(382,132505379938511),(388,124257096319111),(394,981883686357368946),(416,846779546565034098),(421,132505379643537),(423,842272097640358027),(426,123709890822301),(434,139102986281074),(459,34155733468823776118824992),(478,34155733468823776722993184),(481,6774919089568276229852973167591478),(484,1441214007528095791),(488,972888033317011624),(494,10588867995307262345241),(527,12986944724889504055321),(532,15034163405),(608,12802450262551355957273),(630,85767947010076),(631,132506319437997),(676,16174784685),(691,1139543208487010334),(712,563003285641371677),(752,16174653521),(769,12214525976),(771,1135039612953428139),(787,9298140911124588765262),(818,95665095450673),(830,111225787599529898595065903),(882,3547423),(905,3383611),(907,29319845736439718850330655),(917,3547457),(957,15704965226),(979,8633918497494601515146),(983,3416445),(986,3383659),(1060,819754099772031030),(1076,1139544862318100653),(1091,9335151511563211866289),(1194,12986944725439260139551),(1218,139104596893867),(1220,37782510941182860168790047),(1238,3383643),(1248,100617126535338),(1251,1414228693312036890),(1254,12215107614),(1256,13892272158),(1267,123157516910679),(1272,3383631),(1283,6040436766),(1294,3481969),(1296,1135030266030686301),(1328,13577366650333239574576),(1342,123158188507169),(1350,6715398548333900587023),(1368,9335151511563212128460),(1371,846779546229530781),(1403,16980517057),(1428,104576695564619044209549341),(1460,14020088509751939129436),(1470,1139516820207952017),(1494,942104),(1501,1441220604597854240),(1536,29319845736440270149992480),(1575,12987070831177165439005),(1576,14631223386),(1577,16912924796),(1584,846779546095444141),(1592,102816283992218),(1610,12322906976431257542726),(1637,123158188392481),(1640,16175169712),(1641,12147998750),(1651,1008911882129981473),(1656,129203220398110),(1661,12987016787981637378080),(1709,86869069873182),(1718,98967590600728),(1751,130304410247341),(1752,8855364983771751915550),(1755,105563720744993),(1768,109412398870107956041179215),(1795,792726998207307791),(1801,10551893412126692392977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2049251 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xda405683070611 0x17fc066825b04e6 0x288401d86610d1e 0x26b43d78a1d004a) (w 0x1c8439187270e26 0x24741c582cf0796 0x13bc21288b3003a 0x44c09e80f302ba)) (q (w 0x20201dc5831242 0x27c43da846d07de 0x1362138bbb0e42 0x3ec1bd828d19a1) (w 0x121c02688b30336 0x1362ea81310a92 0x1c843da800b1ba1 0x2e459838b0796))) (q (q (w 0xd8c0cd80af18e1 0x246c026891d0016 0x5c01889210076 0x1c022802b0596) (w 0x2e0068583023e 0x21a44e0828911e5 0xf2c1e783830586 0x14f42cb87710e56)) (q (w 0x540c48365130a 0xe2c012401791d6 0x26b43d78425115a 0x1da4089813d0052) (w 0x23dc07080270ece 0x2c47580170c4e 0x11401582cb0042 0x342c1811f000e)))) (q (q (q (w 0x1842e880ce8017 0xa600a80ab003a 0xd8201dc4fd1801 0x1c022802b0016) (w 0x24441cb801c8017 0xe0c16188691382 0x1dc439583cb079e 0xd944c2853d0b2e)) (q (w 0x13648480150312 0xb0c45880fb19a1 0x1dc439583cf1776 0x4c42a48487083e) (w 0x864848021008a 0x13b4458819b156d 0xf2c1c183990716 0x244467d87710e56))) (q (q (w 0x5402689150042 0x31442c18909140e 0xac165800b118e 0x1c0028045001a) (w 0x20a430382b68017 0x1cac1e78bbb0586 0x107c2c8877109da 0x147400a8131090e)) (q (w 0xd6c418857f106a 0x792006c5871082 0x7427688291b5e 0x19f41cc838b0f76) (w 0x1cac50e83cb05e2 0x20f420f87710ed6 0xe4420800d1b62 0x15fc41a851d0086))))) (q (q (q (q (w 0x161c67888311ab6 0x2c2c3882b139a 0x5a005c007000a 0x92006c03d005e) (w 0x20f200bc9ad0f5e 0xb0c2b389c10cca 0x165c3b8872b079e 0x6241b289850a7a)) (q (w 0x20d400a80271082 0x334c18a89cd19e2 0x16144e88581008a 0x2c2c4882b000e) (w 0x1e0528005800a 0x160401f80e9016d 0x154454400b94fa 0x4840ab8033119e))) (q (q (w 0x861a1803f0382 0x146428b80370045 0x592011c07d0b56 0x11400480d90042) (w 0x16741aa83d100ae 0x60400581310046 0x36dc03780110b02 0x1405881b514fa)) (q (w 0xaea004c007008a 0xd2c2a481ef09d2 0x5c391402180fa 0x271c06840178e42) (w 0x5c25f87130a3e 0xe2c1e4801b0e42 0x5742128ce7003a 0xf4089813d01e6)))) (q (q (q (w 0xd5c018892100fa 0x3a4010891d0162 0x6d466580d30b12 0xd3c3d340178b06) (w 0x66c079810f02d6 0x7416780e68037 0x6c67380130716 0x8448e80171236)) (q (w 0x76c43080311242 0xd0c01e835701d2 0x332c2c48045036a 0x2dc002858301a6) (w 0x1401f80070012 0x15fc2c38a7c800f 0x3a002c005000e 0x32c4e68c510cf6))) (q (q (w 0xa9c1b283b50a7a 0x1e1ac801900ea 0x273433d81bd1009 0x2a340d240098032) (w 0x1dc444781510dca 0x19ec62980bd1312 0x3e1ac8019139a 0xd6400781e70011)) (q (w 0xd7418a800718a2 0x640928677008a 0x279c00a800506b2 0x1e00283590032) (w 0xd2004c0db0009 0x1fc2148ab10ad2 0x2bdc0c48075054e 0x313a007c00506b2)))))) (q (q (q (q (q (w 0x14c4028151005a 0xd6444a8019002a 0x384a009c585000a 0x4a00bc49707ba) (w 0x1f041af884903ce 0x19ec44a835d002e 0xd640928019139a 0x3c02e8585000a)) (q (w 0x644f380070012 0x822003c00506b2 0x14f444384271c0e 0x26141da80650f82) (w 0x6241538b7d06ca 0xd6444a807315ee 0xec1de400f8b12 0x4f427784251146))) (q (q (w 0x19ec44a80150226 0x178464a40138032 0x109c60084fd0786 0x1d9c4f8801300ca) (w 0x3c62980bd0a86 0xc44d88951092 0x6400a8c510cf6 0x1cc022858906b2)) (q (w 0x1e00380050b0e 0x225440284c11651 0x19ec629877b0092 0x15c00c89cd18a2) (w 0xd642c185810352 0x1c2bf8009000a 0x141ac8019016e 0x3e2003cbad000b)))) (q (q (q (w 0x6ac0f784e1069a 0xd8423c82fd0b9a 0x17540028d6d0262 0x3e1ab86028013) (w 0x143f6858b0012 0xa004c007008a 0x1fbc09d87ed06ae 0x1ff2001c005000e)) (q (w 0xd840138013801a 0xc16584ef0226 0x4ec3f880090b12 0x1c02280050fde) (w 0x1400787ec8013 0x12c38b87e4801f 0x1fb40c483650a7a 0x143f7813b0fe2))) (q (q (w 0x1ff200bc007008a 0x1fc43f6801700a2 0x35b400287ef0276 0x1c02287db001e) (w 0xe2c3f2400f800a 0x341e580f30ffa 0x1fbc3f380290226 0x11400182cb092a)) (q (w 0x33ec3b8872b000e 0x4ec00785890fd6 0x143f880090ff2 0x150c009400d802a) (w 0x13f433d8c010fc6 0x343fb8427192a 0x33ec165876713e2 0x16243f58003092a))))) (q (q (q (q (w 0x5400487f9001e 0x1fbc09d87f10fda 0xe0038045000a 0x2eec3f281730681) (w 0x16443b887d90e56 0x4c42a4848712aa 0x4ec3f387f1002a 0x3a400285870fb6)) (q (w 0x2600380030b0a 0xb0c00e8c610fc9 0x298433e83830716 0x1dac3958a1d0796) (w 0x1fe424a8cfb0ee2 0x1fdc01c87fd0012 0x1fc400a80e9008e 0x1fac003813b0fce))) (q (q (w 0x180c00280030b0a 0x1fb405f80050fda 0x2643f14003800a 0x1fbc3f6867b003e) (w 0x160c3ed81a90ffa 0xc2bf85810fd6 0x2da2004c0050fce 0x1a1c3da86610f5a)) (q (w 0x1fe42d685db1ba2 0x14f42ce800106aa 0x1bc00580230552 0x15c3fb8009036a) (w 0x1ff43f785830022 0x1042c087eb0352 0x15fc002800700ee 0x143f680bf0006)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2049251 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z862 65) 82),Z1799,Z2755⟩,⟨⟨Z293,Z4025,Z293,Z293⟩,Z1074,(R u111 Z1999 111),(R u124 (R u92 Z3112 92) 124)⟩,⟨⟨(R u65 Z446 65),(R Z4119 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1232,(R u59 Z2186 59),Z3542⟩,⟨Z666,(R (R Z1499 u95 95) u125 125),(R u127 (R u111 Z2416 111) 127),Z3803⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R u98 Z1841 98),Z2800⟩,⟨⟨Z329,Z4045,Z329,Z329⟩,Z1126,Z2029,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,Z1285,Z2294,Z3614⟩,⟨(R (R Z747 u31 31) u47 47),Z1529,(R u111 Z2465 111),Z3855⟩⟩,⟨⟨⟨Z161,Z3980,Z161,Z161⟩,(R u18 Z974 18),(R Z1904 u97 97),(R Z2908 u119 119)⟩,⟨⟨Z353,Z4065,Z353,Z353⟩,(R (R Z1181 u95 95) u119 119),Z2065,Z3351⟩,⟨Z572,(R u82 Z1334 82),Z2331,Z3665⟩,⟨Z783,Z1551,(R u98 (R u82 Z2586 82) 98),Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3999,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1037,(R u98 Z1944 98),Z2965⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,Z1212,(R u98 Z2145 98),Z3464⟩,⟨Z637,(R u92 (R Z1441 u76 76) 92),Z2361,Z3741⟩,⟨Z806,(R u98 Z1735 98),(R u124 Z2691 124),(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z891 18),(R u34 Z1810 34),Z2776⟩,⟨⟨Z308,Z4030,Z308,Z308⟩,(R u18 Z1095 18),Z2013,Z3177⟩,⟨⟨(R u65 Z452 65),Z4124,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1236,Z2224,Z3561⟩,⟨Z694,Z1503,(R u127 (R u111 Z2428 111) 127),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3965,(R u65 Z118 65),(R u65 Z118 65)⟩,Z948,Z1868,Z2805⟩,⟨⟨Z333,Z4050,Z333,Z333⟩,(R (R Z1151 u31 31) u55 55),Z2047,Z3318⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z752,Z1534,Z2474,Z3866⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,(R u82 Z997 82),(R u34 Z1916 34),Z2912⟩,⟨⟨Z375,Z4070,Z375,Z375⟩,Z1187,Z2096,Z3427⟩,⟨Z618,(R u59 Z1361 59),Z2337,Z3682⟩,⟨Z787,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1051,Z1958,(R u124 Z2994 124)⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u98 Z2154 98),Z3489⟩,⟨Z646,(R (R Z1469 u31 31) u61 61),Z2365,Z3759⟩,⟨Z818,(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z903 82),(R u98 Z1827 98),Z2783⟩,⟨⟨Z315,Z4035,Z315,Z315⟩,(R u82 Z1108 82),Z2017,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z504,Z4129,Z504,Z504⟩,Z1262,Z2232,Z3579⟩,⟨Z718,Z1509,Z2450,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3970 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z953 115),Z1886,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z342,Z4055,Z342,Z342⟩,Z1156,Z2054,Z3325⟩,⟨⟨Z536,Z4159,Z536,Z536⟩,(R u92 (R u82 Z1316 82) 92),(R u111 Z2306 111),Z3633⟩,⟨(R u111 Z765 111),Z1539,(R u115 Z2525 115),Z3875⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3988,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u92 (R u82 Z1007 82) 92),(R u34 Z1923 34),(R u59 Z2928 59)⟩,⟨⟨Z391,Z4075,Z391,Z391⟩,Z1192,(R (R Z2116 u97 97) u107 107),Z3445⟩,⟨Z624,(R u92 Z1375 92),Z2343,Z3697⟩,⟨Z791,(R u92 Z1649 92),Z2647,Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4016,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1058,(R (R Z1983 u47 47) u55 55),(R u124 Z3003 124)⟩,⟨⟨(R u1 Z423 1),Z4109,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1223,(R u98 Z2161 98),Z3498⟩,⟨Z652,Z1478,Z2370,Z3764⟩,⟨(R Z826 u76 76),Z1751,Z2733,(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z910 82),(R u98 Z1837 98),Z2793⟩,⟨⟨Z319,Z4040,Z319,Z319⟩,(R u82 Z1115 82),Z2021,Z3222⟩,⟨⟨Z513,Z4134,Z513,Z513⟩,Z1274,(R u124 Z2266 124),Z3595⟩,⟨Z722,Z1516,(R (R Z2459 u47 47) u64 64),Z3847⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,(R u115 Z963 115),Z1898,Z2898⟩,⟨⟨Z348,Z4060,Z348,Z348⟩,(R (R Z1177 u95 95) u119 119),Z2058,Z3335⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4166,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,(R u92 (R u82 Z1328 82) 92),(R u111 Z2315 111),Z3641⟩,⟨Z779,Z1545,(R u34 (R u18 Z2560 18) 34),Z3896⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3995 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z398,(R Z4081 u107 107),Z398,Z398⟩,Z1200,(R u34 Z2125 34),Z3456⟩,⟨Z631,(R u124 (R u92 Z1427 92) 124),Z2356,Z3735⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),(R u115 Z2680 115),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z276,Z4020,Z276,Z276⟩,Z1065,(R u111 Z1989 111),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u65 Z437 65),(R Z4114 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,(R u59 Z2178 59),Z3527⟩,⟨Z658,(R Z1494 u95 95),Z2376,Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),(R u115 Z1778 115),(R (R Z2748 u119 119) u125 125),(R Z3936 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3943,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2756⟩,⟨⟨(R Z296 u66 66),Z4026,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1075,(R u111 Z2002 111),(R u124 (R u92 Z3113 92) 124)⟩,⟨⟨(R u65 Z447 65),(R Z4120 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1233,(R u59 Z2190 59),Z3543⟩,⟨Z670,Z1500,(R u127 (R u111 Z2418 111) 127),Z3806⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3962,(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,Z1850,Z2801⟩,⟨⟨Z330,Z4046,Z330,Z330⟩,Z1129,Z2031,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z521,Z4145,Z521,Z521⟩,Z1286,(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨(R (R Z748 u31 31) u47 47),Z1530,(R u111 Z2466 111),Z3856⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3981,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z982 18),(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z361,Z4067,Z361,Z361⟩,Z1182,Z2076,Z3380⟩,⟨(R Z588 u28 28),Z1341,Z2332,Z3668⟩,⟨Z784,Z1552,(R u98 (R u82 Z2587 82) 98),Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4000,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1038,(R u98 Z1948 98),Z2972⟩,⟨⟨Z403,Z4097,Z403,Z403⟩,Z1213,(R u98 Z2148 98),Z3465⟩,⟨Z638,Z1447,Z2362,Z3745⟩,⟨Z811,(R u98 Z1736 98),(R u124 Z2693 124),(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),Z2778⟩,⟨⟨Z309,Z4031,Z309,Z309⟩,Z1100,Z2014,Z3197⟩,⟨⟨Z471,Z4125,Z471,Z471⟩,Z1247,Z2227,Z3572⟩,⟨Z695,Z1504,(R u111 (R Z2430 u107 107) 111),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3966,(R u65 Z125 65),(R u65 Z125 65)⟩,Z949,Z1874,Z2859⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,(R (R Z1153 u31 31) u55 55),Z2051,Z3319⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,(R u18 Z1305 18),(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨(R u111 Z754 111),Z1535,(R Z2487 u128 128),Z3868⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3985,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u92 (R u82 Z998 82) 92),(R u34 Z1917 34),(R u59 Z2914 59)⟩,⟨⟨Z378,Z4071,Z378,Z378⟩,Z1189,Z2100,Z3432⟩,⟨Z620,(R (R Z1362 u28 28) u31 31),Z2339,Z3684⟩,⟨Z788,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4011,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1052,Z1962,(R u124 Z2995 124)⟩,⟨⟨(R u1 Z411 1),Z4105,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1217,(R u98 Z2157 98),Z3493⟩,⟨Z647,(R (R Z1470 u31 31) u61 61),Z2367,Z3761⟩,⟨Z819,(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),(R Z3928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3952,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z906 82),(R u98 Z1828 98),Z2787⟩,⟨⟨Z316,Z4036,Z316,Z316⟩,(R u82 Z1109 82),Z2018,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4130,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,Z1265,Z2236,Z3589⟩,⟨Z719,Z1510,Z2453,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,Z960,Z1888,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z343,Z4056,Z343,Z343⟩,Z1161,Z2055,Z3327⟩,⟨⟨Z550,Z4161,Z550,Z550⟩,(R u82 Z1319 82),Z2307,Z3635⟩,⟨(R Z771 u95 95),Z1540,(R Z2539 u97 97),Z3879⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3991,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1009 82),(R u34 Z1924 34),Z2947⟩,⟨⟨Z392,Z4076,Z392,Z392⟩,Z1196,Z2117,Z3446⟩,⟨Z626,Z1381,Z2344,Z3719⟩,⟨Z792,(R (R Z1656 u95 95) u128 128),(R (R Z2671 u51 51) u60 60),Z3914⟩⟩,⟨⟨⟨Z244,Z4017,Z244,Z244⟩,Z1059,(R (R Z1984 u47 47) u55 55),(R u124 Z3004 124)⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,(R u98 Z2163 98),Z3500⟩,⟨Z654,Z1479,Z2371,Z3765⟩,⟨(R Z828 u76 76),Z1764,Z2736,(R Z3932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3957,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z912 82),(R u98 Z1838 98),Z2794⟩,⟨⟨Z320,Z4041,Z320,Z320⟩,(R u82 Z1119 82),Z2025,Z3223⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,Z1277,(R (R Z2271 u76 76) u107 107),Z3596⟩,⟨Z723,Z1526,(R (R Z2460 u47 47) u64 64),Z3848⟩⟩,⟨⟨⟨Z146,Z3976,Z146,Z146⟩,Z964,(R Z1899 u97 97),Z2904⟩,⟨⟨Z350,Z4061,Z350,Z350⟩,(R Z1178 u119 119),Z2059,Z3337⟩,⟨(R (R Z562 u76 76) u107 107),(R u92 (R u82 Z1329 82) 92),(R Z2327 u125 125),Z3644⟩,⟨Z780,Z1546,(R u34 (R u18 Z2561 18) 34),Z3897⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3996 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1023,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z399,Z4083,Z399,Z399⟩,Z1202,(R u34 Z2131 34),Z3460⟩,⟨Z632,(R u124 (R u92 Z1429 92) 124),Z2357,Z3737⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),(R u124 (R u115 Z2681 115) 124),(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z283,Z4022,Z283,Z283⟩,Z1069,Z1991,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u65 Z440 65),(R Z4115 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1228,(R u59 Z2180 59),Z3536⟩,⟨Z660,(R (R Z1495 u95 95) u125 125),Z2377,Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),(R u115 Z1782 115),(R (R Z2750 u119 119) u125 125),(R Z3937 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3944,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2762⟩,⟨⟨(R Z298 u66 66),Z4027,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1076,(R Z2007 u119 119),(R u124 (R u92 Z3117 92) 124)⟩,⟨⟨(R u65 Z449 65),(R Z4121 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1234,(R Z2192 u47 47),Z3553⟩,⟨Z671,Z1501,(R u127 (R u111 Z2422 111) 127),Z3808⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3963,(R u65 Z116 65),(R u65 Z116 65)⟩,Z934,Z1852,Z2802⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,Z1132,Z2040,(R Z3229 u128 128)⟩,⟨⟨Z522,Z4146,Z522,Z522⟩,Z1288,(R Z2298 u47 47),Z3616⟩,⟨(R (R Z749 u31 31) u47 47),Z1532,(R u111 Z2468 111),Z3857⟩⟩,⟨⟨⟨Z173,Z3982,Z173,Z173⟩,(R u18 Z983 18),(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z362,(R Z4068 u107 107),Z362,Z362⟩,Z1184,Z2077,Z3385⟩,⟨(R Z590 u28 28),(R u59 Z1356 59),Z2333,Z3670⟩,⟨Z785,Z1606,(R u115 Z2623 115),Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4004,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1039,(R u98 Z1950 98),(R Z2989 u60 60)⟩,⟨⟨Z404,Z4101,Z404,Z404⟩,Z1214,(R u98 Z2151 98),Z3467⟩,⟨Z643,Z1453,Z2363,Z3756⟩,⟨Z813,(R u98 Z1737 98),Z2700,(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3949,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z901 82),(R u34 Z1813 34),Z2781⟩,⟨⟨Z310,Z4033,Z310,Z310⟩,(R u82 Z1103 82),Z2015,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z472,Z4126,Z472,Z472⟩,Z1248,Z2228,Z3574⟩,⟨Z701,Z1506,Z2435,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3967,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u115 Z950 115),Z1875,Z2875⟩,⟨⟨Z336,Z4053,Z336,Z336⟩,(R (R Z1154 u31 31) u55 55),Z2052,Z3321⟩,⟨⟨Z530,Z4152,Z530,Z530⟩,(R u18 Z1306 18),(R u111 Z2303 111),Z3620⟩,⟨(R u111 Z759 111),Z1536,Z2488,Z3873⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3986,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u82 Z999 82),(R u34 Z1918 34),Z2922⟩,⟨⟨Z383,Z4072,Z383,Z383⟩,Z1190,Z2109,Z3434⟩,⟨Z621,(R u92 Z1369 92),Z2341,Z3686⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1053,(R (R Z1979 u47 47) u55 55),Z2997⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,(R u98 Z2158 98),Z3495⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),Z2368,Z3762⟩,⟨Z823,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),(R (R Z3929 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3953,Z88,Z88⟩,(R u82 Z907 82),(R u98 Z1829 98),Z2788⟩,⟨⟨Z317,Z4038,Z317,Z317⟩,(R u82 Z1113 82),Z2019,Z3220⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4132,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1268,Z2241,Z3591⟩,⟨Z720,Z1513,(R (R Z2456 u47 47) u64 64),Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u115 Z961 115),Z1892,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z345,Z4057,Z345,Z345⟩,Z1167,Z2056,Z3328⟩,⟨⟨Z555,Z4162,Z555,Z555⟩,(R u82 Z1323 82),Z2309,Z3637⟩,⟨Z777,Z1541,(R u34 (R u18 Z2551 18) 34),Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3993,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u92 (R u82 Z1010 82) 92),(R u98 Z1932 98),Z2948⟩,⟨⟨Z393,Z4078,Z393,Z393⟩,Z1197,(R u34 Z2119 34),Z3451⟩,⟨Z628,(R (R Z1393 u95 95) u123 123),Z2345,Z3724⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),(R u124 (R u115 Z2678 115) 124),Z3915⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4018,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1063,(R u111 Z1986 111),Z3016⟩,⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1225,Z2166,Z3505⟩,⟨Z656,Z1481,Z2374,Z3773⟩,⟨(R Z829 u76 76),(R Z1769 u51 51),Z2745,(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z914 82),(R u98 Z1839 98),Z2795⟩,⟨⟨Z322,Z4042,Z322,Z322⟩,(R u82 Z1120 82),Z2026,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z517,Z4137,Z517,Z517⟩,Z1280,Z2276,Z3602⟩,⟨Z724,Z1527,(R u111 Z2462 111),Z3849⟩⟩,⟨⟨⟨Z158,Z3977,Z158,Z158⟩,Z970,(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z351,Z4062,Z351,Z351⟩,(R (R Z1179 u95 95) u119 119),Z2060,Z3339⟩,⟨(R (R Z563 u76 76) u107 107),(R u82 Z1331 82),Z2329,Z3651⟩,⟨Z781,Z1547,(R u98 (R u82 Z2577 82) 98),Z3899⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3997,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1025,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,Z1210,(R u34 Z2135 34),Z3462⟩,⟨Z633,(R u124 (R u92 Z1433 92) 124),Z2358,Z3738⟩,⟨Z797,(R u34 Z1720 34),(R u124 (R u115 Z2682 115) 124),(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4023 u107 107),Z287,Z287⟩,Z1070,(R u111 Z1995 111),(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨⟨(R u65 Z441 65),(R Z4116 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1229,(R u59 Z2184 59),Z3538⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),Z2380,Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),(R u115 Z1791 115),(R (R Z2752 u119 119) u125 125),(R Z3939 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z890 18),(R u34 Z1803 34),Z2767⟩,⟨⟨Z300,Z4029,Z300,Z300⟩,(R u18 Z1087 18),Z2011,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4123 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,Z2223,Z3560⟩,⟨Z692,Z1502,(R u127 (R u111 Z2424 111) 127),Z3809⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3964,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z941 u51 51),Z1866,Z2804⟩,⟨⟨Z332,Z4049,Z332,Z332⟩,Z1135,Z2043,Z3317⟩,⟨⟨Z524,Z4147,Z524,Z524⟩,(R u18 Z1293 18),(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨(R (R Z750 u31 31) u47 47),Z1533,(R u111 Z2470 111),Z3861⟩⟩,⟨⟨⟨Z174,Z3983,Z174,Z174⟩,(R u18 Z986 18),(R u34 Z1911 34),(R Z2911 u128 128)⟩,⟨⟨Z369,Z4069,Z369,Z369⟩,Z1186,Z2088,Z3395⟩,⟨(R Z591 u28 28),(R u59 Z1357 59),Z2335,Z3680⟩,⟨Z786,(R (R Z1627 u28 28) u31 31),(R u115 Z2624 115),Z3904⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4009,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1044,Z1955,(R u124 Z2992 124)⟩,⟨⟨Z405,(R Z4103 u107 107),Z405,Z405⟩,Z1215,(R u98 Z2152 98),Z3488⟩,⟨Z645,Z1455,Z2364,Z3758⟩,⟨Z817,(R u98 Z1739 98),Z2710,(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3950 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z902 82),(R u98 Z1826 98),Z2782⟩,⟨⟨Z314,Z4034,Z314,Z314⟩,(R u82 Z1107 82),Z2016,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,Z1259,Z2230,Z3575⟩,⟨Z717,Z1507,Z2448,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u115 Z952 115),Z1881,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z340,(R Z4054 u107 107),Z340,Z340⟩,(R (R Z1155 u31 31) u55 55),Z2053,Z3323⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,(R u18 Z1308 18),(R u111 Z2304 111),Z3632⟩,⟨(R u111 Z763 111),Z1538,(R Z2512 u51 51),Z3874⟩⟩,⟨⟨⟨Z194,Z3987,Z194,Z194⟩,(R u82 Z1000 82),(R u34 Z1922 34),(R u59 Z2927 59)⟩,⟨⟨Z389,Z4074,Z389,Z389⟩,Z1191,(R (R Z2112 u97 97) u107 107),Z3439⟩,⟨Z622,(R u92 Z1370 92),Z2342,Z3688⟩,⟨Z790,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4015,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,(R (R Z1982 u47 47) u55 55),Z2998⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1222,(R u98 Z2160 98),Z3496⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),Z2369,Z3763⟩,⟨(R Z825 u76 76),Z1746,(R (R Z2726 u55 55) u61 61),(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3954,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z909 82),(R u98 Z1836 98),Z2789⟩,⟨⟨Z318,(R Z4039 u107 107),Z318,Z318⟩,(R u82 Z1114 82),Z2020,Z3221⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,Z1273,(R u124 Z2261 124),Z3594⟩,⟨Z721,Z1515,(R (R Z2458 u47 47) u64 64),Z3832⟩⟩,⟨⟨⟨Z139,Z3973,Z139,Z139⟩,(R u115 Z962 115),Z1894,Z2897⟩,⟨⟨Z346,Z4058,Z346,Z346⟩,(R Z1176 u95 95),Z2057,Z3333⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4164,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,(R u92 (R u82 Z1325 82) 92),(R u111 Z2313 111),Z3639⟩,⟨Z778,Z1542,(R u34 (R u18 Z2557 18) 34),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3994,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u92 (R u82 Z1011 82) 92),(R u98 Z1936 98),Z2958⟩,⟨⟨Z395,Z4079,Z395,Z395⟩,Z1199,(R u34 Z2122 34),Z3452⟩,⟨Z630,(R u124 (R u92 Z1424 92) 124),Z2355,Z3733⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),(R u115 Z2679 115),Z3917⟩⟩,⟨⟨⟨Z275,Z4019,Z275,Z275⟩,Z1064,Z1988,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u65 Z434 65),Z4113,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,(R u59 Z2173 59),Z3525⟩,⟨Z657,Z1490,Z2375,Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1770 u51 51),(R (R Z2747 u119 119) u125 125),(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2799⟩,⟨⟨Z328,Z4043,Z328,Z328⟩,(R u82 Z1121 82),Z2028,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z518,Z4138,Z518,Z518⟩,Z1282,Z2283,Z3613⟩,⟨Z735,Z1528,(R u111 Z2463 111),Z3854⟩⟩,⟨⟨⟨Z159,Z3978,Z159,Z159⟩,(R u18 Z971 18),(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z352,Z4064,Z352,Z352⟩,(R (R Z1180 u95 95) u119 119),Z2064,Z3341⟩,⟨Z569,(R u82 Z1332 82),Z2330,Z3661⟩,⟨Z782,Z1548,(R u98 (R u82 Z2583 82) 98),Z3900⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1027,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,Z1211,(R u34 Z2137 34),Z3463⟩,⟨Z634,(R u124 (R u92 Z1438 92) 124),Z2359,Z3739⟩,⟨Z805,(R u34 (R Z1729 u2 2) 34),(R u124 Z2690 124),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z288,Z4024,Z288,Z288⟩,Z1072,Z1997,(R u124 Z3111 124)⟩,⟨⟨(R u65 Z443 65),(R Z4117 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1230,Z2185,Z3540⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R u127 (R u111 Z2411 111) 127),Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1794 u97 97) u107 107),Z2753,Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
