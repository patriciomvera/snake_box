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
private def s2546962 : Store4 := (node (node (node (node (node (lf 155655) (lf 12685058227) (lf 1657386792259289136) (lf 16241279022)) (node (lf 12013723795) (lf 175926223011888) (lf 3162407) (lf 14630649946)) (node (lf 1288046537603203086) (lf 62127843434573) (lf 3457387) (lf 1288046537603203086)) (node (lf 12282290311) (lf 68725718556701) (lf 100066027552796) (lf 12282290311))) (node (node (lf 7305658333200028598407) (lf 1581225) (lf 139104664576213) (lf 12482797626)) (node (lf 86871553228934) (lf 11953940565911115726914) (lf 3506491) (lf 16912449642)) (node (lf 18143888220177) (lf 133055135768722) (lf 3342711) (lf 18143888220177)) (node (lf 7315267629) (lf 139103053717661) (lf 100066161770526) (lf 7315267629))) (node (node (lf 1155085) (lf 68723839311931) (lf 139104664395965) (lf 15369502784)) (node (lf 87421711769739) (lf 7047159881) (lf 3162443) (lf 87421711769739)) (node (lf 106113677893777) (lf 12617969311018801217558) (lf 102264245534736) (lf 106113677893777)) (node (lf 1360112928808026126) (lf 1859683) (lf 12214255651) (lf 1360112928808026126))) (node (node (lf 79174434898054) (lf 139100906021037) (lf 3457297) (lf 1876046)) (node (lf 1286173) (lf 7315529805) (lf 3375457) (lf 1286173)) (node (lf 368681) (lf 121510733439131) (lf 12482723864) (lf 368681)) (node (lf 105564995944592) (lf 1621353596925313064) (lf 1335408) (lf 105564995944592)))) (node (node (node (lf 1204359) (lf 1499191) (lf 7718330451) (lf 12214362166)) (node (lf 14161436819) (lf 12953559217) (lf 3359023) (lf 15033253984)) (node (lf 87971601793166) (lf 53331750412305) (lf 3375473) (lf 87971601793166)) (node (lf 7046766601) (lf 139103322218715) (lf 10469621788) (lf 7046766601))) (node (node (lf 109962438246537) (lf 1414163272303001642) (lf 9298262528114529304756) (lf 123157785346106)) (node (lf 1269787) (lf 1745101) (lf 3375425) (lf 1269787)) (node (lf 53328528777233) (lf 14564368595) (lf 3375485) (lf 53328528777233)) (node (lf 11611234445) (lf 1843297) (lf 10603839518) (lf 11611234445))) (node (node (lf 25840603766799) (lf 68723570860061) (lf 139104060407996) (lf 138551351017536)) (node (lf 120407060603027) (lf 14027399305) (lf 3408207) (lf 120407060603027)) (node (lf 864779649745649808) (lf 53332287348761) (lf 9664380944) (lf 864779649745649808)) (node (lf 35737416622121) (lf 860261) (lf 12886237248) (lf 35737416622121))) (node (node (lf 82209907429036952849072136) (lf 106115557073053) (lf 3490077) (lf 16912449614)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 3514795) (lf 85837127663781805736280084)) (node (lf 1482915) (lf 120960977551514) (lf 704536) (lf 1482915)) (node (lf 102816619602099) (lf 1630362445917470794) (lf 12214255662) (lf 102816619602099)))) (node (node (node (lf 1335443) (lf 1396146124410372118) (lf 134156727763122) (lf 123157516910646)) (node (lf 17044108140563) (lf 581699) (lf 3522863) (lf 1876074)) (node (lf 18144022470681) (lf 123709085556881) (lf 3506545) (lf 18144022470681)) (node (lf 1400875) (lf 139103053766861) (lf 15369207836) (lf 1400875))) (node (node (lf 9597722763) (lf 102816351084699) (lf 205616325509174) (lf 12483166266)) (node (lf 32437539397643) (lf 1630279) (lf 3506497) (lf 32437539397643)) (node (lf 53330676293657) (lf 16443449557) (lf 3539325) (lf 53330676293657)) (node (lf 15906250925) (lf 1585320401323032608) (lf 10604027934) (lf 15906250925))) (node (node (lf 43432789794827) (lf 95509714830349899516968988) (lf 3195139) (lf 15033172035)) (node (lf 102815008776339) (lf 58829979639883) (lf 3424599) (lf 102815008776339)) (node (lf 319523) (lf 15101272265) (lf 9664593936) (lf 319523)) (node (lf 62125695688721) (lf 1908965) (lf 704547) (lf 62125695688721))) (node (node (lf 7674638256168252833928) (lf 139100905906333) (lf 3473695) (lf 1876054)) (node (lf 8117288054694580748428) (lf 14832738445) (lf 3309923) (lf 8117288054694580748428)) (node (lf 1482925) (lf 68725987057755) (lf 1875992) (lf 1482925)) (node (lf 133602945163411) (lf 1941613) (lf 639022) (lf 133602945163411)))) (node (node (node (lf 9597689991) (lf 1499317) (lf 13724904574675183108148) (lf 12214730806)) (node (lf 30238650327047) (lf 598083) (lf 3522871) (lf 16912449637)) (node (lf 35736342749209) (lf 50033618231379) (lf 3342709) (lf 35736342749209)) (node (lf 102815948431499) (lf 123709890928797) (lf 138548935098396) (lf 102815948431499))) (node (node (lf 11476885643) (lf 102816283967642) (lf 1711436585663037532) (lf 12885540928)) (node (lf 32437673615371) (lf 1646665) (lf 3195205) (lf 32437673615371)) (node (lf 123705863954589) (lf 5973401623) (lf 86871082516496) (lf 123705863954589)) (node (lf 8707709976289488486540) (lf 123709823844560) (lf 133051511095326) (lf 8707709976289488486540))) (node (node (lf 43433863536647) (lf 139101174472891) (lf 3482023) (lf 704590)) (node (lf 120409073901723) (lf 120410282221707) (lf 3490139) (lf 120409073901723)) (node (lf 1368227) (lf 1558296054712647706) (lf 10603446296) (lf 1368227)) (node (lf 106114751766673) (lf 1859783) (lf 15033720928) (lf 106114751766673))) (node (node (lf 5570453523) (lf 9298023808194401632412) (lf 3195173) (lf 16912449622)) (node (lf 17044242358287) (lf 1504246261309030414) (lf 3309929) (lf 17044242358287)) (node (lf 1368103) (lf 68725718605853) (lf 16912449560) (lf 1368103)) (node (lf 4094074931) (lf 130307430383788) (lf 827438) (lf 4094074931))))) (node (node (node (node (lf 548871) (lf 1548469) (lf 1990771) (lf 16912449582)) (node (lf 14161207443) (lf 175926223011872) (lf 3211559) (lf 133055537627226)) (node (lf 88521357615255) (lf 53331750412361) (lf 3506539) (lf 88521357615255)) (node (lf 3288670247) (lf 105180088500219139439820828) (lf 102265050841116) (lf 3288670247))) (node (node (lf 1122313) (lf 105565331554472) (lf 139104664576181) (lf 12482887738)) (node (lf 100065692762246) (lf 1679561) (lf 3522875) (lf 16241279088)) (node (lf 35736342732825) (lf 6241853525) (lf 3449251) (lf 35736342732825)) (node (lf 7315365933) (lf 139103053652125) (lf 102265185058846) (lf 7315365933))) (node (node (lf 95117487743115) (lf 33539064504349) (lf 139104597410012) (lf 12885770304)) (node (lf 102815008792731) (lf 14027399367) (lf 3195211) (lf 102815008792731)) (node (lf 123705863938193) (lf 1777753) (lf 105562780467216) (lf 123705863938193)) (node (lf 1450033) (lf 13060808269526108487714) (lf 12215148598) (lf 1450033))) (node (node (lf 1187857) (lf 139100906021021) (lf 3490065) (lf 868430)) (node (lf 51129237069837) (lf 14027432139) (lf 3408225) (lf 51129237069837)) (node (lf 434217) (lf 120410684874907) (lf 12885426200) (lf 434217)) (node (lf 105564995911824) (lf 1908937) (lf 16241680498) (lf 105564995911824)))) (node (node (node (lf 1335431) (lf 3691405351) (lf 134706483585203) (lf 12214452278)) (node (lf 29139004497941) (lf 12953559201) (lf 3408175) (lf 15033303136)) (node (lf 87971601760398) (lf 62127843434513) (lf 3408241) (lf 87971601760398)) (node (lf 1384615) (lf 123709890977949) (lf 10469687324) (lf 1384615))) (node (node (lf 1812062219) (lf 1414163272303001626) (lf 942167) (lf 12483076154)) (node (lf 32437673631771) (lf 1876173) (lf 3408193) (lf 32437673631771)) (node (lf 53330676293661) (lf 14832804051) (lf 3391869) (lf 53330676293661)) (node (lf 15906218155) (lf 53332555800657) (lf 10603905054) (lf 15906218155))) (node (node (lf 43432789811215) (lf 68723839311925) (lf 1139544861982818492) (lf 639043)) (node (lf 102814874558603) (lf 14564270217) (lf 3457359) (lf 102814874558603)) (node (lf 1008894837821505680) (lf 53332287332377) (lf 123154966773776) (lf 1008894837821505680)) (node (lf 62125695688745) (lf 893029) (lf 1335363) (lf 62125695688745))) (node (node (lf 6493974569610265067656) (lf 139101174472877) (lf 3359007) (lf 14630469718)) (node (lf 103914654638235) (lf 15906513101) (lf 3539297) (lf 103914654638235)) (node (lf 1417385) (lf 120410617757850) (lf 14630469656) (lf 1417385)) (node (lf 133603213615283) (lf 1630362445917470762) (lf 12482723886) (lf 133603213615283)))) (node (node (node (lf 89070240874630) (lf 12282388647) (lf 133605831098546) (lf 12214640694)) (node (lf 30238650343447) (lf 614467) (lf 3162419) (lf 917605)) (node (lf 35736342749213) (lf 123709085524113) (lf 3539313) (lf 35736342749213)) (node (lf 32438747488267) (lf 121510733389981) (lf 10469851164) (lf 32438747488267))) (node (node (lf 11476770955) (lf 103366643826858) (lf 2007257) (lf 133053390143546)) (node (lf 50031738724379) (lf 47834058006599) (lf 3522881) (lf 50031738724379)) (node (lf 53330676293649) (lf 16443482325) (lf 3383707) (lf 53330676293649)) (node (lf 12684992653) (lf 1585320401054597152) (lf 15369224222) (lf 12684992653))) (node (node (lf 43433863536651) (lf 106115557187765) (lf 3293443) (lf 868419)) (node (lf 120407194820755) (lf 58829174300683) (lf 3359067) (lf 120407194820755)) (node (lf 352291) (lf 123159866671304) (lf 133050571571216) (lf 352291)) (node (lf 62126769446957) (lf 1941733) (lf 1335382) (lf 62126769446957))) (node (node (lf 3422740499) (lf 7084401006900703232156) (lf 3490079) (lf 868438)) (node (lf 8117414157133615939724) (lf 44535523139599) (lf 3342691) (lf 8117414157133615939724)) (node (lf 1876141) (lf 53332555816989) (lf 868376) (lf 1876141)) (node (lf 133603213598867) (lf 68727060930667) (lf 704558) (lf 133603213598867)))) (node (node (node (lf 10134560903) (lf 1581239) (lf 16980549875) (lf 133053121708086)) (node (lf 47832447049751) (lf 630851) (lf 3359035) (lf 16913309820)) (node (lf 53328528793625) (lf 133605361361107) (lf 3211639) (lf 53328528793625)) (node (lf 94569476931722) (lf 139103322218701) (lf 10603487262) (lf 94569476931722))) (node (node (lf 13624369291) (lf 1548349) (lf 1711436585663037500) (lf 12885606464)) (node (lf 50029859659787) (lf 5973286983) (lf 3227973) (lf 50029859659787)) (node (lf 106113677910161) (lf 5839151175) (lf 10939924496) (lf 106113677910161)) (node (lf 1360113478899417126) (lf 123709823844512) (lf 138549069316126) (lf 1360113478899417126))) (node (node (lf 43433863667727) (lf 103916399665309) (lf 3514795) (lf 14630469710)) (node (lf 120409073868947) (lf 13691871370) (lf 3539291) (lf 120409073868947)) (node (lf 1400995) (lf 1558296054712582170) (lf 1335320) (lf 1400995)) (node (lf 106114751733905) (lf 1859751) (lf 1876131) (lf 106114751733905))) (node (node (lf 10134659219) (lf 9298010295745849426076) (lf 3260709) (lf 123159932829786)) (node (lf 1288047087694594070) (lf 1504245711217672206) (lf 3342697) (lf 1288047087694594070)) (node (lf 30239724216359) (lf 68725987057749) (lf 86871887822876) (lf 30239724216359)) (node (lf 7852171315) (lf 1657386792527921232) (lf 1876014) (lf 7852171315))))) (node (node (node (node (lf 9518817198302440800262) (lf 2007221) (lf 7852679267) (lf 102266795671606)) (node (lf 12013756563) (lf 1441187618913386528) (lf 3309863) (lf 138553095848026)) (node (lf 88521357615247) (lf 62127843434569) (lf 3539307) (lf 88521357615247)) (node (lf 7046766631) (lf 123709890978005) (lf 105563585773596) (lf 7046766631))) (node (node (lf 13745036271623) (lf 1531963) (lf 16980549845) (lf 12482953274)) (node (lf 10330573015638421454868) (lf 1745097) (lf 3277117) (lf 16912449648)) (node (lf 53328528777241) (lf 7852499029) (lf 3187075) (lf 53328528777241)) (node (lf 11879686315) (lf 8265136760400524181660) (lf 105563719991326) (lf 11879686315))) (node (node (lf 1171471) (lf 68723570860085) (lf 139104597409980) (lf 12885819456)) (node (lf 120407194837147) (lf 14564335817) (lf 3244363) (lf 120407194837147)) (node (lf 123708011454621) (lf 53332287348821) (lf 9664225296) (lf 123708011454621)) (node (lf 35737416622125) (lf 133056209641634) (lf 12482723875) (lf 35737416622125))) (node (node (lf 44532435656719) (lf 106115557138589) (lf 3424537) (lf 917582)) (node (lf 51131384602653) (lf 14832738507) (lf 3473761) (lf 51131384602653)) (node (lf 10773348927599370633250) (lf 120960977617098) (lf 548888) (lf 10773348927599370633250)) (node (lf 1466419) (lf 1908905) (lf 16912449571) (lf 1466419)))) (node (node (node (lf 1204363) (lf 3691405335) (lf 134156727894226) (lf 12214517814)) (node (lf 116560313360530) (lf 12953460897) (lf 3457327) (lf 133055940280416)) (node (lf 87421510402190) (lf 62128917192777) (lf 3457393) (lf 87421510402190)) (node (lf 1450153) (lf 139103053766869) (lf 119857237147676) (lf 1450153))) (node (node (lf 5033287691) (lf 1414163272302936090) (lf 942135) (lf 15369453626)) (node (lf 50029859676187) (lf 1876181) (lf 3440961) (lf 50029859676187)) (node (lf 35736342700049) (lf 16443416787) (lf 3416479) (lf 35736342700049)) (node (lf 12685025453) (lf 1585320401323098192) (lf 119857371365406) (lf 12685025453))) (node (node (lf 43433863553039) (lf 68723839311917) (lf 3162371) (lf 704579)) (node (lf 120407060603019) (lf 8560262142083443769480) (lf 3490127) (lf 120407060603019)) (node (lf 1008911880453079196) (lf 53332287234073) (lf 15369109520) (lf 1008911880453079196)) (node (lf 35737416622097) (lf 958565) (lf 639011) (lf 35737416622097))) (node (node (lf 7674638247921714299016) (lf 139101174472861) (lf 3408159) (lf 15033172054)) (node (lf 121506840682651) (lf 14027432077) (lf 3162467) (lf 121506840682651)) (node (lf 1482921) (lf 1810525) (lf 15033171992) (lf 1482921)) (node (lf 102816619585683) (lf 1630362445917274154) (lf 12885426222) (lf 102816619585683)))) (node (node (node (lf 2617368583) (lf 12282388631) (lf 2007157) (lf 15369420854)) (node (lf 47830836387863) (lf 680003) (lf 3309875) (lf 1876080)) (node (lf 53328528793629) (lf 114912656949392) (lf 3277173) (lf 53328528793629)) (node (lf 58827831894059) (lf 139103053766813) (lf 10469900316) (lf 58827831894059))) (node (node (lf 10403045515) (lf 103366643826842) (lf 16376463576) (lf 138550948364346)) (node (lf 32437673615379) (lf 47834057990151) (lf 3547567) (lf 32437673615379)) (node (lf 88521357631633) (lf 5973401683) (lf 9663873040) (lf 88521357631633)) (node (lf 15906349229) (lf 123709890961569) (lf 10604068894) (lf 15906349229))) (node (node (lf 25840603750407) (lf 106115557187757) (lf 3326211) (lf 917571)) (node (lf 102815008776331) (lf 99739700883462732043010058) (lf 3391835) (lf 102815008776331)) (node (lf 417827) (lf 1794139) (lf 138548129792016) (lf 417827)) (node (lf 62126769446953) (lf 2007269) (lf 14630469667) (lf 62126769446953))) (node (node (lf 3422773267) (lf 9298023808194401697964) (lf 3522847) (lf 917590)) (node (lf 8117414157133615890572) (lf 1504246261309063238) (lf 3178857) (lf 8117414157133615890572)) (node (lf 1876149) (lf 68725718605909) (lf 917528) (lf 1876149)) (node (lf 6863008549520194945170) (lf 62129722712141) (lf 14630469678) (lf 6863008549520194945170)))) (node (node (node (lf 10134610055) (lf 1499305) (lf 16443662549) (lf 138550679928886)) (node (lf 100615985488019) (lf 696387) (lf 3391803) (lf 917610)) (node (lf 35736342749201) (lf 133605361344659) (lf 3252619) (lf 35736342749201)) (node (lf 1417261) (lf 123709890863261) (lf 10940039198) (lf 1417261))) (node (node (lf 13624500363) (lf 35738222026805) (lf 1711436585662906428) (lf 119859653066816)) (node (lf 50031738740763) (lf 5973352521) (lf 3293509) (lf 50031738740763)) (node (lf 123705863954577) (lf 5839151127) (lf 9664053264) (lf 123705863954577)) (node (lf 1360113478899417102) (lf 123709823778976) (lf 376867) (lf 1360113478899417102))) (node (node (lf 87420906365067) (lf 139100906021045) (lf 3547567) (lf 15033172046)) (node (lf 120409073868939) (lf 1679437) (lf 3244381) (lf 120409073868939)) (node (lf 1466531) (lf 1558295504352788506) (lf 376856) (lf 1466531)) (node (lf 105564995944616) (lf 127558517047462) (lf 1335402) (lf 105564995944616))) (node (node (lf 10403094675) (lf 9298023808193998979228) (lf 3309861) (lf 14630559834)) (node (lf 1288047087694594062) (lf 1712209) (lf 3359083) (lf 1288047087694594062)) (node (lf 30239724199943) (lf 68725987057741) (lf 10940022812) (lf 30239724199943)) (node (lf 7852236853) (lf 1657386792527921200) (lf 868398) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 12685058197) (lf 7852679219) (lf 105565330604086)) (node (lf 14161240211) (lf 175926222913568) (lf 3326251) (lf 15369764960)) (node (lf 87971601793174) (lf 62128917192783) (lf 3285391) (lf 87971601793174)) (node (lf 7046832169) (lf 123709890977997) (lf 10469531676) (lf 7046832169))) (node (node (lf 109962438189190) (lf 33539064487963) (lf 16980549813) (lf 119859250413626)) (node (lf 10330573015638421454856) (lf 1876169) (lf 3350935) (lf 138554706460786)) (node (lf 35736342732817) (lf 7852433429) (lf 3219847) (lf 35736342732817)) (node (lf 12684992683) (lf 9298167940976408625308) (lf 10603749406) (lf 12684992683))) (node (node (lf 43431850270727) (lf 68723570860077) (lf 139104597278908) (lf 133053792796736)) (node (lf 102814874558611) (lf 15638077641) (lf 3359055) (lf 102814874558611)) (node (lf 123708011454609) (lf 53332287348809) (lf 9664315408) (lf 123708011454609)) (node (lf 62125695688749) (lf 827491) (lf 12483584058) (lf 62125695688749))) (node (node (lf 82209907429036952849072140) (lf 139101174472885) (lf 3522841) (lf 16241279054)) (node (lf 51131384569869) (lf 15906480331) (lf 3490145) (lf 51131384569869)) (node (lf 1417379) (lf 120960977617050) (lf 639000) (lf 1417379)) (node (lf 92487031301390908245950482) (lf 59930564976683) (lf 16912769148) (lf 92487031301390908245950482)))) (node (node (node (lf 1335435) (lf 3691307031) (lf 134156727894194) (lf 119858981978166)) (node (lf 1237015) (lf 106115489988768) (lf 3506479) (lf 138553498501216)) (node (lf 1318945) (lf 62128917192721) (lf 3482023) (lf 1318945)) (node (lf 1908905) (lf 121510733455517) (lf 123155772080156) (lf 1908905))) (node (node (lf 2885902347) (lf 1414162721943142426) (lf 712759) (lf 12483117114)) (node (lf 32437539397651) (lf 125358554317000) (lf 3473729) (lf 32437539397651)) (node (lf 53328528744465) (lf 14832836821) (lf 3473789) (lf 53328528744465)) (node (lf 11879686285) (lf 1585320401323098144) (lf 123155906297886) (lf 11879686285))) (node (node (lf 25840603750411) (lf 68723839311901) (lf 3187075) (lf 14630469699)) (node (lf 120409073885339) (lf 1663051) (lf 3539279) (lf 120409073885339)) (node (lf 1008911880453062800) (lf 15101272277) (lf 9664544784) (lf 1008911880453062800)) (node (lf 62126769446959) (lf 1876195) (lf 1335374) (lf 62126769446959))) (node (node (lf 7674638256168252850316) (lf 139100905971869) (lf 3440927) (lf 827478)) (node (lf 121508719763613) (lf 15906611405) (lf 3195235) (lf 121508719763613)) (node (lf 1876137) (lf 53332555817037) (lf 827416) (lf 1876137)) (node (lf 133603213631667) (lf 1630361895557480490) (lf 548910) (lf 133603213631667)))) (node (node (node (lf 4764852231) (lf 100617260679318) (lf 68727329415253) (lf 12214681654)) (node (lf 47832447000599) (lf 811075) (lf 3326259) (lf 16242221170)) (node (lf 18144022437905) (lf 1728595) (lf 3309941) (lf 18144022437905)) (node (lf 90067113590792198824411146) (lf 139103322218709) (lf 133051376877596) (lf 90067113590792198824411146))) (node (node (lf 11476787339) (lf 103366643761306) (lf 2072701) (lf 12885450816)) (node (lf 50029859659795) (lf 13423403142) (lf 3178821) (lf 50029859659795)) (node (lf 106113677910173) (lf 5973401671) (lf 85771570872336) (lf 106113677910173)) (node (lf 15906218125) (lf 123709890896033) (lf 10604118046) (lf 15906218125))) (node (node (lf 43432789794823) (lf 106115557187741) (lf 3350935) (lf 16912449603)) (node (lf 120407194820747) (lf 99740291233316286277107722) (lf 3473755) (lf 120407194820747)) (node (lf 811043) (lf 1558296054712647754) (lf 10469212184) (lf 811043)) (node (lf 62126769446929) (lf 1908963) (lf 15033172003) (lf 62126769446929))) (node (node (lf 5570256915) (lf 9298023808194401697948) (lf 3178789) (lf 16241279062)) (node (lf 1302559) (lf 1504246261309063182) (lf 3211625) (lf 1302559)) (node (lf 1026919682631073954) (lf 68725718605901) (lf 16241279000) (lf 1026919682631073954)) (node (lf 8929043885775664726162) (lf 139104127393965) (lf 15033172014) (lf 8929043885775664726162)))) (node (node (node (lf 11208351879) (lf 1581237) (lf 16443662517) (lf 105565599039546)) (node (lf 100615985488007) (lf 696393) (lf 3473723) (lf 16241279082)) (node (lf 53330676293663) (lf 119860996235410) (lf 3309943) (lf 53330676293663)) (node (lf 4094042157) (lf 139103322218653) (lf 10603577374) (lf 4094042157))) (node (node (lf 7453250302387237781643) (lf 35738222026781) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 87421711769747) (lf 7047094345) (lf 3342661) (lf 87421711769747)) (node (lf 123708011454623) (lf 5839052823) (lf 100065222246416) (lf 123708011454623)) (node (lf 1360113478899384334) (lf 123709555343520) (lf 1335342) (lf 1360113478899384334))) (node (node (lf 87420906365063) (lf 103916399599773) (lf 3383707) (lf 827470)) (node (lf 8043492070650799079562) (lf 6241787981) (lf 3318163) (lf 8043492070650799079562)) (node (lf 1859747) (lf 121510733439179) (lf 12214255640) (lf 1859747)) (node (lf 97318323159184) (lf 1908841) (lf 917539) (lf 97318323159184))) (node (node (lf 10403111059) (lf 1581121) (lf 3326245) (lf 14630600794)) (node (lf 1288047087694561294) (lf 53331750412365) (lf 3391851) (lf 1288047087694561294)) (node (lf 10846928731713944436742) (lf 68725987057693) (lf 10469359644) (lf 10846928731713944436742)) (node (lf 1482931) (lf 1657386792527724592) (lf 917550) (lf 1482931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa60e881d70bd9 0x1aa429e81cf0a85 0x1ab618382f48d57 0x11aa357c2c5055d) (w 0x1ac6254846b8a66 0x14cc25446b381f6 0x1ade05e80fa8d6b 0xa1c259c45d0965)) (q (w 0xa1c22d84b08d73 0x2a411a46bb88e6 0x1afe05e86288d7b 0xeca360c5330911) (w 0x11ac27046c3823e 0x126a363c0ff0d8b 0x62c10b449b8a66 0x122635a84888d93))) (q (q (w 0x1422365c2e30d5d 0x117423a46cd8a66 0x118e274846288eb 0xa1a367c6c10a11) (w 0xdcc2ca46d1839e 0x143c23846d38d02 0x8fc2ca46d5891a 0x15ae04a856a8daf)) (q (w 0x47c36cc0bd01f9 0x1b760ca81bc8db7 0x4a36fc59f0b46 0x124a370c15d03e6) (w 0x5940f384770a4a 0x1b8e12082808927 0x3fa372c6d501f9 0x7d2373c11b0126)))) (q (q (q (w 0x6ac22246e983fe 0x126c25446eb834e 0x1bbe09f810a8ddb 0x18f431f83890c91) (w 0x116424681be8de3 0x1bd607f84710de7 0xeec1de83290d95 0x12ea365c36906ce)) (q (w 0xe0c15084dd0a3a 0x137620d84108707 0x1bde14286b101fd 0x1be6295852d09c5) (w 0x139a37dc5d30025 0x1bfe25886fd89d2 0x143c26547018762 0x123c27484cc8997))) (q (q (w 0x1c0e36283b0899b 0x1c16295852d0955 0x1384383c53309a5 0x1c2e22d84a08e13) (w 0x11b4386c52d0939 0x1c2e38584d88e1f 0x4a388c7070a51 0x172400947138bce)) (q (w 0x17662ec80128b93 0xaba2e3c5c70025 0xa1238ac39b072e 0x116424647178dfe) (w 0x1bce37984ae891b 0x176e15785db0025 0x134238cc1e50455 0x10bc30344d18a46))))) (q (q (q (q (w 0x10bc2d5471b8c76 0x170c009471d8b42 0x124622e84908b87 0xaba38fc42f0c39) (w 0x14b429543918722 0x116e22d84728a57 0x11ce33885d302ed 0x11122e9c4b70541)) (q (w 0x5da390c3d307aa 0x11fa2f3c69b0bce 0x103a22bc16508ae 0x1c8e1e7847f87aa) (w 0x1842392c6c109c1 0x106c2074727885e 0x1cae37982848e53 0x1cb604e80d3020d))) (q (q (w 0x1384397c533098d 0x1352399c2f90e63 0x106c21a47358a5a 0x1ce626584708e6f) (w 0x166239dc0ff05f2 0x18ca39ec241047e 0x180a39fc597047e 0x3fa3a0c57f049e)) (q (w 0x16fc00947438d76 0x173e2e780128b7f 0x19ea3a2c4590a19 0x1d1e2c7868f06f2) (w 0x8b2299c53309f9 0xa1a3a4c249032a 0x1bcc143474b839a 0xff436684fc8e9b)))) (q (q (q (w 0x1ad427e474f87d6 0xdac17282da89fb 0x1c14141475186ce 0x1d5629985288ea7) (w 0x8d213dc20304f5 0x15a23abc1ff0406 0x149422647598262 0x1d760ca81c08eb7)) (q (w 0x1d7e0de84890509 0x1136227844d0009 0x122a227c52b0a15 0x127624e87618a5a) (w 0x8b23b1c6ed0505 0x117425147658dda 0x128e24d852888bb 0x12ba263c6cd098d))) (q (q (w 0xe4222cc50d08b2 0x20c0834391871a 0x140628785008a1b 0x6541f646cd893e) (w 0xfb4366822c8ecf 0x1da629684fe8d9b 0x13fa367c6cf0379 0x149426044ff8ec2)) (q (w 0x130615082d5096e 0x1c23b0c13f020d 0x964223476b8596 0x17fc0e685508edb) (w 0x1dba3b8c1cf0edf 0xfcc21f476f8d56 0x1dd61f983fe8ee7 0x16123bbc387055d)))))) (q (q (q (q (q (w 0xcc415747798492 0x1dee09c83bc8663 0x85a3bec351055d 0x65430f477f83ca) (w 0x10d410284288f03 0x1e0e1c287768853 0x7860f1816b03c1 0x4a0f1c4150869)) (q (w 0x80c147455b8ab6 0x5b40b881df0f0b 0x117c294843e83bf 0x143ad84b688bf) (w 0x174084475b8542 0x1e260f782168f0f 0x1e2e1df82e90775 0x1e36084807f0ddd))) (q (q (w 0x8da3c7c1ef0471 0xb141dd479184aa 0x2cc2c542c5877a 0x4f408447938cd6) (w 0x1c5c1d7479580ba 0x1e5e27485108e2f 0x111a3ccc3330819 0x63c21a479b8712)) (q (w 0x17a4024853e831f 0xdac17283668f3b 0x1e7e04a80fa85cb 0x11b23d0c1ef0825) (w 0xc441de452d8a5a 0x1c3c11647a3828e 0x110a3d2c0ab0f3e 0xec16d47a7836a)))) (q (q (q (w 0xa0a01dc36706ca 0x50c18a4367849e 0xaa415283b90776 0x1eae06c82348f53) (w 0x117e1ab845f09a5 0x13523d6c3f307d1 0xd3c3be44d58a5a 0xb44056835a8a5b)) (q (w 0x1ebe36283b28efb 0x2ac07d47b181fa 0x1bc00c80268f67 0xdc41ad401980e2) (w 0xd6438483ae8f6b 0x1ee635582868f6f 0x103a273c79709cd 0x314084479783de))) (q (q (w 0xecc39882f48f77 0xbdc39c80fe8f7b 0x1f0611d82368f7f 0xfea3e1c7af01f5) (w 0x107420647c5860e 0x1f26131857e8f8f 0x157225fc4bf0541 0xde42bf47cb8692)) (q (w 0x1b1636280fa8f9b 0x12623e7c4b306cd 0x9241154499896a 0xfec27383ac8fa3) (w 0x1f5618383fe8fa7 0x12da3ebc2370bd5 0x12de15084ed0a4a 0xa823ecc42f0bd1))))) (q (q (q (q (w 0x22418f44bb8976 0x113c21c47db881e 0x106c22147dd87f6 0x1f8605e822e8fbf) (w 0x1f8e09f87410bd9 0x1f961dc83bf073a 0xba41dd81390fc5 0x50c29e47e38fca)) (q (w 0x1f9617e830b077a 0x1e2a25ec4bd0541 0x1cc41d847e7827e 0x2b43e485ea8e63) (w 0x1ccc1d947c9817a 0x136627484d88e67 0x134a3f4c0dd06d5 0x110a269c2830d6a))) (q (q (w 0x110c30146b5872e 0x8d23f5c36d06e2 0x110a3f6c0c304ae 0x51c29e47ef8e2a) (w 0x57c1e247f18bda 0x7de0ae81f6878b 0x7d20cdc15b0335 0xf4c1fc41f582ba)) (q (w 0x1ba60ae86e887f3 0xb5a3b7c27f0edd 0xa4c16a42d78526 0xf861e483e085ab) (w 0x79a20cc3cd0831 0x54c0cb41e782aa 0x5fe0a8817e832f 0x124a0abc1570785)))) (q (q (q (w 0xe643d443c382aa 0x114e22980048927 0x1222ac4550009 0x11dc0b2400588a2) (w 0x11de23c816488a3 0x59223cc47b02c9 0x12e4150416588fa 0x11ee28d84308543)) (q (w 0x10c223ec51f0861 0x148c23244318a42 0x1186287846088cb 0x119a234c4e908d1) (w 0x14942764467896a 0x12062928480896b 0x130a25cc52709dd 0x149c00244c38a4e))) (q (q (w 0x11de2938476800b 0x12ea150c5270541 0x141c23c44bb8a3a 0x114e26f845288f3) (w 0x121a25ec4df0979 0x129c24b4487894e 0x11562538454892f 0x4a0acc1590025)) (q (w 0x57c009416982d2 0x56e0ad801282bf 0x4a0aec15d0025 0x172c009416782ce) (w 0x137e2ce8012894f 0x4a274c5e30025 0x15f400944ed8bc2 0x141e2ee801289df))))))) (q (q (q (q (q (q (w 0x5da009c53b0025 0x3c0bb400b8016 0x460088176801f 0x55e1e3829702ad) (w 0x1e920bbc3cf0789 0x1cd426443c58222 0x146e05987d08a1f 0x1476007800b02b9)) (q (w 0x28a28fc23f0505 0xe40cd4521803a 0x8d40d3819a8a47 0x21c293c2390a4b) (w 0x11641ff453b801a 0x1676120857d850a 0x50c29e804b0be1 0x25407f87b30afe))) (q (q (w 0xcac3cc45cb821e 0x103c19684128bbb 0x178e39c80fc8bc3 0xf5c21a479985f6) (w 0xcbc19985dd0f4b 0x17ec29687a48f53 0x1e962fd82af083a 0x1f1e2fd82af0f8e)) (q (w 0xfe23e8c4d506b9 0x1ad43f9c447036a 0xfcc1bc845e8d6b 0x15fc30185ed0e7a) (w 0x124c35a821b0bd6 0x10bc2f481ef0bfe 0x17cc2fe85f105a2 0x17d43d285e10f52)))) (q (q (q (w 0xc5c18d8329065a 0xcb62fd82af0f8e 0x115a249c7550f59 0x1c441ad424d849a) (w 0x9241bc80b3087e 0x42401880f08f4b 0x2740af40318182 0x9a414747a9813e)) (q (w 0x1fd61bc877c8f8f 0xc2c3fbc74507fd 0x14f4355852f0ff3 0x1f9c3f1813d087e) (w 0x1f343f1c78b086e 0x1fc23e6c78b0272 0x3f421f804b049e 0x136c38384750a52))) (q (q (w 0x1f8c2cf80ad0efa 0xdb43c5810f07e6 0x1f8e2ff839d0afe 0xffc2bf81450d51) (w 0x1cbc39a85090fea 0x167c02582f70992 0x14f42ff83f30f9a 0x1f8c1dc82fd0622)) (q (w 0x17f419682d10f16 0xf043d646a98be2 0x1ec103808c8f9b 0x1ee08380f101e6) (w 0x3c60ab845509e5 0x1eb402b80510122 0x11d428080fd01f6 0x1df408884db09ae))))) (q (q (q (q (w 0x1461688379015a 0xe7418881430779 0x12c08b87be840f 0xe743f282070a7a) (w 0x17cc04a80510afe 0x100c2de85ef0aba 0x1462fe82d10bfe 0x66a3bec1ef0fb1)) (q (w 0x8e412a87bf806e 0x1f323f1c109046a 0xc7c26b84130a02 0x1f8c05480d106b6) (w 0x17ac1bc83550efa 0x17cc2fe83f30f4a 0x10fc3e785308efb 0x1df42f6824f0246))) (q (q (w 0xde415483b50aba 0x15f23e6c5fd07e6 0x17b4355824f0246 0xef43be82fd0622) (w 0x1df62fe83f30552 0x93c3e7c30b0af9 0x4f42f6853d0d56 0x15723f1c10f027e)) (q (w 0x1aa419687cd0efa 0x17fc1f987e30bfe 0x1442cf85fd05a2 0x88400546a9865a) (w 0x77c04680f504d2 0x1aac096859c83bf 0x17ac2df81df0bda 0x1ec06180c1017e)))) (q (q (q (w 0x4e42ff85fb0aba 0x81c1de82ed0a7a 0x15fc1ce87e50272 0xaa4028859f0d52) (w 0x17f42ff83f3065a 0x86c3ec40518be2 0x1676254828283bf 0x2c2df46a988d6)) (q (w 0x10422dfc00f0022 0x1aa407d477d862e 0x8ec04a87c90f9b 0x17c23e4c5ed021e) (w 0x12bc3a283ff0616 0x4f429e86ab050a 0xa2c2f687c90b3e 0x17fc1de810f0aba))) (q (q (w 0x111c1f882eb0476 0xe6c2f9841b0fbe 0x14619680510c06 0x12c18585e305ed) (w 0x90406785ea8bc7 0x1f261b382830afe 0x1e7c3a080c50b3d 0x1574054812d050a)) (q (w 0xffc28984b308ea 0xda42ff876f07e6 0xbf418882e30a7a 0xb8e30183870bfa) (w 0x1e7c23584a90f91 0x1f8c2f847d98152 0xda23f2c1390afe 0x105420647d98fb2)))))) (q (q (q (q (q (w 0x1eb43a083c10876 0x14f43b4852b0286 0x2a43cf85e308da 0x180c1f9810f05ca) (w 0x7bc292878e85cb 0x12d419285d28a4b 0xacc120843f0876 0x13443d6834102ae)) (q (w 0x11b423787690a56 0xb742f785f90b96 0x17aa159c09507e6 0xc5c1b182b30a4a) (w 0xb3c16c85f105ca 0x17a43f2859f0fb2 0x100c2ff83f3085e 0xef408786030bfa))) (q (q (w 0x15741c383b90686 0x77e0ef85ed05c6 0xace08786a90f3d 0x167c06c821904e5) (w 0x17b421785e90566 0x3ac054855d0516 0x111c1b483bd0476 0x106c17382eb07ee)) (q (w 0xe1c2f981df0fbe 0x14619680510bea 0x3ae0e1823b051d 0x117a0efc4b30505) (w 0x17ca145c3f305a2 0xd62159c6010856 0x131c17a42e389aa 0x98c22342e587f6)))) (q (q (q (w 0xd0602f810a865b 0x110a1b1c3f307f5 0x2a41b4445f8fe6 0x1164200446f859e) (w 0xd62268c287096b 0x232292c0ad06f2 0x167e07a80f300fa 0xaba2dfc5fb0b7d)) (q (w 0x10e21d1c3a10746 0x1dc07845cb87e6 0xd5c1f4802b002e 0x14cc17a82f706b6) (w 0xeb4270872f0e0e 0xb416b401785a2 0x13ea016c2f905ea 0x1bfc1d7407788ae))) (q (q (w 0x178e0ef84ea81e3 0x66a3ecc1810f11 0x8da3f2c23904c2 0x110411a47e784b2) (w 0x1c0c07d44418822 0xda404383208fe3 0x14ee044853a8fe7 0x21c16dc2db06d1)) (q (w 0x1fee01d8321001a 0x3ea39cc73905ed 0xe3c15742e385c6 0x131c1ff438f8726) (w 0x1be421f439385ee 0x1be61bf82490762 0x1aba214c3330851 0xd92357c32f05d2))))) (q (q (q (q (w 0x90414147f38fe6 0x1ffe12082848ffb 0x8cc11b808503ed 0x20060f6821683ef) (w 0x17b2401c21d0b7d 0x9c42df47b98f72 0x1d4c21e480584de 0x201e1f184348ea7)) (q (w 0x1f4e18383f30fa5 0x5a269c24109a5 0x17fc1b8830707e6 0x16f420185fd0686) (w 0x17dc30182b30bde 0x111c402857e802f 0xeca402c36d06e6 0xd5a404c2830dfe))) (q (q (w 0x1cbc38386ad0676 0x202e18383ad09c2 0x20161f285ff100a 0xb441a1880b0bfd) (w 0x20362fb85f30bfa 0x1fac407c1b5088d 0x8742df880d06da 0x17cc21785e90432)) (q (w 0x17dc15980170836 0x202c19b82e4802f 0xf7c2ff830707e6 0x1af2172c37105a2) (w 0x1c1c2f5835b03de 0x1d4c270823b0482 0x17b41a48131075e 0x10d420a821b0aba)))) (q (q (q (w 0x17a417283710566 0xb4430185f3085e 0x1f2c40242e58bfa 0xb9420d84350be6) (w 0x17dc15982d1002e 0xa7c1f040178bfa 0x11dc28a84f70832 0x61c0fe819f08f2)) (q (w 0x14ac1ff8439087e 0xeb427284e30e8a 0x100c18383f30fa6 0x16f42fc85ff0686) (w 0x17dc2fe86030566 0x53408287d683fb 0x1dbc0368071047e 0x1abc0db82cb0afe))) (q (q (w 0x111c2228391072a 0xa1c14181c30476 0x1bac1d784eb0966 0x15742f685bf0262) (w 0x106c10c821b043a 0x17cc21785e903fa 0x5c2fa85f70bf6 0x55a038c3430566)) (q (w 0x904404414d896e 0x15742f685eb0262 0xacc208821b03de 0x10bc2f483430866) (w 0x7f62fb83070be6 0xfac12082d3032d 0x12cc29982830f5a 0x13c427584e102ae)))))))) (q (q (q (q (q (q (q (w 0x12fc25e83b3090e 0x16fc15c8131033a 0x8742ae83530bda 0x17bc2fc82190436) (w 0xdf41bd83430806 0x1c42f9842f0bd2 0xfcc2fb83070566 0x65e0fe83290bfa)) (q (w 0xd4a0fec6fd0a05 0xeca14fc2a30552 0x65c2ff42cb8262 0x86440141978c06) (w 0x6d42f9842f0bd2 0x65c20d87df088e 0x1c6159807106da 0x15742f683490595))) (q (q (w 0x7bc11a41978436 0x8ec12085eb0597 0x4c425982830f92 0x65c2ae85ed09d6) (w 0x17a418382b30436 0x17fc30185f3085e 0xe4440787de832f 0x17a410c83e30b7e)) (q (w 0x10d40c785f3085e 0x17d403881970836 0x17dc15985fb002e 0x107c0f58410802f) (w 0x65e3ed840c80e3 0xacc00b83e300a1 0x17b43a0875285a7 0x92c087875285cb)))) (q (q (q (w 0x6741898477077e 0x86c2df85ed0d56 0xf842f484f7043a 0xffc0c385f3085e) (w 0x1f7421c852f0e8a 0x16f42fc85fd07e6 0x107c20a86030572 0x1441a882d3086a)) (q (w 0xb920c3c0170566 0xefc0878143028e 0x61c17e830b0a7a 0xb4c21a84150c06) (w 0xacc00b805106a2 0x43c0a287b8830f 0x61e0c385fe85a7 0xee41dd831305a5))) (q (q (w 0x12bc35587f685a7 0xeec1698313028a 0x2543a142d38772 0x17a410d814885cb) (w 0xb4c2bf842f0fc6 0xbf418985fd07e6 0x17fc1dc83bb0be6 0xd44301818706da)) (q (w 0x61e00b82b300a2 0xd440c3841b100d 0x5e159801700a2 0x115a028c2a50749) (w 0x10620c3c1d303aa 0x13aa0e9c4bd0a2e 0x90421e42b38d72 0xe9609b828e85a7))))) (q (q (q (q (w 0xfa2243c4e70765 0x27408342d585aa 0x1456385822c896f 0xaba00bc0170be1) (w 0xd4438a43338666 0x14be1df83bd0a2f 0xd6229ec1b10889 0xcdc1d9455d8166)) (q (w 0x133c275857f85f2 0x16fe096855e8b7b 0x1ffa2f5c30b07fd 0x157a2f6c3710e02) (w 0x48c2af45f1824a 0x17de22c87748beb 0xa0a2fcc4890379 0x1d943ff45fb8496))) (q (q (w 0x2ec22945fd8482 0xe6415740b7816e 0x8f414140bb873a 0x8dc10082388bff) (w 0x4400785c28403 0x157a301c00b0c2a 0xca418f46bd812a 0x1c2e19787768653)) (q (w 0x30c3a0c1390211 0x35406885c28ea7 0x180e30a86028eef 0x180a3dcc1d90f8d) (w 0x3d2132c26904ca 0x180a03ec0f300fa 0x8ca3e3c25504a6 0x28a3e4c237010a)))) (q (q (q (w 0x2b407e47cb801a 0x1d2425187728fa7 0x10a421a44a38492 0x20400e815c8853) (w 0x1f6e24881bc8faf 0x1b3e3ba81950d9d 0x1ffa3eec7650509 0xfb22fbc1d70bee)) (q (w 0x35c08444ff89fe 0x122624481ba8fc7 0x1fae04f809d0df5 0x8d23e5c0070f95) (w 0xcac1b447e58fca 0x4323f4c7e90642 0xfdc22447eb8fd6 0x200e06081088fef))) (q (q (w 0x14e2402c41b0f2d 0x151a404c04d00b6 0x202640485a90092 0x1d0a405c30b0801) (w 0x93c2c7480d839e 0x16a40558588901f 0x2ac2ca48118c46 0xeba409c6310b6e)) (q (w 0x10bc335481586fe 0x1c7c33c48178c1e 0x18e402d85a48e3f 0x3c00585c69033) (w 0x36411c45c78c5a 0xd6c28782f69037 0x171e00885c68a1f 0x16cc005800f09bd)))))) (q (q (q (q (q (w 0x1dd426382f6903b 0x4440e44c785a2 0x442e4481d8b66 0x207e320800b001e) (w 0x208606880d50b91 0xc7a411c2030465 0x21410b48258656 0x208e0ff8822904f)) (q (w 0x20a6184830f0cc9 0x20ae1b883730b31 0xbd2279c4f302ad 0xb4417b482d85a2) (w 0xef417680f4905f 0x36411b40f5873a 0x20ce030810c9063 0x20ac2c6837f0d09))) (q (q (w 0x42401b82369057 0x1f5c11a483581aa 0x106c22247d78212 0x1f5e41a87d6906f) (w 0x14fa41ac1210a7d 0xbbc1fc4839809a 0x1df620a877c9077 0x1436006850d0ea1)) (q (w 0xfaa3a3c82b0e8d 0xfcc2da482b8782 0x111441d8446907b 0xc4418982ae9077) (w 0x210618383b0907f 0x1116213825d0889 0x16b2421c1310ab1 0xb441ad484585a2)))) (q (q (q (w 0x21261378446908f 0x12540bf816303cd 0x5403a8453090a 0x6ec0de8229045a) (w 0xa0425486c10936 0xac1164015832a 0xae360849b037a 0x65414080150952)) (q (w 0xae0ca802a802b 0x11220b1c19507d5 0x5c413c448586da 0x209c25b427784ee) (w 0xb1c1994279813a 0xcce1df878b0776 0xa9615282a90629 0x196224ac2d10d41))) (q (q (w 0x15ca3c5c5670692 0x1a32413c6890692 0x1562425c5770692 0xd4c21a4097812e) (w 0xa9c1ea82ad07a2 0xa84001817e909b 0xf8427a84f70902 0x182a001c3c9030a)) (q (w 0x180a240c619060e 0x1b2a0edc1d903b6 0x16c30544f58716 0x1af635e860c89ef) (w 0x1472427c3070765 0xf340e9451d8022 0xcce1e8833283a7 0x171a1e6c0d30a19))))) (q (q (q (q (w 0x1bf41d7450d8c5a 0x214616887a48b8f 0x214e271852b0ee5 0xfaa42ac0bf096d) (w 0x4942c243eb87e6 0x11e023806890af 0x197203bc07707c1 0xd7242cc54b0616)) (q (w 0xb441f7485b85a2 0x1ce6168873890bb 0x217e29287110879 0x8d2430c07f0469) (w 0x440af45238a46 0x218e1e7800b001e 0x5620f4c1e90a39 0x219e00788658022))) (q (q (w 0x21a62a9830b0ccd 0xda2429c8531081 0x113c3ba486b819e 0x1d143ba444f8ee6) (w 0x21be0f7823290db 0x21c61d884e70ee9 0x14e2439c30b0ee9 0x1df421e487583a2)) (q (w 0x10ac2d5435986b2 0x88410f88628efb 0x86410e886290ef 0x21ee12e823490f3) (w 0x104243ec33f01fd 0x1e9c223487f8a76 0x3c00585068f4f 0x56a283c6910022)))) (q (q (q (w 0x173a440c0110016 0x1984008800f0016 0x220e055858c8cc3 0x13fe0ca84ff0db9) (w 0x220a366c1950d99 0x1343334883817a 0x26c0498568910b 0x18140ca8616910f)) (q (w 0x4400585d89113 0x2f42bd488b801e 0x2b42c1488d8166 0x1af644386bc911f) (w 0x221e0de86d50db1 0x222a448c00f0025 0x133417b46878d0e 0xb3c1f644cd837a))) (q (q (w 0x224e21586589117 0x16c36348958cce 0x16c17d48979082 0x226e09d828e9133) (w 0xa1244ec01d020d 0x4642b6489f839e 0x228e08c82829143 0x1972452c18507c1)) (q (w 0x16c37a48a780b6 0x106424b85188deb 0x111a0f3c1fb03ce 0x19e4335858b072a) (w 0x10b421786768833 0xf541e88434885b 0x1dc4355864487a3 0x7760c681dc892f))))))) (q (q (q (q (q (q (w 0x217a28cc3f302c5 0xa3a3b8c24f06f2 0x14541ad485f83b2 0x22a638c82168a2b) (w 0xbf4032806f0a91 0x12407e4065821e 0x22b609f81089157 0x932457c37b0979)) (q (w 0x1f5c083424b8496 0xdf41bd84be849b 0x22be1be88ae8faf 0xdec202830d0299) (w 0x1dcc21d877506fa 0x12ac257852b0e8a 0xb041d9414d850a 0x532186c30d07f6))) (q (q (w 0x1af42d5414d87e6 0xdec18384c087f7 0x1dd4186837106fa 0x14ac3a286fd0ee6) (w 0xa1425584af0962 0x114032440587e6 0x130608c856880cb 0xec2458c7590cd9)) (q (w 0x2f42d548b386e2 0x16ac02d80fc916b 0x1e1e0608786916f 0x14cc116846f07dd) (w 0x2e4226446f8936 0x2a43a08792889b 0x22ee0eb880a9173 0x152445ec12d0ad1)))) (q (q (q (w 0x23060918568917f 0x230e20985e1063d 0xd62462c21f08e5 0x11ca1acc52b0e6a) (w 0x514365426984d2 0x2a4055858b0716 0xc9c0e946cb8ce2 0x3a421e82e1057a)) (q (w 0xdfc1d7843f0762 0x1e141108268857b 0xb860a28269851e 0x8b4193c70f0201) (w 0x2f4365866a8e1f 0x1e1618788b28d97 0x1ba2459c83f077d 0x22c15e48c78112))) (q (q (w 0x11a437e852901d2 0x1212074c4a10936 0x1bf41ff83b107e2 0xaf625784b10e8a) (w 0x6e2234c41b088d 0x11a433c40418082 0x121611084728373 0x1462464c26b08e5)) (q (w 0x5360e78241029a 0x8a20eec17103b9 0x232e0dd85198416 0x14cc33a814d0ce5) (w 0x19bc32682830952 0x19ca0a6c2410be6 0x126c46548cd832a 0x12a437148cb8d82))))) (q (q (q (q (w 0x88a371c2411196 0x73c33a48cf82e2 0x19cc0ca86e311a3 0x19e42f9860d0c4a) (w 0x1b9c2b446e38c76 0x128625086e788b6 0x8a2373c6e7091d 0x1b9c0e0820b0942)) (q (w 0x234e02d86588943 0x183431285f30942 0x113605a844c8943 0x11442268327045d) (w 0x5f4107820b02f6 0x89c1068100864f 0xc9c37381c0844f 0x17cc2e8866f0c9a))) (q (q (w 0x234c12282470c1a 0x189433c85f30942 0x19b42f98625119a 0x12340e044518b56) (w 0x8b4387849f041e 0x116c113822e8943 0x704245848f0e1a 0x12841238245064e)) (q (w 0x1744337864d11a6 0x89e2d586cb0c1a 0x89a122c3870a59 0x114433c85f3119a) (w 0x19d2113c6250dc6 0x19ac1b882478ee6 0x20a40e8844e864f 0x9241bf86730cea)))) (q (q (q (w 0x4ec09b85490b16 0x14a40e188ca889f 0xc9e3c9832704d2 0x41c00e83cd0145) (w 0x2a433983270212 0x21c2193c60d089e 0x1524187836d025e 0x6bc0ec867501e6)) (q (w 0x87c110856908e6 0x924147858b0386 0x19cc0ca83270476 0x17cc31280a9089e) (w 0x19e433686e3044e 0x3a61bf80e881e7 0x92407487490ce5 0x43c09b858b0ad2))) (q (q (w 0x6f2074c4030c9a 0x1eec13480450386 0xdc41bf866b0b16 0x12342948673048e) (w 0x17cc116849f0936 0x19aa0d7c5f3119a 0x11437e87bb0f0a 0x4bc3ba86cf0a22)) (q (w 0x19d42a4830f0ce6 0x8842b4847303b2 0xa3c2c581c3043e 0x3a40d7823b0492) (w 0x19e42f9862501e6 0x10b433686e3044e 0x14b41df40e98c1a 0x152400d806a81e7)))))) (q (q (q (q (q (w 0x9ec0e880a30366 0xa3c33a86ef0f1a 0x7040e1804505c2 0x19cc0ca813f0376) (w 0x189411380e90dc6 0x7443ba40a38be6 0xbf418886750a92 0xdb41dd83bd0a5a)) (q (w 0x126c3a28529048e 0x6be2f98671093e 0x14b43e5831100c1 0x91c1b683bb077a) (w 0x28c00e848b0a56 0x2a410588ad0ec2 0x19c40d7822d0452 0x19cc0ca813f0cf2))) (q (q (w 0x89c07486e30c1a 0x14b2030c5f30c4a 0x6be1de83bf073a 0x28c054820b045d) (w 0x114248845d115a 0xbf43ba86cf0a26 0x162c0e18675035e 0x18411d8249051e)) (q (w 0x18343388673032a 0x4fc31286790be6 0x18611380e90dc6 0x234446584a90501) (w 0x1834051c673032a 0x1834051862481d3 0x140a051c63b0be6 0x15a40b181310b8e)))) (q (q (q (w 0x10d41e083430ce6 0xe8c1ca83e3032e 0x11a41f8836d0742 0x19b4338841b106e) (w 0x8fc2c5823b085a 0x1834312863b0146 0x16aa051c0610be6 0x2a404780f9021a)) (q (w 0x99c46440f9808a 0x91e1358876844f 0x7041d780650759 0x10d424886fd0686) (w 0x6dc1f185050a06 0xfe415781630362 0xdb4177832b07e2 0xf041238447106e))) (q (q (w 0x106c33887290822 0x20da032c673032a 0xf04123816307e2 0x91c463840c848f) (w 0x794114849f0a02 0x18433981950836 0x1462134c5f30c4a 0x194123850508ba)) (q (w 0x19cc0ca82690e52 0x18433680a30c1a 0x183421686250be6 0x154027845284d3) (w 0x5c404481f4809f 0x91c1fc8729081a 0x20dc234867305de 0x8ec2f986250836))))) (q (q (q (q (w 0x156051806104d2 0x7442a4889b07f5 0x3e607c81bd0386 0xffc1fe82bf07c1) (w 0x1920d1c19f0346 0x19621681e50416 0x8bc07c84990421 0x65422e866d00ca)) (q (w 0x15428284910ce6 0x18433a860d085a 0x17cc05182690476 0x2bc22940f98c4a) (w 0x11e425282510162 0xe942d540af82ca 0x90c2c58419017a 0x3e40be817b015e))) (q (q (w 0x6740d88065045e 0x14140ca83f908ba 0x11a402a867305de 0x1934216841b106e) (w 0x183431285d10cde 0x19b403084370be6 0x9a411d80a304fe 0x11a41cf858a80ab)) (q (w 0x3a4032c23b047e 0x1834312842d0c76 0x28e02a80610be6 0x1f422584270119) (w 0xd3c07a82ed05d6 0x4e40d783bb0a5a 0x8ec11f858b073e 0x1c541dd407d8ce2)))) (q (q (q (w 0x1c542968806815f 0x11cc41b846907ee 0x19c410f8221044e 0x28c02a80610836) (w 0x1860bb83dc80ab 0x15630680550859 0xd62051c6d50379 0x2f438c8371017a)) (q (w 0xac20283ec8163 0x12a4299819507e6 0xae12081cf050a 0x8a203cc07903cd) (w 0x53431240e9832a 0x1d6431d86790cda 0x20ea07ac66d0c76 0x12a414340f9884e))) (q (q (w 0x5ee35c8512829b 0x1dfc117417d87fa 0xc8c3ad41f58152 0xecc03a82c107ea) (w 0x8b420083ff1082 0x126c3a286fd0452 0x12bc258805300b2 0xc1c142875f0952)) (q (w 0x8ec33a8659039e 0x6542e8866f0c9a 0x19b433986250be6 0xaf4368420b8c76) (w 0x19d432c81cf060e 0x18ec33685f30416 0x18ec336875901ea 0x82e02d86d881eb))))))))) (q (q (q (q (q (q (q (q (w 0x1fca108c37906b1 0x112421283f11116 0x1d9a113c3890f36 0x4f42a4424385a2) (w 0x2a4022804d0212 0x91e12085fd0ebe 0x91e12388b50bf9 0xc44128c52d0775)) (q (w 0x1964466824684d3 0x19ac33a85f3039e 0x18ec312867901ea 0xef412283be848f) (w 0x14b41c283ba848b 0x4f41228311107e 0x101c0f342458a92 0x2ac3d9822b00e6))) (q (q (w 0xe0c2a4813d0b56 0xbf415f830b077a 0xff41b6832505be 0x1d143b9843b0eea) (w 0x12bc235849b0a56 0x19343ff84a90956 0xea402a82090cde 0xfcc32c83550482)) (q (w 0x18ec07a82470ce6 0x1ce33a86790c4a 0x17ca0f3c2690779 0x19d431d8073039e) (w 0x91e45c822c80e7 0x16aa134c3130e29 0x11402d849b048e 0x91e142875f0952)))) (q (q (q (w 0x1f42d5805b110d 0x19cc0ca8659048e 0x3d431d86250be6 0x17ca03ec66b00e6) (w 0x1f431d824791a2 0x13412285aa80fb 0x89a122c67100b6 0x122c11d80650ed2)) (q (w 0x196412286dd0ebe 0x18942f98673032a 0x1f403980f50c76 0x16aa032c63b048e) (w 0x79c45f40738982 0x18ea03ec10f0ce2 0x1f407a41e7917a 0x6ba03ec0650c76))) (q (q (w 0x15242c58399107e 0x1f42b4812d0246 0x18ec08780f50ce2 0x1340de406580ca) (w 0x3d636383b280fb 0x8d411c81a704f9 0x3fc36a81c0844f 0xebc19e86c4848b)) (q (w 0xce417142478f6e 0xbe2123c247066a 0x11d4397827b90fa 0x1cea15ec4eb09c2) (w 0xaf41d98339066e 0x151c1838550857b 0x10bc30c42df9052 0xb8e217855e85c3))))) (q (q (q (q (w 0x25a191c4f70b41 0x16c07f40978d7a 0x2202193c095064b 0x106c0cb4335801e) (w 0xe0e22c83fc86b3 0x1d7a1c2c5230465 0x1f521ccc1cd009a 0x1342a1439d839e)) (q (w 0x139c42043a18c72 0x93c35243a3873a 0xd406f43e18b2a 0x210437f86d0806b) (w 0xfde23a87d287eb 0x1622123c0bd048d 0x230a1fcc65b0166 0x2406f440582be))) (q (q (w 0x1b441f04407800e 0x7a443d43e18506 0x444484419801e 0xa4c3cc444f8016) (w 0x6040af44518522 0x198c1f9866488a7 0x2c00884ee88f3 0x9bc2864499801e)) (q (w 0x44276426f84e2 0x1f8224fc00f0016 0x69419a44a1832a 0x130605580fc894b) (w 0x230a1fbc3f709b5 0x218a008c51d0022 0x1f4a26dc26b04ce 0x16da277c3730e06)))) (q (q (q (w 0x1b74331450d90ea 0x65434e45198c46 0xfdc3fa45238c62 0x188c02d85a287ef) (w 0x17f612a885e8b8f 0x18962ba81310c89 0x19be08f811b0ac5 0x127a08fc11f1085)) (q (w 0x109c223449f8d2a 0x7660ec889a884f 0x1e7a227c54d089d 0x16522a6c5671022) (w 0x19e2362c6a506fe 0x16aa363c5790692 0x19a2365c5491156 0x4942ca46d588f2))) (q (q (w 0x30c11b46e38aea 0x19a423c843e8dcf 0x1c0e054879e8ddf 0x135607e84d5108d) (w 0x136c38cc51d0e51 0x106c23487a704ce 0x136e00e878884cf 0x1cee31a80bd0d09)) (q (w 0x3d20a0c1410f71 0x219207ac05b060e 0x20ea007c00f0016 0x1df42dc453d8a7a) (w 0x1ecc35b858c8eb3 0x1b9637281bc8eb7 0x19d224cc5910931 0x1be23b3c5750692)))))) (q (q (q (q (q (w 0x1743f146f987e6 0xd0604f83408eff 0x25a3c2c8850aa5 0x98c13740978412) (w 0x1e1e09a878684df 0x1ad2040c08110c1 0xf2403b4397872e 0x7ce0f9887e80ef)) (q (w 0x1eea0b0c1610345 0x10841cb41a3826e 0x45608a84ee872f 0x56a277c42b08e5) (w 0xb6a35ac09f013a 0x1d44190832b0552 0xb3615882cc85b7 0x120a190c1a50335))) (q (q (w 0x76216bc2d70986 0xc2c36741d984aa 0xefc3b580188f1b 0x1dae1b883ae8033) (w 0x1e32020c3f10081 0x40bf478d83a2 0x55423b83c30906 0xf1c1e581628003)) (q (w 0x67c0fc81830002 0x1b74250822d0382 0x1c343b4848d032a 0x55605e846d08e2) (w 0x16a20c1c6df0b69 0x1c24423419f8a9a 0x220c2d643c39082 0x13436e43c7911a)))) (q (q (q (w 0x16c0aa820a88ef 0x19bc08f85a48943 0x19be09785428a9b 0x20b236fc135096d) (w 0x98420c4709860e 0x66420c4793846e 0x7b40ad41998f26 0xa1211ac237046a)) (q (w 0x19bc2b144198912 0x18f442d86388913 0x343f4466f8c86 0x8d64188235007a) (w 0x104e04280870825 0x4ce09981310a69 0x1f923c9c4b10505 0xd923cdc0db03da))) (q (q (w 0x3741b4436585b2 0x73c37942d985b2 0xd9401d46f38da2 0x1ece0e783fc86cb) (w 0xfea3dbc17907b9 0x1343c64097812e 0x1e3606c824c87f7 0x15c23dcc1270a69)) (q (w 0xc6c01d47d38246 0x4b429b403b8552 0x1ee42ab45378246 0x154409685748f73) (w 0x1f863e5810c8fab 0x88a3f1c24f0ee5 0x1812111c17502de 0x1d2630b85810e92))))) (q (q (q (q (w 0x19cc33a87e30cf1 0x17dc30247e58b16 0x14dc3dc45f78a7e 0x158409185828a6f) (w 0x160425186188f73 0x8b2251c61d0c2e 0x65426647638ec6 0xfcc42847e985a2)) (q (w 0x18f432186390c92 0x1dca3f9c6450b0a 0x48c2c940eb81d6 0x4442d247f58ae6) (w 0x155a403c5850ac6 0x4642b848118232 0x2cc12485149053 0x3ac3ba484385a2))) (q (q (w 0x139427187450a56 0x228c04986b281d7 0x15b4096854a90b7 0x4c42ec41338266) (w 0x12a4235820a8a97 0x1bb43fe485f802e 0x46429a46ed8456 0x219618983be90c3)) (q (w 0x1c463b98711108d 0x11b4058c70d0161 0x20f641e85b690e3 0x204243ac05b002d) (w 0x13400948118226 0x21ee1f982428027 0x21fe32d83070d01 0xe62440c2d10f59)))) (q (q (q (w 0x8fc28a4883847e 0x22842d748858166 0x1422a6c54d0c7e 0x73c14040518546) (w 0x222e1f18714910f 0x122609984890c7d 0x1912432c14710c9 0xc1c31246d78dae)) (q (w 0x1564091857a8c4b 0x227a403c8071022 0x1b8429347058e0a 0x156e3c3855a8dc3) (w 0x1b423aac7550ee5 0x1c143b940f181e2 0x15d404983248e0b 0x6f2049c6190b6e))) (q (q (w 0x4f41df48119012 0x1194256488d8626 0x12b63e9859088cb 0x1c623e9c8450b69) (w 0xe4437471990c6 0x25c2d040398596 0xa401040978d7a 0x65c20f80108053)) (q (w 0x107e05985148023 0x196428ac42f0c15 0x211616886168d7b 0x223e07d86b7111d) (w 0x1a7a448c04b01fd 0x11d444848a187ce 0xf7c25a82809147 0x12fa140c1cf086a))))))) (q (q (q (q (q (q (w 0x1ff21a5c34b069a 0x12a43ff434d8d62 0xf7c26844b588d6 0x16c17246b1886a) (w 0x1a8c2bb88ab839e 0x22d633b85b90cce 0x16e445a81190aed 0x86c32345b9802e)) (q (w 0x10b430d85b9116b 0xbe43c286008b73 0x75c14384a90e5e 0x199c35180630616) (w 0x10b430d821b0c8e 0x22341a082b680c7 0x4b403142b7827a 0x16e415882b70aa6))) (q (q (w 0x186c2bb821b0c8e 0x1edc0df4063885a 0x13425486c102ee 0x10a20bbc12d0e96) (w 0x4f444683bb0e2a 0x18040e781770aa6 0x86c323857700c6 0x10b430d86a30d2e)) (q (w 0xa02031c6670b72 0x1a9c2cb8647049e 0xbf438a80bb0436 0xefc1dd83330c02) (w 0x186c3518697027a 0x5de1f185b9085a 0x75c268812d0aed 0x5dc45a88690aa6)))) (q (q (q (w 0x186c351806307be 0x228417b4063885a 0x5de3338785037a 0x1cbc3a283ff002e) (w 0xa1c25484af0d82 0x154c43481d7025a 0x86c32385770d46 0x1caa140c42d0c36)) (q (w 0x13a4127827902f2 0x1740e786a70246 0x18042978597008a 0xd0418882070216) (w 0x86c3238281027a 0x1a5c031852d0aee 0x16e4351842d0c36 0x8b40ca869e80c7))) (q (q (w 0x180444f84a90936 0x35409186330e7e 0x1e1c3ca85970152 0x27c04e84e90d46) (w 0x16e4216861b0aee 0x1d140bb83fe8503 0x12a425786c10e5e 0xa1c2a981d710d2)) (q (w 0x154c09686a303ae 0x5c03185770502 0x18e216861b116a 0x186c10d81cf0c8d) (w 0x18c4254177885a 0x22d430d42818cee 0x28c07f42b7885a 0x282024c0490147))))) (q (q (q (q (w 0x15da188c007001a 0xacc15b43338262 0x1b4423280a48567 0x1a3415983b28853) (w 0x1804351817700c6 0x5dc183866682ef 0xa0435180630d1a 0x18c34682b70666)) (q (w 0xeec44680ba80c7 0xa06127889e82ef 0xd5a159c0d906d1 0x1fc11c42b786e2) (w 0x1104113407f83da 0x4642bc407180e2 0xcce0df801683db 0x1fea0fbc82303ed))) (q (q (w 0x20fc1de44418712 0x4641934465827a 0xe7c0a183ba89d3 0x4f444680ae8aa7) (w 0x15de45184ce815f 0x165e1cf81390775 0x16e605e87d10db1 0x132c1dc82fd05ed)) (q (w 0x3f426a847106da 0x3540cc44d585a2 0x1d6c44786268333 0x186e08c885a8c03) (w 0xffa268c1cf09a1 0x4643cf463383ae 0x199e13087f68c8f 0x97c14181130b11)))) (q (q (q (w 0xcf407d46778476 0x1a0c215866a867b 0x1a3609085688d07 0x121234bc21b00a9) (w 0x43c34b85fd043e 0x1214460863a890b 0x81c29681768d2f 0x1a5c2c5810f0ce2)) (q (w 0x22c4242863b00e6 0x162a039c4850c76 0x1b9c2d544858d1a 0x129409081170b16) (w 0x1524338821f0ad2 0x63410d805500e6 0x1212346c10f051e 0x86c02a868d04ae))) (q (q (w 0x15240f380730a92 0x10bc30b407380e6 0x83c3a641e78ce6 0x19e41308836890b) (w 0x5f4346c3f107e6 0x63c21a847307be 0x12143a1417d80e6 0x1834039865900b6)) (q (w 0x66c3df87e0890b 0x152434685ea8d2f 0x4f433a81e70d2e 0x10b411b8659049a) (w 0x19e22f5c0550c1a 0x1dd41b683f10fbe 0x19641838841073a 0x10b4039867503ce)))))) (q (q (q (q (q (w 0x17ac34bc66d0c1a 0x1cc35c84eb0a26 0x1a5a2f5c4850b56 0x12c437e84af0e8a) (w 0x1a5e039823b050a 0xef4297836d0fc9 0xc2c2a4813d035e 0x1a7e33a867105fa)) (q (w 0x19e43ef85170e6d 0x10043ba83f107be 0x19d40f3869f07fe 0x14ac3a286970cb2) (w 0x8ec14284ab095e 0x1834216867100e6 0x5f2200c4850b56 0xe6c41d852d02e2))) (q (q (w 0x19d433884690836 0x93c1bc870482fb 0x79c0be871f0a2f 0x183421680730cea) (w 0x36440b80c30b16 0x16ac02a84010bd6 0xf0c32c417d890a 0xdcc039867503ce)) (q (w 0x162c40b817d0cda 0x17ac05480c301b2 0x15424285ab0802 0x19e4222847282fb) (w 0xf0e1f883f30d1a 0xf720bec17d002d 0xfa417d83c10562 0x11c40bc87690996)))) (q (q (q (w 0x25c19286f508da 0xc1c24383fe87bb 0x1116110863a8803 0xf0c200448582fa) (w 0xc2c436440180e6 0xc9438f854908e2 0x1c2c04b82670f46 0x1004336852d06a2)) (q (w 0x18ec33880730cea 0x19641a180f702fa 0x5c02a860d085a 0x16c16883dc84cf) (w 0x205c33a83c30cb2 0x15400b807304ce 0x1834216848501ee 0xc1c1dc866c84cf))) (q (q (w 0x10e41ff836d05fa 0x11b4238852b0e8a 0x19d41e18659064a 0x1c7c20a809700e6) (w 0x12141338737086a 0x1834216801701ee 0x20c4335426780aa 0x6f417b819105a2)) (q (w 0x1424248872f07bb 0x13418583ff0a26 0xf0c12a81d90a92 0x19d432c848508e6) (w 0x87c00b82670b56 0x18ec02a860d085a 0x1341ee426782fa 0x11ca200c01707bb))))) (q (q (q (q (w 0x2312129c25304aa 0x94c200854903b2 0x1b2c18583dc84ab 0x22da1eec0730a92) (w 0xf7603983dd03b2 0x16c17982550b55 0x8dc0c881bd07da 0x5c1e183dd0152)) (q (w 0x1964129821f08e6 0x124423a872f0a66 0xf0c1fe85130a12 0x99c1ef83e50cea) (w 0x18ec02a860d085a 0x11120bec67302fa 0x5f400b8675039e 0xdb41bf81b884ab))) (q (q (w 0x25c3368659112e 0x17f42d5858b028e 0x152412981d90282 0x1540e781d10c76) (w 0x5f4306842d00e6 0x11cc33a801704aa 0x80c1c2417d84aa 0x10b40be81eb02e2)) (q (w 0x17e202ac60d00aa 0x5f60e786d100b6 0x7da0dcc30f0761 0x6960d281b1106e) (w 0x3e20f5c37306b5 0x21c18f40f982e2 0x1520fbc32b06c2 0x10bc02a42538856)))) (q (q (q (w 0xd141a384be84ab 0xa3c0c684a484cf 0xd861a483b28657 0x147a0f5c0b303d5) (w 0x98424f43c38226 0x10ac33a43dd84ba 0x1a841bc859287db 0x6ee0e781ba8803)) (q (w 0xa4c14b83e90ca5 0x10e622c839c885b 0x3406d853b0ea1 0x10e621c889e888b) (w 0x12f222cc1390589 0x21401a44858602 0x2160ff832a806b 0x18a0ffc4971021))) (q (q (w 0x73c3ba432b8856 0x12fe215863a890f 0x2ec103814304a1 0x1b40d4819a84a3) (w 0x14ee1cd86668a3f 0x19222f5c7670d15 0x18fa2fcc6a5039e 0x216434545fd901e)) (q (w 0xfd433a42df85be 0xcde19b82f88c1b 0xcaa333c3d11165 0xcf42924197832e) (w 0x2b6383846b015a 0x12ac295843f107a 0xf8219ec3790952 0x80c1134525886e)))))))) (q (q (q (q (q (q (q (w 0x180405481ef0596 0x1494254846b0f3e 0x155c2c2857b012a 0xcac21788070b02) (w 0xcf221bc43706aa 0x12a405685a5049e 0x190c1f98644867b 0x18061bc843f0a4b)) (q (w 0x105432185cb0c89 0xe406f80870822 0x92430f81ef0596 0x2b429486010476) (w 0xcf41b386070b4a 0xcac21780e106f2 0x128431c40ad86aa 0x55407e40df802e))) (q (q (w 0x10bc06f4155817a 0x230a06fc6430856 0x21bc06381911056 0x92619581ef0596) (w 0x96e1c2825b103d 0x141423a87030ac5 0x96c12f82cb0492 0x37c30f81ef043a)) (q (w 0x181c2d285250c86 0xd54195842f0b0a 0x3ec2db40df815a 0x92625984750da2) (w 0x6441f5885d0cc9 0x7bc46183c110de 0xcac16580c706aa 0x16d435986d084b7)))) (q (q (q (w 0x924282825b0d3a 0x57c0c08789011e 0x2a406388c3002e 0xd5412f82cb0072) (w 0x5a063c32b03de 0x37c05680c7086e 0x2b40b588ce815b 0x31e18582f8815b)) (q (w 0x11ac124c4a90da1 0x168404b880c84b7 0x10bc00b8619085e 0x10bc27b8016867b) (w 0xcf621785a1067a 0xf5404186c90021 0x1e5c3d088c30bc2 0x46195887903de))) (q (q (w 0xcd60c587570669 0xd5405680110679 0x1b4400b401181be 0x188c4558560815b) (w 0x4431880170b46 0x106c29e401181be 0xcf600f84da81bf 0xfae03f81a70101)) (q (w 0x69c19a886308fd 0x80c0c581ef0f1e 0x21bc040815a866b 0x1fc1f5819a8103) (w 0xcd4165407f801a 0x104a0adc1ef042e 0x1fc10b815b07b6 0xf6c10b407f83de))))) (q (q (q (q (w 0x1dc42d4419b83de 0x196c31c86690b12 0x32c06a80dd04c2 0x1f640ac88670072) (w 0x62c0ad807f0436 0x10543d08317042e 0x66c207820507aa 0x12a433b40cb83de)) (q (w 0x16a408980fb08d6 0x89c05486390b12 0x5c413081ef04be 0x10120acc08f0436) (w 0x56406a80d9013e 0x5c4130825f044e 0x56603f81ef0436 0x80c0ac821d0cc1))) (q (q (w 0x1aec32341598196 0x159c32c81cf0232 0x5c33286390b52 0xe40548081013e) (w 0x86c06581590596 0x566006879a8197 0x10320c5c1230af1 0xaa41cb419b8836)) (q (w 0xcd605f86de840b 0x210a040c0390101 0x6b40d2439786f2 0x8d606a8234834b) (w 0x218a0bbc13502ed 0x20da1f5c26104ba 0xfac157844705de 0xf9620d83e507c6)))) (q (q (q (w 0xeea1f5c3eb088d 0x2cc2c74405828a 0x103e27f85a2881b 0x1be2209c04d0aa1) (w 0xd243de4437860e 0x90443886da88ff 0x1a14250863489b7 0x128633485bb0d42)) (q (w 0x18d435082d10b71 0x13de33485bb0d0a 0x1b9224ac4950d09 0x1f7a27fc809092e) (w 0x16ba0dac469036a 0x16c3324525914e 0x93c31a453d8b6e 0x21222dcc73d0b06))) (q (q (w 0x4d41a044238846 0x35c06985c88bc3 0x19410d80548c03 0x191e0e7801680cb) (w 0xeb61d786250759 0x189632283070c71 0x1f5a33bc3070c61 0x1a361d783b30606)) (q (w 0x94234bc0cf09e9 0x2172128c1af0626 0xb14198469f8322 0xd9a198c39f0aa6) (w 0x154e2d2857b100e 0xc6427884851059 0x22041ab81570676 0x154c1c585ad05a2)))))) (q (q (q (q (q (w 0x12cc39787070a66 0x10542e585310a52 0xf8c39b84350b76 0x100c2d885a70572) (w 0x121610d85b506da 0xc5c05481ef00e1 0x1e9414587110b46 0x15ec16883f3049e)) (q (w 0x1c5405d85ad0b76 0x16941b685b30f06 0xd4424240718436 0x1c742d485b500e2) (w 0x152038c5b70b56 0x8c166428b8656 0x22ec03480c707be 0xc2c3a284610996))) (q (q (w 0x164438a402383ae 0x86c38e4069873e 0xb36445873683af 0x1920c7c41b031d) (w 0x80c38c44858856 0x162411f86388a53 0x1a8e0ca86628aa7 0x18ca353c1db0a7d)) (q (w 0x21d426a46338616 0x19ac03986730a5a 0x135644a87590656 0xb240b382130041) (w 0x4f408283150586 0x66429683b90776 0x14ec0b9816b09aa 0x85411b80a90f92)))) (q (q (q (w 0x98422481ab0466 0x1e9c29d84250882 0x84e0e783fe8043 0x8da161c2d10725) (w 0xd5c05484090d3e 0x12a43838533108e 0x19cc2f986d105a2 0xcac039863b0cea)) (q (w 0x86c44a836d04c2 0xe2434180630042 0x6ac41b40218042 0x86130802110de) (w 0x19142a1849710e5 0x6cc0d4886e8357 0x6ce11f86a88353 0x1bf40dc80e300cd))) (q (q (w 0x14a2071c30f08c6 0x63e234818f07a2 0x6e611f87650785 0x155c2b6812b0ac5) (w 0xc3e091858e8593 0x63a1c9c0bb0ef5 0x22743dd418f836a 0x2f41ae43c3818a)) (q (w 0xc86190851e87a3 0xf5433887970655 0x103c2da432b879e 0x111c3d382728813) (w 0x21c041815a84e7 0x20e0f787a11186 0x19042d981130b21 0x8ec01c85b8810f))))) (q (q (q (q (w 0x1b4437f884e8227 0x10961048254881f 0x1106185804d105d 0xd3435b820d0dd9) (w 0x4e442a420d8482 0x9601280468893 0x14b2023c13f0499 0x224226ac3bb0f46)) (q (w 0xe241b4451f822e 0x7e40e580008a53 0x123411786dd0382 0x1c3c23684710e1a) (w 0x12080c1950202 0x40424180b9016a 0x9140e581c702fe 0x1612002c1950146))) (q (q (w 0x125c36e40b58166 0xb340c740b98742 0x71e1cf83ba8203 0x156a0e5c2e30ad1) (w 0x9320fcc34110aa 0x72a126c0c304c6 0xb2408f810f03f2 0x47e099856d04fe)) (q (w 0x1db2058c0b100c5 0xa2a099c1f70816 0x106c37541cb8436 0x1c841da810083ef) (w 0xa3a0fcc1cb04b2 0x69612c821b034a 0x6940fc825908d1 0xf6c01441f98396)))) (q (q (q (w 0x40c028815f07b2 0x76441880d5020a 0x1e4407687c902d6 0xbf43f8871c8053) (w 0x101c01a802700da 0x6dc1b6828d00a2 0x3b40a58097106e 0x11a4099819b0052)) (q (w 0x7e43c880a902d6 0x7dc11981a5021e 0xd610d82590396 0x15ec045818900ed) (w 0x29405387c50b36 0x119c3a2879f0126 0x1af427584e508ea 0x10d41a183af05c6))) (q (q (w 0xe341c883e50572 0xdb40ce8721006a 0x25c00b883707e2 0x66c20d802901da) (w 0x1e4405484690266 0x8cc0d2810f03f2 0x15412c81cb03ee 0x1540fc87270436)) (q (w 0x106c41d40298436 0xa60e5802904b2 0x18a00cc83f0031 0x45c024403581be) (w 0x9a426a405183a2 0x18a03bc1470a5e 0x1294119409389ba 0xa240c6821b0c2a))))))) (q (q (q (q (q (q (w 0x86c10f8055085e 0xc2c422850e814b 0x182c30783790d4e 0x86c217861d0c32) (w 0x76c41c40a78152 0x29c217821b0c16 0x86c00b8055046e 0x11a053c21f0512)) (q (w 0xa2405280a70462 0x158a023c2890f1a 0x1fcc30f40a5823e 0x147c0258738814f) (w 0x37e10d82528097 0x1562076c8610a71 0x3b6076812d023a 0x1992009c0130b9d))) (q (q (w 0x109430c41038826 0x4762088062820b 0x18a099c41b00c5 0xc6c031414b8842) (w 0x5ae18e806282bf 0x18a0c4c1ef00c5 0x7c4031418d883a 0x6963ef8062833b)) (q (w 0x18a0e5c78900c5 0x177403141ef840a 0x7de402806283e3 0x18a0fcc72900c5) (w 0x20dc031420590de 0x7ce0f980628463 0x8d212cc46900c5 0xec03142358806)))) (q (q (q (w 0xe601c80628077 0x182131c6e100c5 0x1e3c03140618806 0xa2620182da84d3) (w 0x18a145c35900c5 0x1cdc031419b8336 0xb261658062851b 0x18a065c0cb00c5)) (q (w 0x56c03142118422 0x206040806282b7 0x18a03fc07f00c5 0x1c8c03142cb867a) (w 0x1c60388062859b 0x18a0dac1b500c5 0x108c03142db8e32 0x6a60d480628637))) (q (q (w 0x18a18ec4db00c5 0x63c03141138226 0x20e0418062831f 0xcca031c10100c5) (w 0x1b5c31841018d56 0x18e41cb85848667 0x4c408f433d8c86 0xd6618387bc823f)) (q (w 0x185c30c87090c15 0xf6641a855e871b 0x1ea1f2c5f50c0d 0x226a201c2af05da) (w 0x1684303822104ca 0x1eba203c11b0262 0x76a205c3270692 0x9b41478411843e))))) (q (q (q (q (w 0x494303853f0b02 0x104e0878131025e 0x48430380770a7d 0x18441cf85810246) (w 0x104e30a855f0826 0x49430380770c21 0x157c30a85810246 0x226c21381da8837)) (q (w 0x94c0f7441d84da 0x181c098861108ca 0x157c2098615083a 0xcc4223441d8836) (w 0x1844303820704da 0x10742d0811b0232 0x43c30a855f0836 0x10cc22343318826))) (q (q (w 0x4bc308826d080a 0xcc429f84130abe 0x9b42df860684db 0x157a136c3310a7e) (w 0x14fc13685810242 0x4442af426d8662 0x17c430841118b42 0x49426a86108663)) (q (w 0x160408786150abe 0x1602092c58107b2 0x2cc25143318662 0xdb402385e90c0a) (w 0x9b409283870c1e 0x11e2c08331021e 0xbc402382210031 0x49408786150552)))) (q (q (q (w 0x1c4430b40198662 0x1864302860f0166 0xc4c3e387830c16 0x187430a80f30442) (w 0xcc4092836d04da 0x226c11d810f0032 0x16041ec84110b02 0x16041f285810222)) (q (w 0x17402f85c28033 0x43c30a8250808f 0x88413240f38032 0xfec30b4111874a) (w 0x49606186050bd2 0xd3c05d84030c16 0x168430c8351035e 0x1854079853f022e))) (q (q (w 0x64136861d021e 0xb1c0f140f38abe 0xdb405d852b0b96 0xbf43ba83bb0a16) (w 0x70c30e861703c7 0x64087826d077e 0x99630c80f30c2a 0x14fc09681110c0d)) (q (w 0x157c00c861502ee 0x50411086028223 0x46408b86070a7e 0x3cc13281110b42) (w 0x101a079c55f0032 0x181c097853f03b6 0x157c07986110262 0x87c30340f38032)))))) (q (q (q (q (q (w 0x3cc2af86110262 0x3ce10f80f28223 0x181c09682510a7d 0x64087861501e6) (w 0x13d200cc1110abe 0x50c12840f3818a 0x4e407941118c2a 0x1874092807a81e7)) (q (w 0xbb43058619034a 0x14b41a786af05d6 0x4e40d781110a7e 0x7442f4407b8c2a) (w 0x44429f861703c6 0x6bc30c85970c3a 0x94c03d86150272 0x496167836880f7))) (q (q (w 0x184c2f480050c2d 0xad400c86090b82 0x224423884cb018e 0x94c00c8055012e) (w 0x1684088879d0a7e 0x181430c860b00f6 0x25c0258616800b 0x168430c860b0616)) (q (w 0x183c088853f00f6 0x157c00286150d2e 0xbdc04b85768097 0xcb2097c86b059e) (w 0x50612980050266 0x183c0a080110c39 0x141128019025e 0xc2c2d0879d028a)))) (q (q (q (w 0x44429f86190c16 0x4be025807b00aa 0x2ec1da83b70045 0x25c448812f08e2) (w 0x181c30c860b0f3a 0x44429f804b028a 0x1ec2d080190c2a 0x12e034844a8047)) (q (w 0x19ea034c0b50c79 0x10ac039407b881a 0x446098830e816b 0x29408888570c7d) (w 0x113c09384988223 0x12fc0e54127903e 0x7e38d801d003e 0x1c6c41084bf04d1))) (q (q (w 0x7e00f85c9006e 0x4be44f81cf0705 0x19220a0c78b0cb9 0x176a0a2c5b90ef2) (w 0x1dfc2ed41778f0e 0x21540bb844e83b7 0x5d408784ad025a 0xaac0b9816f054e)) (q (w 0x13ba0bbc571055a 0x78e0b7817502e6 0x90411f804b0d35 0xf4c1ea82a70476) (w 0x9960e786948097 0xf541e7819708e5 0x5d40b9816f055a 0x5cc2178472832f))))) (q (q (q (q (w 0x1852136c16f02ea 0x1a4215ac26d0656 0x126c0f2801701d2 0x18b402582850952) (w 0x5cc0f182cd103e 0x12e0b782b502ea 0x207c0258265002d 0x12e0b9817502de)) (q (w 0x15c40bb81191039 0x4660b9816f02ea 0x76a0bbc8291039 0x21c093872d0682) (w 0x5cc0b782a702ea 0x43c0cb82ad0556 0xf0c2ed40878096 0xab415582a70e5a))) (q (q (w 0x207c025810f02ee 0x21c0b9817502de 0x462043c1970446 0x5bc025881f000e) (w 0x88c043817502e6 0xdb4420404b909a 0x86c1368614810f 0x16e430f404b8096)) (q (w 0x1be43244119828a 0x18fc32186450c3e 0x12c15741278b0a 0x5be0258714828b) (w 0x14b20b9c04b0721 0x12c00541758096 0x5de02587ee8017 0xe3a0cbc04b0d5d)))) (q (q (q (w 0x12c29741db8096 0x88e025851c83c7 0x7a2132c04b107d 0x12c0d741e98096) (w 0x9b60258782835f 0x2ba05dc04b0175 0x12c23240af8096 0x6660258198850b)) (q (w 0x3a153c04b0949 0x12c16d400f8096 0x94602582508557 0x212156c04b0725) (w 0x12c26a40858096 0x18e0258062855f 0x100a03bc04b00ed 0x12c07942b58096))) (q (q (w 0x43c03784888097 0x124436e8287008a 0x1a2c28281cf0966 0x5c0d881b702c6) (w 0x184410d88790c7e 0x19b414583c1085e 0x4cc21a832f032e 0x96411883f10d12)) (w 0xdf 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282280554095039643588122443815),(1,3874194599633979097127),(2,1013412182954844214),(5,98967590600839),(7,98967590600871),(8,58034269075629479643529248),(9,5387097863744825712655),(10,18943669321190374361728577888852500514),(11,46),(12,12214255649),(15,7084391984855759577152),(16,1139534413333717165),(17,123707273224246),(18,673463562802440916150704545799),(20,16980123835),(21,20771479611373918284407259527203119136),(22,827043686533867342118183862342),(24,8117288055794293702795),(26,139100838830194),(28,846779546564911218),(29,120960977641586),(32,6936768500368373817357),(35,6715330995445109481526),(36,14508844018487257410486289),(37,123709756268701),(39,122406174417886809864421391),(40,34153888587224431340994577),(42,1491030),(48,127556637737075),(49,139103322177650),(50,1523798),(52,8043645193032022056987),(55,626467785841063300693479915579),(56,1013431422797365278),(57,704545),(59,139103321989265),(60,4317051569790614159411),(61,8265123215508995792923),(62,11142189231282564972561),(63,102816619323506),(64,6936818045460558168178),(65,1017933375104016498),(66,869298094189404320),(67,12987503185538090393632),(73,139102315233394),(75,12215107607),(81,14508844018487257410486286),(82,123158187483160),(83,9298140903433980575808),(86,175929444278304),(87,1139534415279677585),(88,1032479775902164654429017956383),(90,942113),(91,122407096840658888262115334),(92,91280983579205981667024943),(93,123709890822301),(99,12322933991431280402446),(101,102816619053134),(111,1581171),(113,8701433523733667265032464413892622),(116,11585037196439035723823),(117,874044004309795995606527475792),(118,86871082803233),(120,34155733486843122430631968),(122,279803768576604364068803043350),(124,16980082869),(128,11142698190821445124110),(129,79172353777679),(130,1491056),(136,123158188490785),(137,76169078846690581281251389),(138,3579078221848289452046),(140,1135012671697158205),(142,134154512908402),(143,123151812403233),(146,120960977158219),(147,623989486730117557385377087520),(151,34156139369243294849949728),(153,16980549746),(160,15033114702),(162,14228750536),(165,139104664330354),(166,226503757791264),(170,2312459641489936854962547059843086),(171,23757471843),(172,1139531114798833811),(173,842273745968218226),(174,98416089710726),(175,120410819158130),(176,1657522582549143597),(178,14905419600110310195234),(179,95117554827398),(180,99515601338502),(181,120410684416114),(183,139103322218696),(185,139103053766856),(186,15101272268),(187,1139544861982859464),(189,202864257794080),(190,34155069282436737415774239),(191,1324087979945549830),(193,11142671176915900153870),(195,123616834470152191827386402),(196,102816619585650),(197,1134975280180633629),(198,16443416690),(199,139102986633330),(204,9334894775043940933771),(205,139103389237362),(206,100617327632498),(207,86445059002895914815307808),(209,986394431937814670),(210,139104060407922),(212,842273747243212914),(213,911181902666606686537087713327),(215,123709018079389),(217,1292568831142920221),(218,139102986281074),(220,2398342465052081365018),(221,11142342363015744405542),(227,1139534415279685789),(229,842273746773524594),(233,35365286459720864111280180),(235,12953305118),(236,869297544030838929),(237,121510733349021),(238,12886384817),(239,238048629981216),(240,12886352016),(241,139103322112160),(243,1491050),(244,842273747646120104),(245,12765583798203610259485),(246,1134975280180633631),(247,139103322153074),(248,124259646742642),(249,134152969150578),(250,94907429095762128271794218),(251,1139534963089530994),(252,139103388975218),(254,2974049),(255,11142698198520106967082),(256,102816485294234),(258,846779546565165170),(259,123708816728209),(261,86441553765684210439553055),(262,309512515282083773737479692314),(264,1032495794575179479080858001434),(265,13577312604387119996975),(273,98968060395688),(275,76169411027718040785748122),(280,139104060145778),(282,542274563620424977696712343667),(289,109411771653779054783848495),(290,14206428078128464511811598),(291,29319845736439718850330655),(292,1855545173246074912),(293,123617277192009961460531234),(294,1139513520800653469),(296,123705796829329),(297,1491059),(298,1490999),(300,139102986403954),(301,1292595219824762912),(305,842257801975742578),(306,123709286916241),(307,123314123386405015691821122),(308,842273747041992818),(310,123709890977992),(311,1139514620849135674),(313,76473561092630749182853276),(315,1135012671898730652),(316,824250002012627091),(317,827030387648830269847115128846),(320,96718677764131256539545629),(322,1013430876665798801),(324,986372990588502131),(326,139103791939698),(335,15034163405),(336,14499591248083033849922),(338,14295900304),(339,98967926169768),(341,1139509673315336306),(342,1013424278790725789),(343,1013430875390738577),(345,990912328102273183),(346,544757698065646727009542578330),(347,12765709902292852555850),(350,29319661219454985995280398),(353,279807093823638640440621006862),(354,123709823721632),(356,846779546565034098),(357,842273745229897842),(361,14020088509750529499195),(362,7343049349592778218679346689310730),(363,10884056434532260864010),(364,990912328303599755),(367,15033565265),(368,12214730839),(369,12214525976),(370,26296534869538143171977230),(390,111234162421339913628229664),(392,10604437643),(397,1139531664151781490),(398,309519467786282299260091490318),(400,7674615729923577430152),(401,819741997224288271),(402,10551893420373096783894),(403,86441406191725022686732313),(404,119861331779730),(409,864793393506418749),(410,824246153520504977),(411,12322825909438941618190),(414,58034195288653183261827114),(416,824246703410520199),(421,123314123386405014953541657),(422,1292601816894627872),(428,34155733468823776722993184),(432,12986944724889504055321),(433,13577366650333239771216),(434,120960977617035),(435,1441220604597633053),(450,103366643826860),(454,12323244749702583337014),(459,37782879876059936313393181),(460,23878683284360327426474001),(462,111225344855148633803726895),(464,864770297587687439),(465,279807093454708262015361998880),(470,12987372572352468156495),(482,26296350451642499535708185),(483,981871590654828571),(486,120407261962387),(488,12765556771658043711519),(494,1139514622124294256),(496,11807051200046479826976),(501,9335151504415446753448),(502,942192),(506,34155733486838174628306976),(507,309517351944682983435171766286),(508,981870485908709403),(509,37783101309046414865981457),(512,1134992875118633051),(516,460561451168866252799997100046),(517,240186664709775253519741476889),(519,34155733468823776118824992),(524,19647258394225192691089440),(527,27808651491857247890653213),(530,55),(532,279801047644815880327637680148),(534,24294293571),(536,224308023181366),(539,309519165923789306371334471709),(540,279807093454649707523289243680),(544,100949475383917387656323089),(546,14698373267),(548,1013410532143898771),(550,117570471193471488694116358),(552,2914887322415409610766),(553,1022417731935420554),(554,15089733908562725388294),(555,15089887040847405711394),(556,1013430875927601309),(557,3514655),(558,3547451),(559,139104597278924),(560,3481873),(561,3514641),(565,3383583),(567,1022604971449958754996294475818),(570,3547423),(571,91277847339953085911261201),(572,8389501006),(573,215511930159158),(574,222108999925814),(575,240186664709775268365698596889),(576,100062068351030),(578,1523827),(579,111225787599529898595065903),(580,123158188392481),(582,3481903),(584,3547439),(585,14056981996249688064074),(586,1135026961186938955),(587,105562780344367),(589,3383611),(590,2580783),(591,98967590600816),(592,5111707018198229714351141765373984),(595,80273610948675),(601,3547457),(602,10588994084000791658528),(603,824246703410593939),(604,3219811),(605,14647165200672710262850),(606,14942313105852063088706),(607,12885844032),(608,10551803340134145040398),(609,3219787),(611,309519165923762285324668370958),(613,3481935),(614,24181431311148993462222862),(616,4169432579004432769056),(617,1562817794536857632),(620,3514715),(623,711649014735487006),(627,3023201),(628,86441406191734919298015257),(630,80273610948720),(631,98967590600819),(633,27381350499),(635,623987673119901088175481946126),(638,2974017),(639,475416732968334788916393795610),(640,3481963),(643,98967590600810),(646,711647909250457630),(650,12214526030),(651,309519165923762277076183547933),(652,11142671132935435182094),(653,11585118278274758623261),(656,100065692762255),(657,102262097961003),(658,1008893184392421391),(659,102816283836554),(660,1139534415481356442),(661,3416445),(665,3383659),(667,85771571175457),(670,86868935172111),(677,67705232969259177191153689),(678,123158188507169),(681,864776895597092923),(686,12765561280206010277917),(693,981834202628743191),(702,34156139261156903793066016),(703,871610736541905742518072639502),(718,226503757889568),(719,66498742345067554189582476),(734,130567567578587403869487118),(739,837756396002205711),(740,864771402066083904),(745,14315123807345938333762),(748,1008886590141939808),(752,824246153520488583),(753,194068164870176),(755,1135006073687965820),(757,15033303129),(758,309514329630138468605683433504),(763,30908242657111673064529238687224348704),(764,1135012667535532079),(765,1441220604597805088),(766,8265006121920630620221),(767,1441187618846318624),(768,8080538682834816122944),(774,29319845713917323069743136),(781,2398346975798534291481),(786,105559626489920),(793,13577312604387052888081),(803,7583834161),(816,98967590600782),(819,1013428677642551441),(823,12766128789284396204058),(827,837722862441324602),(835,1008905284121591904),(838,8276094665860160089353458796740640),(849,42884913291307),(854,12322934001327489499206),(856,73752444498882964903821344),(858,824252750724522122),(859,10551947470165694996502),(860,238048629882912),(861,157784281055264),(863,8264979067335235330075),(864,3383599),(865,12986944725439260139551),(866,1134992875521319005),(867,138546787393625),(870,32644945066126123295170586),(871,309519165923712734181814820878),(872,1441214007527989280),(873,981870488190722141),(874,16912326734),(875,864776897878794299),(876,10551947470165694996494),(877,86441775180659589822799886),(878,11142315338119512449038),(881,85769423953953),(884,102266796662930),(885,139104596893867),(887,1711506403040542780),(888,8154325639884241059904),(889,4169256920475211399182),(891,19647258394216945615552526),(893,80273610948694),(894,3514721),(896,1445708812874547232),(898,309519165923766780676683456544),(899,3383643),(902,3416379),(905,1134987379708313724),(907,29319845722916825407553568),(909,12886392896),(910,12215107614),(911,16912924796),(914,2892079),(915,123157516910679),(917,19647258394225192422604814),(919,3383631),(920,1508759207657734176),(921,29319698112943135964528654),(922,3416411),(925,9298140900131283918875),(928,1013397337870123150),(930,3481969),(931,1135030266030686301),(932,777482566437148365988521435162),(935,34156139382775536758947882),(936,120410617364618),(937,1013412731167154318),(938,13392899209596144156732),(939,12550840474),(942,11142315338119445266446),(943,19647258394225192691040270),(944,1013416029702013078),(945,2398346977998295793690),(948,3416427),(949,12987070831177367224352),(951,9664208945),(953,14020088508102268911676),(954,13577366650333239574576),(955,6899902026121131114550),(958,10604142622),(960,7084387452663326171179),(963,87421711687819),(969,235299850911776),(970,1013397337668722827),(972,23879015370781403396653070),(975,10551929440923711389721),(980,1022417731398590602),(981,986391685037965471),(982,13356005721448725102666),(984,29319698112917294823981070),(985,13577312604388730609711),(986,12765709902292852490266),(988,837755296960430113),(991,11544125583),(992,102815746965565),(993,29319698112917294823981078),(997,12215050379),(998,2398346963154150572054),(999,279807092790503867725377699857),(1001,981871585487577118),(1002,79172353925153),(1005,1950085030084952078),(1006,19647258443765338347929626),(1008,819742553691766923),(1009,114852565058373786924490781),(1011,1139516821147566234),(1012,264946674421302480245042307086),(1013,6752224487990373728342),(1014,869297544366383261),(1016,29319845686869884500394006),(1018,85769021038625),(1020,15680241428789941633041),(1022,1441220604597854240),(1023,11806479192865622065184),(1024,842273746773524627),(1025,720663362090942603),(1027,105563720744993),(1028,86871082655759),(1029,13577312602188029493265),(1033,837756402579406875),(1034,12987070831177165439005),(1035,14631223386),(1036,864777994169081871),(1037,986391134678106271),(1038,810742502202261534),(1039,864790096045736000),(1040,7084391984856363483200),(1042,121510666330258),(1043,123152416579671),(1048,986391685037899935),(1049,5866758252255289360518),(1054,86869808095262),(1056,12987016787981905813536),(1059,12765628834750780792858),(1063,12987016787981637378080),(1064,37782916841612276182507549),(1065,309519165923789313519502458912),(1066,824246703410618515),(1071,11843219566322291834911),(1074,1013428676904624273),(1082,5301854223),(1083,15235293356),(1084,15235211436),(1085,896306371543924372040243961903),(1086,10551929462364255281166),(1087,119853277724753),(1088,109412398870107956041179215),(1089,195614173428586314130256011281),(1090,27808651491859996669722653),(1091,1441214007528095791),(1092,837769589873303595),(1094,1013428676904345745),(1097,942158),(1099,279803768724178316658479456278),(1100,12322780866295170981919),(1101,869298093987979409),(1103,11806425149670160719904),(1106,197919140020263),(1108,94907429095759373452927002),(1110,1013416029702013070),(1111,122408351372412926619615298),(1117,13577312602188029632529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8c0a283d703e1 0x8c4177862900de 0x92c141406f84b2 0x58e217864c81e7) (w 0x1f9c31b87c1113d 0xfbc0c881950c42 0x1eb407e86570152 0x1b043b4845b0952)) (q (w 0xa5c149848b091e 0x98410e8222832f 0x182411b82390402 0x1f0437b41b1841e) (w 0x6c63f386370362 0x6c405484510c95 0x64436e8621037e 0xa0d8c197037a))) (q (q (w 0x142407f83fd041e 0x1eb4282853308ea 0x6fc0d8865707e6 0xa6c14b8293032e) (w 0xf420cbc29d0532 0xada0d8c2950526 0x1cc20dbc2950526 0x161c35683070256)) (q (w 0xdb41c483950ca2 0x161a095c2930522 0x7c605480b30e82 0x44c32a87550f59) (w 0xdb41c4838b0cae 0x86c31b82970526 0x44e32981630c12 0x161c0ca823f0fb9)))) (q (q (q (w 0x37406688070c42 0x86c31b80a901ae 0x33632981630c12 0x1514267804d0fb5) (w 0x192c17e826505ea 0x73c14982910772 0x182410d86370caa 0x9a4310819502c6)) (q (w 0x73c0668369007a 0x44c1b2815f0caa 0x58c304821b0c6e 0x1ffa066c6530bde) (w 0x18c1dd8657021e 0x6541f785050966 0x86c31b82970526 0x44e2f781630c12))) (q (q (w 0x169c403805b032d 0x65e29380d9019e 0x44c31080cb0312 0x182410d8637039e) (w 0x33432985ef02c6 0x124c3f140cd8caa 0xe2c32b85870caa 0xa5c149836d0712)) (q (w 0x58c304821b0c6e 0xb640cb41138ca6 0x73c32980cb0312 0x58c304821b0c6e) (w 0x69432b41978bde 0xc3a783f107e6 0xfbc28284910376 0x73c0cb8621032a))))) (q (q (q (q (w 0xa6414d82970526 0x182410d8637053a 0x195432985ef02c6 0x33608980cd02ea) (w 0x195c1f8812b0349 0x18dc14b87ad07d2 0x1da40b186090436 0x33432886ad0992)) (q (w 0x192c32982910526 0x3640ad40cd8caa 0xc1c08f847e8227 0x18dc14982910ca2) (w 0x19540b186090436 0x2a4164412b8aca 0x1364443835d0476 0x1eb428285030966))) (q (q (w 0x21e409580210cae 0x194c32680830bde 0x18dc14a82970526 0x1954066864f0436) (w 0x65e0b186090196 0x1eb41f882310cad 0xa5c1498653085a 0x22642f742018caa)) (q (w 0x193c0d884d70996 0x192c0cb8621019a 0x1932107c2930522 0x193a095c64b0256) (w 0x65c31080cd03e2 0x7c6095820f0b4e 0x78c12882770401 0xbf41858545027a)))) (q (q (q (w 0x135c265850105ea 0x169c09581f106ba 0xa541498291041e 0x65c0b186090436) (w 0x195432580cd0c9e 0x1dbc001880a8257 0x129c3ca81010a8a 0x4e40838855013e)) (q (w 0x18dc14e82990536 0x142426784910436 0x2cc2c380a90e5e 0x6c42d3829506ba) (w 0x11417d84c90e6a 0xa4432a864b0256 0x1884066864f0526 0x2ce0b18609032e))) (q (q (w 0x47c1ac8343031d 0x2cc32881b70cae 0x132439a835706da 0x192c095804505f6) (w 0xa44066864f0caa 0x86c31b82950526 0x1932059c1630c12 0x15b2059c0b30856)) (q (w 0x16bc13f854d05ca 0x17843c385c8819b 0x6943244101866a 0x8c208fc195067a) (w 0x47c1b6841f0476 0xcf4324858505a2 0xa1405c411f832a 0x474105814b0b4a)))))) (q (q (q (q (q (w 0x18fc18b836d01ca 0x7ac337835b03ca 0x11d422e84d9045e 0x1b3428285030922) (w 0xb4408f83f10486 0x19241aa80690b0a 0x2a034c195067a 0x1aec07e40b9843a)) (q (w 0x47602f810c81cb 0x158c2a181170b49 0xcd441940ed81da 0x27405f800d0012) (w 0x2e610c80b8817f 0x6e208bc4cf0afd 0x18c42db80a90a46 0x34c32280db0b2a))) (q (q (w 0x19d2064c0170192 0x86c08240d3885e 0x5ac3a840c98192 0x3261f680c9001a) (w 0x36e2ca81230ae9 0x47e34585eb0759 0x4ae36986e3075d 0x52e1b887010ff9)) (q (w 0x4ae34585eb0255 0x13ac259876f050d 0x1a2c16f867506c2 0x15d408781350272) (w 0x34c30c821b0c8a 0x34e069861910aa 0x5c0b1c5230731 0x89419986650aa2)))) (q (q (q (w 0x165410d86450246 0x1a720cbc0d30aea 0xa0c25486c10eba 0x9e400b804502f2) (w 0x4ac0cb813d0216 0xccc09187930dfa 0x15d410d809d0c8a 0x3240698595044a)) (q (w 0x10ac0ad40c9820a 0x32431880d1013a 0x32633a82e10cea 0x12ea069c0b308a9) (w 0x2cc25e41058166 0x65e05985d28247 0x74a0d8c0b30541 0x2cc05b41b78166))) (q (q (w 0x560598014816f 0xaa0dcc0b3115d 0x2cc027402b8166 0x74e059844c809f) (w 0x99a0f5c0b30695 0x2cc34641f18166 0x40610d81008167 0xe2100c21b0dd1)) (q (w 0x46c2054039846a 0x38e09480e28237 0x18ba094c0f709fd 0x187c31886350e0a) (w 0x1c7c2fb8618841f 0x154217871b03ce 0x16ec140857a8447 0x1cec3cc42358b4a))))) (q (q (q (q (w 0x73403e4243892a 0x98610e85e680fb 0x7b610d81ed0c91 0x244072804f08f9) (w 0x15e42fc846b0f3e 0x179414187cd0952 0x2a410d86490412 0x6240b8825f044e)) (q (w 0x13e11d80170436 0x13e027820304c1 0x1924334817d0d49 0x8140c880170436) (w 0x114c041404f809e 0x72c0ad80d501a2 0x89a048c04f0b76 0x204389825f01aa))) (q (q (w 0x62410d809d013e 0x394089809081cb 0x16ec10c821d0bce 0x4c4347404f809e) (w 0xdc11385790ea6 0x8e40ad87570d6a 0x16ec10d86490312 0x166201bc04f03da)) (q (w 0x16ec01b80c30316 0x86c324804f03da 0x13e2748560806f 0x168a048c08f0ded) (w 0x1022027c623009e 0x8aa072c7d3107a 0x8da017c229005e 0x30c3f68257010a)))) (q (q (q (w 0x44e3c08642810b 0x59437b81a1087d 0x11ac25485fb0496 0x5c607f846d0a56) (w 0x16120bec30b0fd1 0x48629b85430242 0x62e2a0812d0c3d 0x5ca0d0c21b03cd)) (q (w 0x79e0c7828d07c6 0x13842ff84570165 0x11ac0e281c90952 0x25402d83270dee) (w 0xe542c741ed8482 0x21609b80848453 0x3dc27b833b0485 0x177c34981ec8457))) (q (q (w 0x3d604a80f50c62 0x520f6c40f002d 0xd41474237839e 0x1afc33d403584d6) (w 0x54c0a881c08487 0x185c21b86188383 0x95e30586050b02 0x98619c833f0e65)) (q (w 0x10c204dc09b00c9 0x8f40a6818703e2 0x11ac1b784a90506 0x82435b87f10f86) (w 0xff20c3c307017a 0xec211ec3c90796 0x2ca133c2ff06fa 0x48c0b840b383d6))))))) (q (q (q (q (q (q (w 0xce41a283ab03e2 0x26604c80fe8247 0x5c60a881bb0bbd 0x8a20ddc3731109) (w 0xb9c22f41eb8712 0x6ce0d980fc83e3 0x1a3c120885f0505 0x8a6314865d0cf6)) (q (w 0x188a0eac1d5050d 0x874155426b8cee 0x1b4c13cc1b50636 0x9fe032824706da) (w 0x6d42c4831b0555 0xa06123836d06e6 0x9ac13f830700ca 0x82a143c21d10fe))) (q (q (w 0x197433d868b04b6 0xdb412c425b8c52 0x160c275826f0762 0x171c0e781150d72) (w 0x45607b86270c62 0xcda137c27f0d01 0x11c43d880650996 0x2f400b820b00b6)) (q (w 0xc9213fc21d0502 0x53402d846b04c2 0x73c032827f0cb6 0x96c143811504de) (w 0x19208ac21d002e 0x96e240814d885e 0x1bc11d861b0ad9 0x1812137c2430c22)))) (q (q (q (w 0x1cbc1c6427f829a 0x1f0c21784e1067e 0xdb40c783430d86 0x9fc05e8065048e) (w 0x454137825b102e 0x5c29e831c822b 0x12aa123c0f70d4a 0x19a412082830162)) (q (w 0x21fc1358247060e 0x14cc440862e8163 0xec425c84e102ae 0x18c41b8801108f6) (w 0x82407b86350c46 0x9be32385ec84b7 0x61c032887504c1 0x9bc33486990bca))) (q (q (w 0xb20c3c25b048e 0x6c415d82c106c6 0x74c07d402d8986 0xd1c19c8057032e) (w 0xdec016847b022e 0x1bf436183b104ce 0x12cc235872f0e8a 0xa0c25484af0962)) (q (w 0x196c34286810482 0x61c31385d50cfa 0x45410482290162 0x134c3da402d890a) (w 0x1a941a686db05e6 0x1ada058c0bd060e 0x2c4334834d0136 0x2c6240887f04d6))))) (q (q (q (q (w 0x13e40b281610505 0x26205bc5fb016e 0x26c3f8405780ae 0x1d140ea8057016e) (w 0x13ac27284b308ea 0x18c430283710762 0x18ac2e286350c46 0x15c0a5871e80af)) (q (w 0x121440b81150162 0x8343084057805a 0x18a433d82430d1e 0x121408a802d00ae) (w 0x73c0bd8486805b 0x79c1a181ec80af 0x15c00b40998c46 0x121431780990c6a))) (q (q (w 0x15e016863104d6 0x26640981b30b29 0x178a04dc0f7072a 0xdb40ed88410232) (w 0x3dc0ed80988163 0x5cc01d83528133 0xfd404d40b783ce 0x2dc151845f06da)) (q (w 0x26e099801700b6 0x15d204cc0b10131 0x45c181812301ea 0x1d7c0e481df09d6) (w 0x1a4c35285230482 0xb7400b805b0bbe 0x2de35c85bc8163 0x2c405ec307039e)))) (q (q (q (w 0x16c04c803b028a 0x121404d8065002e 0xeba04cc02d00ae 0x13ac08b82670246) (w 0x9043af81c903be 0x177c34986a50a46 0x98444b40b180b6 0x2c602d80b1060e)) (q (w 0x13c40ab846f0b39 0x1a9429182410372 0x2c41b686930d3a 0xae400b805b017a) (w 0x1214032809b0132 0x1c5a04cc02d00ae 0x26e1b683950aa6 0x26c0da82190cc1))) (q (q (w 0x8741a18017039e 0xbc16a409b83ce 0x13c426281fb02ae 0xdec0dc8105036e) (w 0x1bbc21d830d06fa 0x14cc29587450dfa 0x12ac25784b10936 0x90423c82830952)) (q (w 0x197c332809b0cd2 0x15c24280990cc6 0x332016c02d06aa 0x19400b8525039e) (w 0xb601680f70d16 0xbe15e8323002d 0x3dc305848100ca 0x15e0168065085e)))))) (q (q (q (q (q (w 0x51c1dd886504d9 0x1c3405587488133 0x3dc19184c108da 0x157a055c6050b02) (w 0x1864444809700a2 0x2ac30e80770a7e 0x5c032842f000a 0x21fa002c0f70436)) (q (w 0x1202028c3b30ed6 0x182c032802f0436 0x86c002814d0c22 0x34c279400581ee) (w 0xabc1a8826c805f 0xac403040778132 0xef4162831480c3 0x6421780728133))) (q (q (w 0x1610d800500e7 0x7e40cd80890401 0x22401a88768113 0x2261fd853e806b) (w 0xf340d185e9008e 0x2102023c21b0c16 0x11c307837101d6 0x120401a861d04ae)) (q (w 0x182c30886050c32 0x68410d80050b42 0x19fa023c425090a 0x2ae35085930a36) (w 0x5c28688090305 0x41c29081088163 0x86c30b40bd821e 0x39c11640cd829a)))) (q (q (q (w 0x1bf407180671082 0x122c247870d08c6 0x13430c81d10dba 0x4dc2c080171112) (w 0x182c18480cd0c0a 0x64023813b0a7e 0x53430880050b42 0x22400b40478436)) (q (w 0x183a044c21b00ee 0xfcc305808910a2 0x185c06f80350c3a 0x16842c0813f0c32) (w 0x11c21286050046 0x201a002c21b000a 0x201a01ac10f038e 0xd40ba80ed040e))) (q (q (w 0x11e0a18250806b 0x43c403825101d9 0x33612888068113 0x1582030c17900c1) (w 0x54c0b840d38316 0x1bf404381a481c7 0x227c21c84b107e2 0xdb41f883a2810f)) (q (w 0x21c11d82590462 0x39e09c81ae810f 0x13418583e705ed 0x11da075c07d0c66) (w 0x21c2d440f583a2 0x3de2d285af0b6e 0x3ee35080eb0aa9 0x4162aa812d0af1))))) (q (q (q (q (w 0x4562a7812d0ae5 0x45e07f86d90ad5 0x44a091c4c10aad 0x1e1c2c74113800a) (w 0x63a096c4890bb2 0x24a09bc329104a 0xa09dc19d02d6 0xddc1ba8419057e)) (q (w 0x1dcc2438195025e 0x16642c6859307e6 0xc6403c413f839e 0x2ac200855d087a) (w 0x15c30840798cfe 0x109400286070b42 0x6fc03082f880af 0x206415e806480c3))) (q (q (w 0xb431c863f0c4a 0xb600b8057000a 0x16d401580f70b75 0x16c42d285b70b5e) (w 0x121400b802d0b46 0x4042a1402d800a 0x188a02bc12707f6 0x154c3ee40ab8d46)) (q (w 0x1431183f90156 0x125c1d087e88287 0x19a2034c0690202 0x198c0a1802b04f2) (w 0x5160e786230cbe 0x1804086c05d0219 0x7d408e414b8b92 0x3d42a1814b0302)))) (q (q (q (w 0x213c275849108ba 0x190c09d81e70686 0x4ec02b86488277 0x121401686430226) (w 0x181c31c861f002e 0x15e0028625084a 0x181c31c80690c3d 0x190c034c425000a)) (q (w 0x143128017090a 0xd7c01f413b805a 0xaac04986eb0086 0xa7c22f8219042a) (w 0x49c09981e7043a 0x3d42a1810100ba 0x158c1b084eb0922 0x27c04e85c90c02))) (q (q (w 0x4ec31e80570c86 0x187c31c86070c4a 0x12140168425000a 0x185a01fc065002e) (w 0x182c043861d0056 0x121421286050c26 0x3c2021c017007e 0x26c0a2836d0282)) (q (w 0x197c331802b0cd2 0xfc24280050c46 0x1582021c043002e 0x121c28886fd06c2) (w 0x21c18386350c5e 0x209c2b7802a80af 0x15c04383490d8e 0x5c032803f0086)))))))) (q (q (q (q (q (q (q (w 0xfc021840f090a 0x35c086402b802e 0x125c08180b6807f 0x1994002864505be) (w 0x10e015801700ca 0x178405486d70ec5 0x148c01f84ed023a 0x32431880050c8a)) (q (w 0xb4212802b0c32 0x13b201fc043002e 0x6ec2ca85e10f0e 0x1a0434e852305a2) (w 0x143228043007e 0x186433280c90c62 0x5c01684250056 0xdb42f1811e807f))) (q (q (w 0x4cc0f3829f08be 0x121433280050c8a 0x178c40a40438056 0x1b5c2ca80430d4a) (w 0x17ac31880050c8a 0x1c9403e40438056 0x199416f855106c2 0x1a0416881ba80af)) (q (w 0x15c3c385950086 0x13b42ba869d0a46 0x5c032803f013e 0x191431880c90cca) (w 0x1094002802b0c32 0x7ac12c402b805a 0x8ec120823f0d1e 0xb62eb8689002a)))) (q (q (q (w 0x1a1c3ee827100f5 0x1bc10e823b0406 0x109430880050c7e 0xfe3148689032a) (w 0x73c3ff84fd10f5 0x10c01f868e8087 0x1214016867b0d12 0x73c212865d0c52)) (q (w 0xac31f868b002e 0xaa415a402b800a 0x31404c8459077a 0x18ba016c1390716) (w 0x106201fc54101d6 0x6540e7823702a2 0x16d4105867e8087 0x1f74254819508d6))) (q (q (w 0x161202bc1cf113e 0x16942b18113078a 0x48a037c0050c3e 0xee203dc32700b6) (w 0x1c42dd877505fa 0x67c027807b0b6a 0x12a4257846b0e8a 0x46403781cf113e)) (q (w 0x1214032800500c6 0x46203ec02b002e 0x21e002823b04b2 0x1f742378075005d) (w 0x14c02c819501d2 0x38c03d81830b6a 0x1b0424d819f009e 0x73c44f84a908d6))))) (q (q (q (q (w 0xd44136808700de 0x5c032804700fa 0x492017c4850056 0xfec26680a90de2) (w 0x44c321830b0252 0x187c2d286390a86 0x125c1aa802b0752 0x1462029c809000a)) (q (w 0x1b0439780b104f6 0x125c032824908d6 0xbc0298809000a 0xe2c0a44059802e) (w 0x16417e83bf0772 0x166017802b000a 0x159c2a380950091 0x123407540498156))) (q (q (w 0x1ae423884cf0a26 0x12402785410c5e 0x1ae426780c680df 0x1d643e83270a6a) (w 0x1ffc11d825901f5 0x123426584a90506 0x1d4238846b0e8a 0x1d6404804900de)) (q (w 0x1d40c186c10491 0x14c02c835104da 0x1401784971012 0xac00b848500ca) (w 0x18f40aa8642805f 0x1430f85a51032 0x5bc0434053884a 0x15a02cc0050232)))) (q (q (q (w 0x12a4235804f078e 0xd440a18059113e 0x73c032804700fa 0x1214015802f00a6) (w 0x12d408b404f802e 0x15e40481cf00de 0x128402b80e50b51 0x73c032842500c6)) (q (w 0x1214015802f00a6 0x1be00b804f1012 0x16b429c817d0b69 0x1ee40485a30b52) (w 0x1d402b816f0455 0x1bc1a8807b0092 0x14c0e7804f1012 0x5c2428065005e))) (q (q (w 0xccc074402f8056 0x7140e480470002 0x28c12281ff0bfe 0x1a74386848d0952) (w 0x11b4238846b0a46 0x15d4215809509d2 0x1a4c212802b00ca 0x199431880050c8a)) (q (w 0xbc00b853d0b6e 0x223413683ba8003 0x9b4142402f827a 0xbe017834f06a2) (w 0x63417e81cf0d61 0x18c33383bf014e 0x11c00b813d000a 0xac2428001005e)))))) (q (q (q (q (q (w 0x8dc03c86a08093 0x14ac3a280e3027e 0x12bc360849b0e0e 0x29c44f84a90956) (w 0x1641b6816f041e 0xd3c1a88065050a 0x11c00b802f0092 0x40158425000a)) (q (w 0xc2c1114049890a 0x1094002860b0a7e 0xfec324404f8092 0x187c31c85430c86) (w 0xfc3114053800a 0x19c0c88040807f 0xc2c02683990c66 0x10c2a786630a0e))) (q (q (w 0x1cbc3a28461007e 0x227c25484af0d82 0x13c10e821900a6 0x1094031811904ee) (w 0x5c0f084970096 0x1424280010056 0x22241cc40418092 0x14303860b0a7e)) (q (w 0x16400b8049084a 0x4025804106a2 0x9ca027c02b090a 0x15e00281330432) (w 0x64c0c282d702fd 0x22ec012872b05ee 0x15cc185804d0732 0xfc021854f0cc6)))) (q (q (q (w 0x1b04397874508c2 0x14c44f84a9095e 0x16416e804f00ae 0x1041a8817504da) (w 0xd540258017092e 0x40158425000a 0x220a012c049090a 0x182c29f85811112)) (q (w 0x1430386050046 0xb4c07d4041884a 0x1d1401f82130daa 0x1b4425584af0a56) (w 0x1b043978435082a 0xdb405d824907c6 0x4e40d783bb05fa 0x121400b806300a6))) (q (q (w 0x10e024802b0002 0x8dc09f807900c9 0x1d14071803f01f6 0x126c39787070a56) (w 0x12a425584af0d82 0x10c08c8143113e 0x125c212806300a6 0x12140128017000a)) (q (w 0x1a2021c02b0092 0x150c31e86430616 0xaaa025c0050c72 0x6d412c821d0406) (w 0x90411b404f82de 0x188c2e686630cd2 0x22a401f4053884a 0x1cbc3a2809f0302))))) (q (q (q (q (w 0x12bc0b386c10936 0x1b4411d82750952 0x2a406082190b3e 0x2ec15682ed056a) (w 0x10400280bf0272 0x8dc03c813e80af 0x1d14071803f01f6 0x126c39787070a56)) (q (w 0x12a425584af0d82 0x14c02b8119113e 0x5d4032804b009e 0x104021834f06a2) (w 0x12140248025002e 0x40158425000a 0xdb4162804e804b 0xb441cb841f0d4a))) (q (q (w 0x10ac34e8017032a 0xccc2ca868100ca 0x1409e8047005e 0x1864332802b0c62) (w 0xfe0008425004a 0xac016833302c5 0x433280050c8a 0x5c012803f0aa2)) (q (w 0xbf407383328083 0x1a7429187e90732 0x125c08180410d02 0x199401f8551002e) (w 0x401286450c62 0x1534000c02b000a 0xb40254025800a 0x400285630242)))) (q (q (q (w 0x1406680248057 0x3b2012c001021e 0x960128001000a 0xcd408081310259) (w 0xd04052811101c2 0x1401fc489021e 0x1912020c4250032 0xd3c132404381b6)) (q (w 0x1fd2023c0af03c6 0x12a436080e3002a 0x29c3dc81cf110e 0x5c0238119016a) (w 0x1401782510086 0x940208425021e 0x1f5432240158002 0x11e00280d28087))) (q (q (w 0x4c04986cf0bcd 0x412009c15d02ce 0xc4022839f0d9e 0x8ba018c10f1006) (w 0x1140f286dd093a 0x41c08582170152 0xc4009809f0302 0x125c0158115032a)) (q (w 0x8640468485002e 0xbf4152831f043a 0x10c22481af005a 0x940208047000a) (w 0x5408784250032 0x4842b140138002 0x5400980258a6e 0x2ca000c001000a))))))) (q (q (q (q (q (q (w 0x1e1c2a5400584ce 0x43c24480a50682 0x5611280008027 0x2015c25d0001) (w 0x33c000403181ba 0x10e06c80008083 0x2023c0d50001 0x34400040498186)) (q (w 0x13e11980008097 0x2029c2390001 0x97c00040578312 0x1960e5800080b3) (w 0x2033c7770001 0x7dc00040698ea6 0x1d6418800080df 0x203cc8210001))) (q (q (w 0x7a4000407b9002 0x21e102800080fb 0x2046c1f30001 0x89c000409583b2) (w 0x21604280008133 0x204dc5270001 0x9a400040a584c6 0x2ae1598000814f)) (q (w 0x2057c1990001 0x111400040b1870a 0x4600a80108167 0x200ac0cb0001) (w 0x20400040b782b6 0x2ee3d580008103 0x203fc07f0001 0x56400040bf8596)))) (q (q (q (w 0x8601080008183 0x2061c3eb0001 0x20c00040c58352 0xa601480008107) (w 0x2063c24d0001 0xe400040cb9036 0x7e00f80008073 0x2066c3dd0001)) (q (w 0x4c0884001806e 0x1b0439780608027 0x1b4426884a907be 0x46c2b14037839e) (w 0x93c2be40618c4a 0x86c25f40cf839e 0xde183803681a3 0x224c02d842b0cda))) (q (q (w 0xfb400b825301a2 0x16c048821681a7 0x207c330800f039e 0x1f4058823b0056) (w 0x94a007c21b0042 0x92c21d407d81a2 0x61400184fb082e 0x1ecc1828301114a)) (q (w 0x17441f984870de6 0x14c411e86730cf2 0x73c21586b90a26 0x3c104805b00fa) (w 0x5c12980d3043a 0x3e424f40039126 0xfb203ec021019a 0x3e2001c77d0006))))) (q (q (q (q (w 0xae010881d0056 0x28c11d8191009d 0x13e04782150dee 0x138400281c901e5) (w 0xf402940058952 0xa029c75106d6 0x3041444003816a 0xfd2048c0030086)) (q (w 0x19ac336858b06e6 0x24432c86750c76 0xc00b821d015e 0x4d4063409180aa) (w 0xda048c0030122 0x18ec3368549009a 0x5c01bc6590cea 0x1743f040918122))) (q (q (w 0x246215809080bb 0xdc411d80390cd5 0x19cc1f983a30afa 0x19d437d8307039e) (w 0x12fc33686790cb2 0x1bcc25f40398856 0x1ec3f58179008a 0xe400680c9013a)) (q (w 0x47401b40398856 0xc00b8039013e 0xde21582530122 0x12fc336860d0cb1) (w 0x1243a3842b002e 0xc04880370086 0xe621586fa806f 0x1d201bc0b5006d)))) (q (q (q (w 0x227c0de823b0322 0x7a022c4b30922 0x43c08484b70026 0x17e02f81088027) (w 0x20ca01bc0df006d 0x8740574075827a 0x114335407b8006 0xc2c31984c70a26)) (q (w 0x19e42a483f3009a 0x10ac32c86750ce6 0xc048c497097e 0x1e5403d80a3802e) (w 0xc01b82530072 0x12dc04e807480f7 0xc129807b001a 0x4f402f400d806e))) (q (q (w 0x2e4010809080bf 0xdc006825300be 0x37c05a80170006 0x94c1a08038801b) (w 0x12c0238037027a 0x13ba01cc003001a 0x87401080b902d2 0x340258047006e)) (q (w 0x9405182530006 0xc00680490072 0x254110800a8007 0x37c001400b843e) (w 0x23c05480b68007 0x5400b832501fa 0x5400b805b0006 0x18431c400d8006)))))) (q (q (q (q (q (w 0xd9c2c040218c7e 0x30a012c61d0046 0x120415e403786da 0x10bc191860b0c22) (w 0x1c742a6801700aa 0x186411d889e8073 0x18c0ba839b04b2 0x12a40128003002e)) (q (w 0x10bc19180ff08d6 0x5c02a80970e36 0x9638e80730072 0x8600b80210c75) (w 0x4cc10e8037023d 0x84056801500de 0x3423584a909c2 0x3dc2a68003004a))) (q (q (w 0xde2a68003002e 0x1b140278041016d 0x1a4c08f8051000a 0x42ba85eb0d16) (w 0x2b40e084e1006e 0x123423584a90042 0x5402d800d08e2 0x5c012854d0006)) (q (w 0xe74273884e800b 0x16ac1a4883d0b6e 0x142ac85a50b5e 0x5c2a680370002) (w 0x160018025002a 0x3423584a90159 0x3e01a800e8043 0x2842e48031016d)))) (q (q (q (w 0xde01d8264806b 0x6b421f806d06da 0xda01cc0030476 0xa9c190806b076e) (w 0x31400d8039010e 0x60405c821900ca 0x6ac01a8007017e 0x4429587450c7a)) (q (w 0x54006846d08e2 0x41f9807f0c76 0x142d2821d001e 0x19140018025002e) (w 0x3e00280890c86 0x15c05b83110135 0x1041f0401b8006 0x1f400080110d02))) (q (q (w 0xc00b8675043a 0x34010846b0952 0x3c00d80050112 0x22c214400d804a) (w 0x10ec04781b70686 0x14ac03283810772 0x4bc17e82bf0602 0x33c25581810e0a)) (q (w 0x15ec11a84df049e 0x442d680410062 0xac000883d00e2 0x5400b85b7043a) (w 0x224001807f0b6a 0x3c012801b000a 0x1600685ab0ab2 0x17405e80090149))))) (q (q (q (q (w 0xc08884890092 0xc2c161863c8013 0x125c2a183a10156 0x5dc14283f105ce) (w 0x18c1a8817502de 0x190c31c813303de 0x3600b80030c8a 0x10c06586b5016d)) (q (w 0x32a007c00300ae 0x23443c81370dd6 0x15c03781330126 0xdb405540118006) (w 0x4c11d803d10a6 0x10c06580bb001e 0xeb2009c00300ae 0xf041b8888103fa))) (q (q (w 0x400980830c7a 0xc32286430022 0xd2438d8639000a 0x4e2b1863f0c76) (w 0x10c05d82030131 0x1e404c401b80ae 0xf6c032809f0432 0x7c034801b0106)) (q (w 0xc03f8057001a 0x36002871b0026 0x14541718349081d 0x15400482e10e4e) (w 0x2600b800d000a 0xe2429481f10885 0x1872009c0030266 0xc2c0098513090e)))) (q (q (q (w 0x185c0218619008a 0xbc29f804d039a 0x3412a80170c16 0x10c05980bd0012) (w 0x1f3c29f4013800a 0x96414283f10476 0x18c1a8816f02ee 0x64001813303de)) (q (w 0x6e00b8619039e 0x183c00d85170c39 0x185c01185810c32 0x3412a80190c16) (w 0x140048013002e 0x774013806c8013 0x9f415182e902da 0x3bc0a78011074e))) (q (q (w 0x14c055810902be 0x69c01e87bf0066 0x3c06580bb000e 0x2402b80050086) (w 0x4400240078006 0x17f410840118012 0x4ac420858f0cf6 0xf8425584b10dfa)) (q (w 0x2dc05480490e8e 0x400a8057002e 0x2400380110006 0x20a000c005001a) (w 0x11c05381a710f2 0x404f80810f52 0xc00480050106 0x24002803f000e))))))))) (q (q (q (q (w 0xb4101827c8003 0x32c05d8795034e 0xc02b8043001e 0x11c02c8098800f) (w 0x2043d4820310f2 0x15c1ed8065013e 0xc00880070106 0x60008009000a)) (q (w 0x51c03b40058052 0x260eb8000800f 0x5c183811b00a9 0x11c40e887f8801b) (w 0x25c00383250a7e 0x8c2c083f70c1e 0x18641f9800d0c22 0x182c2af861d0c2e))) (q (q (w 0x86c00484250646 0x160008017000a 0x22b43e5801d0149 0x410d80030ec2) (w 0x74444d853e8007 0x12041ff823b0386 0x18640d083f30ee6 0x184430e837f002e)) (q (w 0x14ac10d80850b02 0xebc27284e30e8a 0x15430e834906fe 0x16042af86110052) (w 0x86c0028085084a 0x110429f40078002 0x211c26b800b0996 0x10c033860f06f2)))) (q (w 0xa4001861d0152 0x5c30c86170c16 0x1404284250b02 0x1cc00380010436) (w 0x10436 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1319 82),(R (R Z2884 u55 55) u64 64),(R Z4031 u87 87)⟩,⟨(R u65 Z446 65),(R (R (R Z1628 u28 28) u31 31) u64 64),Z3498,(R Z4129 u120 120)⟩,⟨(R (R Z750 u31 31) u47 47),Z2014,Z3806,(R (R Z750 u31 31) u47 47)⟩,⟨(R u115 Z963 115),Z2348,Z3944,(R u115 Z963 115)⟩⟩,⟨⟨Z139,(R u124 (R u92 Z1438 92) 124),Z2997,Z4051⟩,⟨(R (R Z560 u76 76) u107 107),(R u34 (R Z1729 u2 2) 34),Z3595,(R Z4161 u117 117)⟩,⟨Z788,(R (R Z2114 u97 97) u107 107),Z3857,Z788⟩,⟨(R u18 Z1089 18),Z2374,Z3964,(R u18 Z1089 18)⟩⟩,⟨⟨Z247,Z1504,Z3222,Z4072⟩,⟨Z646,(R u34 Z1813 34),Z3661,Z646⟩,⟨Z817,(R Z2192 u47 47),Z3902,Z817⟩,⟨(R (R Z1155 u31 31) u55 55),Z2488,Z3983,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1535,Z3395,(R Z4107 u103 103)⟩,⟨Z671,(R u34 Z1917 34),Z3758,Z671⟩,⟨(R u18 Z890 18),Z2309,(R Z3924 u76 76),(R u18 Z890 18)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z2671 u51 51) u60 60),(R Z4010 u120 120),(R (R Z1232 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1341,(R u59 Z2926 59),Z4036⟩,⟨(R u65 Z452 65),(R u92 Z1643 92),Z3536,(R Z4136 u117 117)⟩,⟨(R (R Z774 u95 95) u111 111),Z2020,Z3826,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z986 18),Z2358,(R Z3949 u103 103),(R u18 Z986 18)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z1469 u31 31) u61 61),Z3016,Z4056⟩,⟨Z618,(R u98 Z1739 98),Z3614,Z618⟩,⟨Z792,(R u98 Z2145 98),Z3873,Z792⟩,⟨(R u82 Z1108 82),Z2435,(R Z3969 u103 103),(R u82 Z1108 82)⟩⟩,⟨⟨Z308,Z1510,(R (R Z3227 u125 125) u128 128),Z4078⟩,⟨Z651,(R u98 Z1838 98),Z3682,Z651⟩,⟨(R Z824 u76 76),Z2230,(R Z3907 u107 107),(R Z824 u76 76)⟩,⟨Z1187,(R u34 (R u18 Z2557 18) 34),Z3988,Z1187⟩⟩,⟨⟨Z378,Z1540,Z3456,(R Z4113 u103 103)⟩,⟨Z694,(R u98 Z1942 98),Z3763,Z694⟩,⟨(R u82 Z903 82),(R (R Z2326 u111 111) u125 125),(R (R Z3929 u76 76) u107 107),(R u82 Z903 82)⟩,⟨Z1262,(R (R Z2721 u55 55) u61 61),(R Z4017 u87 87),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1362 u28 28) u31 31),(R (R Z2961 u123 123) u125 125),Z4041⟩,⟨Z513,(R u34 (R u1 Z1663 1) 34),Z3543,(R Z4144 u117 117)⟩,⟨Z778,Z2052,Z3831,Z778⟩,⟨Z1023,Z2363,Z3954,Z1023⟩⟩,⟨⟨(R u65 Z221 65),Z1490,(R (R u59 (R Z3042 u51 51) 59) u60 60),(R Z4061 u120 120)⟩,⟨Z626,Z1746,Z3618,Z626⟩,⟨Z796,(R u98 Z2157 98),Z3879,Z796⟩,⟨(R u82 Z1115 82),(R (R Z2459 u47 47) u64 64),Z3973,(R u82 Z1115 82)⟩⟩,⟨⟨Z315,Z1526,Z3319,Z4085⟩,⟨Z656,Z1866,Z3719,Z656⟩,⟨(R u18 (R u1 Z833 1) 18),(R u124 Z2266 124),(R Z3914 u120 120),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1192,(R u98 (R u82 Z2583 82) 98),(R Z3995 u107 107),Z1192⟩⟩,⟨⟨Z405,Z1546,Z3464,(R Z4117 u107 107)⟩,⟨Z719,(R u98 Z1949 98),Z3773,Z719⟩,⟨(R u82 Z910 82),Z2332,(R Z3933 u76 76),(R u82 Z910 82)⟩,⟨Z1277,Z2753,(R (R Z4022 u87 87) u103 103),Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 (R u92 Z1424 92) 124),(R Z2989 u60 60),(R Z4046 u120 120)⟩,⟨Z529,(R u34 Z1714 34),Z3579,Z4151⟩,⟨Z783,Z2065,Z3849,Z783⟩,⟨Z1057,Z2368,Z3960,Z1057⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1499 u95 95) u125 125),(R (R Z3198 u61 61) u64 64),(R Z4067 u103 103)⟩,⟨Z632,Z1799,Z3633,Z632⟩,⟨Z807,(R u59 Z2180 59),Z3897,Z807⟩,⟨Z1126,(R (R Z2482 u111 111) u128 128),Z3978,Z1126⟩⟩,⟨⟨Z319,Z1530,Z3335,(R (R Z4103 u103 103) u107 107)⟩,⟨Z660,Z1887,Z3739,Z660⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2299 u47 47) u61 61),(R Z3919 u76 76),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1222,(R u119 (R u115 Z2632 115) 119),Z4000,Z1222⟩⟩,⟨⟨(R u1 Z426 1),Z1550,Z3489,(R Z4123 u107 107)⟩,⟨Z735,(R (R Z1983 u47 47) u55 55),Z3799,Z735⟩,⟨Z917,Z2339,(R Z3939 u76 76),Z917⟩,⟨(R u18 Z1293 18),(R (R Z2802 u117 117) u120 120),(R Z4026 u87 87),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u92 (R u82 Z1325 82) 92),Z2912,(R Z4033 u87 87)⟩,⟨(R u65 Z447 65),(R (R (R Z1629 u28 28) u31 31) u64 64),Z3500,Z4130⟩,⟨Z751,Z2016,Z3808,Z751⟩,⟨(R u18 Z971 18),Z2351,Z3945,(R u18 Z971 18)⟩⟩,⟨⟨Z141,(R u92 (R Z1441 u76 76) 92),Z2998,(R Z4053 u103 103)⟩,⟨(R (R Z562 u76 76) u107 107),(R u98 Z1735 98),Z3596,(R Z4162 u120 120)⟩,⟨Z789,(R u34 Z2128 34),Z3861,Z789⟩,⟨(R u18 Z1094 18),Z2375,Z3965,(R u18 Z1094 18)⟩⟩,⟨⟨Z276,Z1506,(R (R Z3224 u125 125) u128 128),(R Z4074 u117 117)⟩,⟨Z647,(R u98 Z1826 98),Z3663,Z647⟩,⟨Z818,Z2223,Z3903,Z818⟩,⟨Z1182,(R Z2512 u51 51),Z3984,Z1182⟩⟩,⟨⟨Z353,Z1536,Z3397,(R (R Z4109 u103 103) u117 117)⟩,⟨Z680,(R u98 Z1932 98),Z3759,Z680⟩,⟨(R u18 Z891 18),Z2320,(R Z3925 u76 76),(R u18 Z891 18)⟩,⟨(R (R Z1233 u87 87) u120 120),(R u124 (R u115 Z2681 115) 124),Z4012,(R (R Z1233 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u59 Z1356 59),Z2948,(R Z4038 u103 103)⟩,⟨Z471,(R u92 Z1644 92),Z3538,(R Z4137 u120 120)⟩,⟨(R (R Z775 u95 95) u111 111),Z2021,Z3827,(R (R Z775 u95 95) u111 111)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2359,(R Z3950 u107 107),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1470 u31 31) u61 61),(R u63 (R u59 Z3030 59) 63),Z4057⟩,⟨Z621,(R u98 Z1740 98),Z3615,Z621⟩,⟨Z793,(R u98 Z2148 98),Z3874,Z793⟩,⟨(R u82 Z1109 82),Z2446,(R Z3970 u107 107),(R u82 Z1109 82)⟩⟩,⟨⟨Z309,Z1513,(R Z3229 u128 128),(R Z4079 u103 103)⟩,⟨Z652,(R u98 Z1840 98),Z3684,Z652⟩,⟨(R Z825 u76 76),Z2236,Z3909,(R Z825 u76 76)⟩,⟨Z1189,(R u34 (R u18 Z2560 18) 34),Z3991,Z1189⟩⟩,⟨⟨Z400,Z1541,Z3460,(R Z4114 u107 107)⟩,⟨Z700,(R u98 Z1943 98),Z3764,Z700⟩,⟨(R u82 Z906 82),(R (R Z2328 u111 111) u125 125),(R Z3930 u76 76),(R u82 Z906 82)⟩,⟨Z1268,(R (R Z2722 u55 55) u61 61),(R Z4018 u87 87),Z1268⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u92 Z1369 92),(R (R Z2964 u123 123) u125 125),Z4042⟩,⟨Z518,(R u34 (R u1 Z1666 1) 34),Z3553,(R Z4145 u120 120)⟩,⟨Z780,Z2055,Z3832,Z780⟩,⟨Z1037,Z2364,(R Z3956 u117 117),Z1037⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1495 u95 95) u125 125),(R u124 (R u92 Z3113 92) 124),Z4062⟩,⟨Z628,Z1751,Z3619,Z628⟩,⟨Z797,(R u98 Z2160 98),Z3881,Z797⟩,⟨(R u82 Z1119 82),(R (R Z2460 u47 47) u64 64),Z3974,(R u82 Z1119 82)⟩⟩,⟨⟨Z316,Z1527,Z3325,(R Z4093 u117 117)⟩,⟨Z657,Z1868,Z3733,Z657⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2271 u76 76) u107 107),Z3915,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1197,(R u98 (R u82 Z2586 82) 98),(R Z3996 u107 107),Z1197⟩⟩,⟨⟨(R u1 Z420 1),Z1547,Z3465,(R (R Z4119 u107 107) u117 117)⟩,⟨Z721,Z1962,Z3774,Z721⟩,⟨(R u82 Z912 82),Z2333,(R (R Z3935 u76 76) u117 117),(R u82 Z912 82)⟩,⟨Z1280,Z2755,(R (R Z4023 u87 87) u107 107),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 (R u92 Z1427 92) 124),(R u124 Z2992 124),Z4047⟩,⟨Z531,(R u34 Z1715 34),Z3589,Z4152⟩,⟨Z784,Z2096,Z3852,Z784⟩,⟨(R (R Z1072 u87 87) u117 117),Z2369,Z3961,(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1500,(R (R Z3199 u61 61) u64 64),(R Z4068 u107 107)⟩,⟨Z633,(R u34 Z1801 34),Z3635,Z633⟩,⟨Z811,(R u59 Z2184 59),Z3899,Z811⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2484 u111 111) u128 128),Z3980,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z320,Z1532,Z3337,(R Z4104 u103 103)⟩,⟨Z663,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3741,Z663⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2300 u47 47) u61 61),(R Z3921 u76 76),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1225,(R u119 (R u115 Z2633 115) 119),Z4004,Z1225⟩⟩,⟨⟨(R u65 Z434 65),Z1551,Z3493,Z4124⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1984 u47 47) u55 55),Z3800,(R (R Z747 u31 31) u47 47)⟩,⟨Z922,Z2341,Z3940,Z922⟩,⟨(R u18 Z1297 18),(R (R Z2880 u55 55) u64 64),(R Z4027 u87 87),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 (R u82 Z1329 82) 92),(R u59 Z2914 59),Z4034⟩,⟨(R u65 Z449 65),(R (R Z1630 u31 31) u64 64),Z3505,Z4132⟩,⟨Z752,Z2017,Z3809,Z752⟩,⟨(R u18 Z974 18),Z2356,Z3946,(R u18 Z974 18)⟩⟩,⟨⟨Z146,Z1447,(R u124 Z3003 124),(R Z4054 u107 107)⟩,⟨(R Z588 u28 28),(R u98 Z1736 98),Z3602,(R Z4164 u120 120)⟩,⟨Z790,(R u34 Z2134 34),Z3866,Z790⟩,⟨(R u82 Z1103 82),Z2377,Z3966,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,Z1507,(R (R Z3225 u125 125) u128 128),(R Z4075 u120 120)⟩,⟨Z648,(R u98 Z1836 98),Z3665,Z648⟩,⟨Z819,Z2224,Z3904,Z819⟩,⟨Z1184,(R (R Z2539 u97 97) u117 117),Z3985,Z1184⟩⟩,⟨⟨Z362,Z1538,Z3434,(R (R Z4110 u103 103) u120 120)⟩,⟨Z687,(R u98 Z1936 98),Z3761,Z687⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2323 u111 111) u125 125),(R Z3926 u76 76),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R u124 (R u115 Z2682 115) 124),Z4015,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u59 Z1357 59),(R (R Z2959 u123 123) u125 125),(R Z4039 u107 107)⟩,⟨(R (R Z509 u66 66) u76 76),(R u92 Z1649 92),Z3540,Z4138⟩,⟨(R (R Z776 u95 95) u111 111),Z2028,Z3829,(R (R Z776 u95 95) u111 111)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2361,Z3951,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1471 u31 31) u61 61),(R u63 (R u59 Z3031 59) 63),Z4058⟩,⟨Z622,(R u98 Z1742 98),Z3616,Z622⟩,⟨Z794,(R u98 Z2151 98),Z3875,Z794⟩,⟨(R u82 Z1113 82),(R (R Z2456 u47 47) u64 64),Z3971,(R u82 Z1113 82)⟩⟩,⟨⟨Z310,Z1515,Z3317,(R Z4081 u107 107)⟩,⟨Z653,Z1850,Z3686,Z653⟩,⟨(R Z826 u76 76),Z2241,Z3911,(R Z826 u76 76)⟩,⟨Z1190,(R u34 (R u18 Z2561 18) 34),(R Z3993 u103 103),Z1190⟩⟩,⟨⟨Z402,Z1542,Z3462,(R Z4115 u107 107)⟩,⟨Z701,(R u98 Z1944 98),Z3765,Z701⟩,⟨(R u82 Z907 82),Z2329,(R Z3931 u76 76),(R u82 Z907 82)⟩,⟨Z1273,(R (R Z2724 u55 55) u61 61),(R Z4019 u87 87),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u92 Z1370 92),Z2965,Z4043⟩,⟨Z519,(R u34 (R u1 Z1668 1) 34),Z3560,(R Z4146 u120 120)⟩,⟨Z781,(R (R Z2060 u103 103) u120 120),Z3847,Z781⟩,⟨Z1038,Z2365,(R Z3957 u120 120),Z1038⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1496 u95 95) u125 125),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4064⟩,⟨Z630,Z1764,Z3620,Z630⟩,⟨Z805,(R u59 Z2173 59),(R Z3895 u76 76),Z805⟩,⟨(R u82 Z1120 82),Z2474,(R Z3976 u117 117),(R u82 Z1120 82)⟩⟩,⟨⟨Z317,Z1528,Z3327,(R Z4095 u120 120)⟩,⟨Z658,Z1874,Z3735,Z658⟩,⟨(R u18 (R u1 Z838 1) 18),Z2276,Z3917,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1200,(R u98 (R u82 Z2587 82) 98),Z3997,Z1200⟩⟩,⟨⟨(R u1 Z423 1),Z1548,Z3467,(R (R Z4120 u107 107) u120 120)⟩,⟨Z723,(R (R Z1979 u47 47) u55 55),Z3793,Z723⟩,⟨(R u82 Z914 82),Z2335,(R (R Z3936 u76 76) u120 120),(R u82 Z914 82)⟩,⟨Z1282,Z2756,(R Z4024 u87 87),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 (R u92 Z1429 92) 124),(R u124 Z2994 124),Z4049⟩,⟨Z550,(R u34 Z1716 34),Z3591,(R (R Z4158 u117 117) u120 120)⟩,⟨Z785,Z2109,Z3854,Z785⟩,⟨Z1076,Z2370,Z3962,Z1076⟩⟩,⟨⟨(R u65 Z239 65),Z1501,(R (R Z3200 u61 61) u64 64),Z4069⟩,⟨Z634,(R u34 Z1810 34),Z3639,Z634⟩,⟨Z812,(R u59 Z2186 59),(R Z3900 u87 87),Z812⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2485 u111 111) u128 128),(R Z3981 u87 87),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z328,Z1533,Z3339,(R Z4105 u103 103)⟩,⟨Z664,Z1905,Z3745,Z664⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2302 u47 47) u61 61),(R (R Z3922 u76 76) u87 87),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1230 u87 87) u120 120),(R (R u115 Z2644 115) u123 123),(R Z4008 u117 117),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z1552,Z3495,Z4125⟩,⟨(R (R Z748 u31 31) u47 47),Z2011,Z3801,(R (R Z748 u31 31) u47 47)⟩,⟨Z934,Z2343,Z3942,Z934⟩,⟨(R u18 Z1306 18),(R (R Z2881 u55 55) u64 64),(R (R Z4029 u87 87) u117 117),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1331 82),(R u59 Z2916 59),Z4035⟩,⟨(R u65 Z450 65),(R (R (R Z1631 u28 28) u31 31) u64 64),Z3525,Z4134⟩,⟨(R (R Z773 u95 95) u111 111),Z2019,Z3823,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z983 18),Z2357,Z3947,(R u18 Z983 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1453,(R u124 Z3004 124),Z4055⟩,⟨(R Z590 u28 28),(R u98 Z1737 98),Z3613,Z4166⟩,⟨Z791,(R u34 Z2137 34),Z3868,Z791⟩,⟨(R u82 Z1107 82),Z2381,Z3967,(R u82 Z1107 82)⟩⟩,⟨⟨Z307,Z1509,(R (R Z3226 u125 125) u128 128),Z4076⟩,⟨Z650,(R u98 Z1837 98),Z3680,Z650⟩,⟨Z823,Z2228,(R Z3906 u103 103),Z823⟩,⟨Z1186,(R u34 (R u18 Z2551 18) 34),Z3986,Z1186⟩⟩,⟨⟨Z377,Z1539,Z3439,(R Z4111 u103 103)⟩,⟨Z691,(R u98 Z1937 98),Z3762,Z691⟩,⟨(R u82 Z902 82),(R (R Z2325 u111 111) u125 125),(R (R Z3928 u76 76) u103 103),(R u82 Z902 82)⟩,⟨Z1259,Z2710,Z4016,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u59 Z1361 59),(R (R Z2960 u123 123) u125 125),Z4040⟩,⟨Z512,(R (R Z1656 u95 95) u128 128),Z3542,Z4140⟩,⟨Z777,Z2031,Z3830,Z777⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2362,Z3952,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1473 u31 31) u61 61),(R u63 (R u59 Z3037 59) 63),(R Z4060 u117 117)⟩,⟨Z624,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3617,Z624⟩,⟨Z795,(R u98 Z2154 98),Z3877,Z795⟩,⟨(R u82 Z1114 82),(R (R Z2458 u47 47) u64 64),Z3972,(R u82 Z1114 82)⟩⟩,⟨⟨Z314,Z1516,Z3318,Z4083⟩,⟨Z654,Z1852,Z3688,Z654⟩,⟨(R Z829 u76 76),(R u124 Z2261 124),(R Z3913 u117 117),(R Z829 u76 76)⟩,⟨Z1191,(R u98 (R u82 Z2577 82) 98),(R Z3994 u103 103),Z1191⟩⟩,⟨⟨Z403,Z1545,Z3463,(R Z4116 u107 107)⟩,⟨Z713,(R u98 Z1948 98),Z3767,Z713⟩,⟨(R u82 Z909 82),Z2331,(R Z3932 u76 76),(R u82 Z909 82)⟩,⟨Z1274,(R (R Z2726 u55 55) u61 61),(R Z4020 u87 87),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1393 u95 95) u123 123),Z2971,(R Z4045 u117 117)⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),Z3561,Z4148⟩,⟨Z782,Z2064,Z3848,Z782⟩,⟨Z1044,Z2367,Z3958,Z1044⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1497 u95 95) u125 125),Z3177,Z4065⟩,⟨Z631,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3632,Z631⟩,⟨Z806,(R u59 Z2178 59),Z3896,Z806⟩,⟨(R u82 Z1121 82),Z2476,(R Z3977 u120 120),(R u82 Z1121 82)⟩⟩,⟨⟨Z318,Z1529,Z3328,Z4101⟩,⟨Z659,Z1877,Z3738,Z659⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2297 u47 47) u61 61),(R Z3918 u76 76),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1202,(R u119 (R u115 Z2621 115) 119),Z3999,Z1202⟩⟩,⟨⟨(R u1 Z424 1),Z1549,Z3488,(R Z4121 u107 107)⟩,⟨Z724,(R (R Z1982 u47 47) u55 55),Z3794,Z724⟩,⟨(R u82 (R Z916 u66 66) 82),Z2337,(R Z3937 u76 76),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1285,Z2799,(R Z4025 u87 87),Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 (R u92 Z1433 92) 124),(R u124 Z2995 124),Z4050⟩,⟨Z555,(R u34 Z1720 34),Z3594,(R Z4159 u117 117)⟩,⟨Z787,(R (R Z2112 u97 97) u107 107),Z3856,Z787⟩,⟨(R u18 Z1087 18),Z2371,(R Z3963 u87 87),(R u18 Z1087 18)⟩⟩,⟨⟨Z244,Z1503,(R (R Z3201 u61 61) u64 64),Z4070⟩,⟨Z645,(R u34 Z1811 34),Z3641,Z645⟩,⟨Z813,(R u59 Z2190 59),Z3901,Z813⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2486 u111 111) u128 128),(R Z3982 u87 87),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z331,Z1534,Z3341,(R Z4106 u103 103)⟩,⟨Z666,(R u34 Z1916 34),Z3756,Z666⟩,⟨(R u82 (R u65 Z866 65) 82),Z2307,(R Z3923 u76 76),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2647,(R Z4009 u120 120),(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z1606,Z3496,(R Z4128 u117 117)⟩,⟨(R (R Z749 u31 31) u47 47),Z2013,Z3803,(R (R Z749 u31 31) u47 47)⟩,⟨(R Z941 u51 51),Z2345,(R Z3943 u87 87),(R Z941 u51 51)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z2883 u55 55) u64 64),(R (R Z4030 u87 87) u120 120),(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
