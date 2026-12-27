import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2505101 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 136354072559706) (lf 548875) (lf 548875)) (lf 35737416622121) (lf 118211594469526) (lf 3424567)) (node (lf 792713258540826760) (lf 66524279136309) (lf 123709890863261) (lf 3359091)) (node (lf 120409073868939) (lf 35738222010401) (lf 139104396091597) (lf 105563585773596)) (node (lf 1876149) (lf 15906480269) (lf 136905641238713) (lf 105565330604086))) (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 106114751733905) (lf 136903762043093) (lf 3547567)) (node (lf 14161207443) (lf 864792845495992488) (lf 123709823844512) (lf 3375485)) (node (lf 1288046537603203086) (lf 1679561) (lf 132506990739632) (lf 105563719991326)) (node (lf 3825606697) (lf 63227757764691) (lf 139104060407996) (lf 119859250413626))) (node (node (lf 1812062219) (lf 133602810945683) (lf 990912328639266970) (lf 3359063)) (node (lf 84023517546404981246148614) (lf 35738222026797) (lf 15571108038) (lf 9664225296)) (node (lf 53328528777241) (lf 5436416071) (lf 134156727763122) (lf 12483584058)) (node (lf 6862972516324592599178) (lf 133605361344659) (lf 3227925) (lf 136352327729216))) (node (node (lf 43431850270727) (lf 31339772796951) (lf 53332555702301) (lf 3514795)) (node (lf 50031738724379) (lf 139100905971869) (lf 15906463915) (lf 12885426200)) (node (lf 352291) (lf 13758980235) (lf 139104933028053) (lf 16912769148)) (node (lf 3288719403) (lf 14832836821) (lf 3178789) (lf 16241279054)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 53332287348809) (lf 3391803)) (node (lf 1543675923) (lf 66524279136297) (lf 9298167940976811344076) (lf 3539315)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 925775) (lf 119857237147676)) (node (lf 10846892702916925472774) (lf 5436465167) (lf 136904768684216) (lf 119858981978166))) (node (node (lf 13355786375) (lf 7084346957107568115856) (lf 136904298930389) (lf 3260741)) (node (lf 10182981059645553156114) (lf 1414163272303001626) (lf 1594329250314862626) (lf 3506557)) (node (lf 18144022470681) (lf 1876173) (lf 132506990739632) (lf 119857371365406)) (node (lf 12416524455) (lf 63228026183699) (lf 3227907) (lf 131953878499386))) (node (node (lf 11476770955) (lf 6863008549520194945170) (lf 120410617757850) (lf 3539287)) (node (lf 118209782210711) (lf 33539064438813) (lf 1908841) (lf 123154966773776)) (node (lf 53328528744465) (lf 5436416009) (lf 66528306159701) (lf 14362001443)) (node (lf 7315267629) (lf 1744981) (lf 3424537) (lf 14630469699))) (node (node (lf 25840603750411) (lf 1396146674501730326) (lf 123709890978005) (lf 3342691)) (node (lf 50031738740763) (lf 1581239) (lf 15839346858) (lf 14630469656)) (node (lf 1400995) (lf 5436448843) (lf 9298276040563618513108) (lf 11677491246)) (node (lf 3154468879) (lf 9003002018649834406036) (lf 3326245) (lf 123159664394326)))) (node (node (node (node (lf 89070240874630) (lf 16107044965) (lf 89070240874630) (lf 89070240874630)) (lf 91882494582086001678942224) (lf 66526426882073) (lf 3522875)) (node (lf 3422740499) (lf 66524816023593) (lf 1843297) (lf 3375481)) (node (lf 121506572230797) (lf 869298094524989600) (lf 1974385) (lf 133051376877596)) (node (lf 12282355879) (lf 12322785372643846045710) (lf 1711436585663037500) (lf 131953610063926))) (node (node (lf 13355901063) (lf 32439284424723) (lf 1117015867454554312) (lf 3211591)) (node (lf 47830836387863) (lf 12685107371) (lf 893029) (lf 85771570872336)) (node (lf 18144022437905) (lf 47834058006599) (lf 1666395641519816754) (lf 133051511095326)) (node (lf 15637881001) (lf 120410953392339) (lf 3449251) (lf 12885450816))) (node (node (lf 13624369291) (lf 4094107701) (lf 68725987057755) (lf 3490139)) (node (lf 84628054252200188107210772) (lf 35738221912093) (lf 16175145129) (lf 133050571571216)) (node (lf 123705863954577) (lf 15638012103) (lf 112434528969722038816768052) (lf 15033172003)) (node (lf 12684992683) (lf 6241853525) (lf 3391773) (lf 16643981379))) (node (node (lf 43433863667727) (lf 12416639143) (lf 139103053766869) (lf 3342697)) (node (lf 120407060603027) (lf 1532079) (lf 68726792233005) (lf 16241279000)) (node (lf 368681) (lf 5436448781) (lf 9298276040562678857908) (lf 123156980039726)) (node (lf 11879702699) (lf 1540279456911376406) (lf 3309867) (lf 133055269191766)))) (node (node (node (node (lf 1543626759) (lf 16644874360) (lf 1543626759) (lf 1543626759)) (lf 132503030849681) (lf 53332287234073) (lf 3440961)) (node (lf 5570453523) (lf 136902151184567) (lf 1585320401323032608) (lf 3506553)) (node (lf 17044242358287) (lf 811075) (lf 7584161841) (lf 10940039198)) (node (lf 1384489) (lf 53331750412305) (lf 139104664527037) (lf 105565599039546))) (node (node (lf 40134926082057) (lf 92487031301390908245950482) (lf 1558296054712582170) (lf 3162451)) (node (lf 30238650327047) (lf 12550824091) (lf 1941733) (lf 95667175669776)) (node (lf 53328528793617) (lf 13490512007) (lf 134706483716275) (lf 11678277678)) (node (lf 11745468587) (lf 133604958691475) (lf 3178765) (lf 123158187999296))) (node (node (lf 9887797121271134789642) (lf 12685090997) (lf 68725718605853) (lf 3375457)) (node (lf 32437673631771) (lf 139100906021021) (lf 136905372803241) (lf 10603446296)) (node (lf 123708011454609) (lf 15638012041) (lf 136905641320629) (lf 16241279011)) (node (lf 15906349229) (lf 14564368595) (lf 3440927) (lf 15033172046))) (node (node (lf 82209907429036952849072140) (lf 12282290327) (lf 139103053766813) (lf 3342701)) (node (lf 120407194820755) (lf 1433759) (lf 16175177901) (lf 10940022812)) (node (lf 1482921) (lf 15906480331) (lf 1693419988130136120) (lf 133052584837166)) (node (lf 11745452199) (lf 118211661586583) (lf 3309875) (lf 14630559834))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622097) (lf 1777753) (lf 3506487)) (node (lf 792721505079378060) (lf 35737953558569) (lf 139103322218653) (lf 3391859)) (node (lf 6862900449933387776138) (lf 11806208974138999439392) (lf 139104396091565) (lf 10469531676)) (node (lf 1026919682631073954) (lf 1062970472097464460) (lf 136905574121688) (lf 12214362166))) (node (node (node (lf 4765048839) (lf 136355683172466) (lf 4765048839) (lf 4765048839)) (lf 132504104607913) (lf 123709622509769) (lf 3178821)) (node (lf 12013756563) (lf 1531963) (lf 15101296800) (lf 3391869)) (node (lf 10805829783) (lf 1745097) (lf 132506990739632) (lf 10603749406)) (node (lf 7046832169) (lf 63228026200147) (lf 3162371) (lf 123157785346106))) (node (node (lf 2885804043) (lf 133603213631667) (lf 120960977617050) (lf 3408215)) (node (lf 118208171532435) (lf 35738222026781) (lf 15571108006) (lf 9664315408)) (node (lf 35736342732817) (lf 7047028807) (lf 133605831098546) (lf 12885426211)) (node (lf 3288703019) (lf 981902380739747986) (lf 3277077) (lf 138551351017536))) (node (node (lf 25840603766799) (lf 11437233557518980268054) (lf 68725987057693) (lf 3539297)) (node (lf 32437673615379) (lf 139100905906333) (lf 15235375275) (lf 548888)) (node (lf 417827) (lf 14698504331) (lf 139104933028021) (lf 100067235512366)) (node (lf 3288719399) (lf 16443449557) (lf 3195173) (lf 16643981390)))) (node (node (node (node (lf 1204363) (lf 133055940280416) (lf 1204363) (lf 1204363)) (lf 35737416572945) (lf 66526963769431) (lf 3440955)) (node (lf 1812111379) (lf 66524279136281) (lf 8265136760400524181660) (lf 3309941)) (node (lf 88521223397517) (lf 1441187618644951072) (lf 925743) (lf 123155772080156)) (node (lf 11745435815) (lf 5302214727) (lf 2072701) (lf 123157516910646))) (node (node (lf 11208351879) (lf 1466419) (lf 136904298930377) (lf 3293509)) (node (lf 1237015) (lf 1414163272302936090) (lf 1990883) (lf 3539325)) (node (lf 18144022470673) (lf 1876181) (lf 1990771) (lf 123155906297886)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3293443) (lf 133053390143546))) (node (node (lf 13624254603) (lf 1482805) (lf 1810525) (lf 3359067)) (node (lf 118209782145159) (lf 68723570860077) (lf 13282160193960214593576) (lf 9664503824)) (node (lf 53330676293657) (lf 7047159881) (lf 66528306159669) (lf 14362632278)) (node (lf 7315365933) (lf 5973385299) (lf 3490073) (lf 15033172035))) (node (node (lf 43432789794827) (lf 1396146124410372118) (lf 123709890977997) (lf 3211625)) (node (lf 85232590957988797898440714) (lf 1581231) (lf 129757540335786) (lf 15033171992)) (node (lf 1466531) (lf 7315497035) (lf 9298276040563618513076) (lf 11677581358)) (node (lf 3154436111) (lf 1761367) (lf 3162407) (lf 14362124374)))) (node (node (node (node (lf 1105927) (lf 16108003440) (lf 1105927) (lf 1105927)) (lf 132503030849709) (lf 66526963769429) (lf 3350935)) (node (lf 5570224147) (lf 66524816023577) (lf 53332555735073) (lf 3408249)) (node (lf 8117414155484147122316) (lf 581699) (lf 7584194665) (lf 136349911810076)) (node (lf 11745419399) (lf 53331750412365) (lf 1711436585662906428) (lf 133053121708086))) (node (node (lf 13356032135) (lf 63225878470707) (lf 1794139) (lf 3359055)) (node (lf 47832447000599) (lf 103916399648939) (lf 958565) (lf 86871082516496)) (node (lf 35736342749209) (lf 43435608825863) (lf 1666395641519685682) (lf 136350046027806)) (node (lf 15637749897) (lf 133605092925651) (lf 3514795) (lf 12885540928))) (node (node (lf 13624500363) (lf 12416622771) (lf 53332555816989) (lf 3539291)) (node (lf 84628054252196339615170568) (lf 68723839311917) (lf 16712016073) (lf 136349106503696)) (node (lf 123708011454623) (lf 13490512009) (lf 112434676543674628493180980) (lf 15033720928)) (node (lf 15906218155) (lf 7852466261) (lf 3490077) (lf 16912449603))) (node (node (lf 81605370723237347941498886) (lf 12282388647) (lf 121510733455517) (lf 3178861)) (node (lf 102814874558603) (lf 1532063) (lf 13429734148748914294828) (lf 16643981336)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 2039929) (lf 11677769774)) (node (lf 11879702695) (lf 1540278906820018198) (lf 3359023) (lf 136353804124246)))) (node (node (node (node (lf 2617368583) (lf 16912449637) (lf 2617368583) (lf 2617368583)) (lf 106114751766673) (lf 66526963769369) (lf 3473729)) (node (lf 10134659219) (lf 136901614297257) (lf 1585320401054597152) (lf 3539321)) (node (lf 1288047087694594070) (lf 630857) (lf 7583965233) (lf 95668115193886)) (node (lf 3288670247) (lf 53331750363153) (lf 139104597410012) (lf 12482797626))) (node (node (lf 109962438189190) (lf 92487031319405306755432466) (lf 1558295504352788506) (lf 3277139)) (node (lf 47830836371463) (lf 102816351084699) (lf 2007269) (lf 100065222246416)) (node (lf 53330676293663) (lf 14430036103) (lf 134706483585203) (lf 12214255651)) (node (lf 11611234443) (lf 133605361377491) (lf 3244303) (lf 12885729344))) (node (node (lf 774704907479523466) (lf 16443187381) (lf 68725987057749) (lf 3408225)) (node (lf 50029859676187) (lf 139101174472885) (lf 132506789159081) (lf 11677319192)) (node (lf 864779649745649808) (lf 1044953874296258696) (lf 139104664576213) (lf 16643981347)) (node (lf 15906218125) (lf 14832804051) (lf 3473695) (lf 827470))) (node (node (lf 82209907429036952849072136) (lf 828762948696850582) (lf 139103322218709) (lf 3285391)) (node (lf 120407194820747) (lf 864793395251757214) (lf 16980484301) (lf 95667980976156)) (node (lf 1876137) (lf 13758980237) (lf 1693419987324829752) (lf 136351119769646)) (node (lf 792729753094504590) (lf 118761685926086) (lf 3326259) (lf 15369715802))))) (node (node (node (node (node (lf 1138823) (lf 15033213024) (lf 1138823) (lf 1138823)) (lf 62126769446959) (lf 53332287348821) (lf 3522871)) (node (lf 792721505079361672) (lf 35737953558553) (lf 139103053717661) (lf 3424627)) (node (lf 1286173) (lf 1441187618913452080) (lf 132507057627309) (lf 10469621788)) (node (lf 1368103) (lf 5436465227) (lf 136905574121656) (lf 12214452278))) (node (node (node (lf 9597689991) (lf 138554706460786) (lf 9597689991) (lf 9597689991)) (lf 132503030800529) (lf 136904298930391) (lf 3195205)) (node (lf 14161240211) (lf 32439015923739) (lf 15101264032) (lf 3416479)) (node (lf 720663361889681550) (lf 1876169) (lf 16175169712) (lf 10603839518)) (node (lf 7046897705) (lf 63228026216531) (lf 3187075) (lf 12483076154))) (node (node (lf 5033287691) (lf 133602945163411) (lf 120960977551514) (lf 3424599)) (node (lf 118209782145171) (lf 68723839311931) (lf 15570878630) (lf 117657408552976)) (node (lf 53330676293661) (lf 5973352521) (lf 2007157) (lf 639011)) (node (lf 3020251149) (lf 1089988771796639890) (lf 3211543) (lf 639043))) (node (node (lf 43432789811215) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3162467)) (node (lf 32437673615371) (lf 7084401006900703232156) (lf 15839543498) (lf 639000)) (node (lf 811043) (lf 119860459298954) (lf 136905641074869) (lf 102266258800686)) (node (lf 3288719375) (lf 16443482325) (lf 3227941) (lf 16912449614)))) (node (node (node (node (lf 1335435) (lf 136354475212896) (lf 1335435) (lf 1335435)) (lf 62126769446929) (lf 53332287348761) (lf 3473723)) (node (lf 3422724115) (lf 35737953542169) (lf 9298154428528259072156) (lf 3342709)) (node (lf 121506840682651) (lf 12953559201) (lf 647215) (lf 15369207836)) (node (lf 12282306727) (lf 5302214671) (lf 68727329235005) (lf 12214640694))) (node (node (lf 13355835527) (lf 63225610018867) (lf 1008925627905638600) (lf 3342661)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 827491) (lf 3383707)) (node (lf 35736342749213) (lf 125358554317000) (lf 64329148424243) (lf 15369224222)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 3326211) (lf 136351925076026))) (node (node (lf 11476787339) (lf 4094074931) (lf 53332555817045) (lf 3391835)) (node (lf 819742003734659206) (lf 68723570860061) (lf 16712081641) (lf 15369109520)) (node (lf 53330676293649) (lf 7047028745) (lf 68727597867093) (lf 14630469667)) (node (lf 7315234829) (lf 6241820755) (lf 3522841) (lf 827459))) (node (node (lf 25840603750407) (lf 12416639155) (lf 139103322218715) (lf 3228009)) (node (lf 120407194837147) (lf 1581215) (lf 15168258218) (lf 1875992)) (node (lf 1859747) (lf 6241787981) (lf 9150688575524852891828) (lf 117659421818926)) (node (lf 11142049619144025096206) (lf 1540279456911474758) (lf 3309863) (lf 15369683030)))) (node (node (node (node (lf 1006706695) (lf 16242221170) (lf 1006706695) (lf 1006706695)) (lf 132503030849705) (lf 53332287332377) (lf 3375425)) (node (lf 3422773267) (lf 66524279021593) (lf 1585320401323098192) (lf 3424633)) (node (lf 1302559) (lf 614467) (lf 7584194609) (lf 138548935098396)) (node (lf 12282290311) (lf 53331750412361) (lf 1711436585126035516) (lf 136351656640566))) (node (node (lf 13745036271623) (lf 63225610002451) (lf 1558296054712647754) (lf 3440975)) (node (lf 30238650327059) (lf 103916399648923) (lf 1876195) (lf 9663963152)) (node (lf 53328528793625) (lf 12027628456416746422278) (lf 1666395090623021106) (lf 138549069316126)) (node (lf 1400875) (lf 133605361361107) (lf 3547567) (lf 117660629778496))) (node (node (lf 15944059559947) (lf 12685058227) (lf 68725718605909) (lf 3244381)) (node (lf 84628054252200188107210760) (lf 68723839311901) (lf 16712016041) (lf 138548129792016)) (node (lf 123705863938193) (lf 15638143177) (lf 139104933028083) (lf 16107044899)) (node (lf 12685025453) (lf 6241820693) (lf 3359007) (lf 14362001486))) (node (node (lf 1187857) (lf 12282388631) (lf 139103053766861) (lf 3244397)) (node (lf 120407060603019) (lf 1499311) (lf 16980517101) (lf 16912449560)) (node (lf 1417379) (lf 6241755149) (lf 1693419988130267224) (lf 15369355310)) (node (lf 97318524477583) (lf 119311441748167) (lf 3211569) (lf 138552827412566)))) (node (node (node (node (lf 4764852231) (lf 133057014022256) (lf 4764852231) (lf 4764852231)) (lf 132504104607917) (lf 66526426767385) (lf 3506497)) (node (lf 10403111059) (lf 136902151184565) (lf 123709890961569) (lf 3187075)) (node (lf 1288047087694594062) (lf 696397) (lf 132507057856689) (lf 100066161770526)) (node (lf 3825541159) (lf 62128917192721) (lf 139104597409980) (lf 12482887738))) (node (node (lf 1138699) (lf 133602945179827) (lf 121510733439179) (lf 3293523)) (node (lf 47832447049751) (lf 1548349) (lf 15638225095) (lf 102264245534736)) (node (lf 18143888220177) (lf 117661167575174) (lf 134156727894226) (lf 12215148598)) (node (lf 11745452171) (lf 120410953375891) (lf 3457297) (lf 131954281152576))) (node (node (lf 1171471) (lf 16443220149) (lf 53332555767837) (lf 3440993)) (node (lf 32437539397651) (lf 139101174472877) (lf 9150666052578913616040) (lf 12214255640)) (node (lf 1008911880453079196) (lf 1663051) (lf 139104664576181) (lf 16644333688)) (node (lf 1433647) (lf 16443416787) (lf 3490079) (lf 1876046))) (node (node (lf 97317584773261) (lf 1515577) (lf 123709890928797) (lf 3309935)) (node (lf 120409073901723) (lf 1581121) (lf 16980484269) (lf 100066027552796)) (node (lf 1482925) (lf 15906611405) (lf 13872496542763149099064) (lf 138550143057966)) (node (lf 1450033) (lf 118761685926038) (lf 3359031) (lf 131956025983066))))) (node (node (node (node (node (lf 1204359) (lf 15369764960) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 66526426882133) (lf 3359035)) (node (lf 1204243) (lf 66524816023607) (lf 139103053652125) (lf 3506547)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 9298240007367613317292) (lf 117658213859356)) (node (lf 30239724199943) (lf 5436465223) (lf 136905573990584) (lf 117659958689846))) (node (node (node (lf 11208302727) (lf 138555109113976) (lf 11208302727) (lf 11208302727)) (lf 132504104607889) (lf 136903762043081) (lf 3227973)) (node (lf 14161436819) (lf 1414163272303001642) (lf 1859683) (lf 3441021)) (node (lf 1318945) (lf 1745101) (lf 16175136944) (lf 117658348077086)) (node (lf 11879653543) (lf 63227757748243) (lf 3195139) (lf 15369453626))) (node (node (lf 2885902347) (lf 133603213598867) (lf 990912328639266970) (lf 3490135)) (node (lf 118208171532423) (lf 33539064504349) (lf 15168225446) (lf 119856431841296)) (node (lf 35736342700049) (lf 7047094345) (lf 68727597867123) (lf 1335374)) (node (lf 7315234859) (lf 1089990970819895442) (lf 3375385) (lf 14362001475))) (node (node (lf 43433863553039) (lf 1396146674501828630) (lf 105181121517887267174711324) (lf 3309923)) (node (lf 50029859659787) (lf 1581243) (lf 15839543466) (lf 14362001432)) (node (lf 1368227) (lf 1679437) (lf 139104664330421) (lf 105564793733166)) (node (lf 3154468903) (lf 16443416725) (lf 3309861) (lf 119861129461846)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 91882494649641645491191848) (lf 66526426882121) (lf 3506491)) (node (lf 1812127763) (lf 66524816023605) (lf 9298167940976408625308) (lf 3252619)) (node (lf 103914386186389) (lf 12953460897) (lf 201218144714798) (lf 131951865233436)) (node (lf 11342766215) (lf 5302181903) (lf 1711436585663037532) (lf 15369420854))) (node (node (lf 11208417415) (lf 63225878454323) (lf 1117012018962530504) (lf 3162439)) (node (lf 30238650343447) (lf 12685107379) (lf 860261) (lf 9663873040)) (node (lf 53328528793629) (lf 1630279) (lf 1666395641519816786) (lf 131951999451166)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 3350935) (lf 138550948364346))) (node (node (lf 11476885643) (lf 7852171315) (lf 53332555817037) (lf 3440987)) (node (lf 31338296188951) (lf 68723839311925) (lf 16175145161) (lf 131951059927056)) (node (lf 123705863954589) (lf 14564270279) (lf 68727597867061) (lf 14631067738)) (node (lf 11879686315) (lf 7852433491) (lf 3244315) (lf 16107044931))) (node (node (lf 43432789794823) (lf 101717107957927) (lf 123709890977949) (lf 3309929)) (node (lf 102814874558611) (lf 1532087) (lf 1941613) (lf 16107044888)) (node (lf 368675) (lf 7315529805) (lf 9298262528114529304756) (lf 119858445107246)) (node (lf 97318524510375) (lf 1540279456911474710) (lf 3244331) (lf 131955757547606)))) (node (node (node (node (lf 2617319431) (lf 16643981413) (lf 2617319431) (lf 2617319431)) (lf 132504104607919) (lf 66526963769417) (lf 3408193)) (node (lf 5570256915) (lf 136901614297269) (lf 1585320401323098144) (lf 3449251)) (node (lf 18144022421519) (lf 680003) (lf 7584161873) (lf 10603487262)) (node (lf 6715398561535624495238) (lf 62128917192783) (lf 139104664527069) (lf 138550679928886))) (node (node (lf 22541666230281) (lf 92484965266054652776169490) (lf 1558296054712647706) (lf 3457359)) (node (lf 47830836371475) (lf 12550824107) (lf 1908965) (lf 10939924496)) (node (lf 35736342749201) (lf 14430052551) (lf 134706483716307) (lf 11677319203)) (node (lf 10994466657705893576714) (lf 120410819158163) (lf 3383707) (lf 119859653066816))) (node (node (lf 24740957921293) (lf 16443154611) (lf 68725718605901) (lf 3318163)) (node (lf 1269787) (lf 139100906021037) (lf 136905372803273) (lf 10469212184)) (node (lf 123708011454621) (lf 14564270217) (lf 136905641320661) (lf 16107462768)) (node (lf 15906250925) (lf 7852433429) (lf 3408159) (lf 14630469710))) (node (node (lf 44533509398537) (lf 100617327796375) (lf 121510733389981) (lf 3309933)) (node (lf 120409073885339) (lf 1499295) (lf 16175177933) (lf 86871887822876)) (node (lf 1417385) (lf 14832738507) (lf 1693419988130267192) (lf 131953073193006)) (node (lf 11879702671) (lf 119311441649815) (lf 3162419) (lf 123159932829786)))) (node (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 132503030833297) (lf 123709622509781) (lf 3522881)) (node (lf 12013723795) (lf 136902151184553) (lf 15101296856) (lf 3219847)) (node (lf 1288047087694561294) (lf 11953940565911115726914) (lf 16175169768) (lf 102265185058846)) (node (lf 7046766631) (lf 1728595) (lf 139104597278908) (lf 117660227125306))) (node (node (lf 1006739467) (lf 133603213615283) (lf 120960977617098) (lf 3342675)) (node (lf 47832446984199) (lf 35738222026805) (lf 15638225063) (lf 105562780467216)) (node (lf 35736342732825) (lf 1646665) (lf 134156727894194) (lf 12482723875)) (node (lf 12550758539) (lf 133605092909203) (lf 3178773) (lf 133053792796736))) (node (node (lf 17043571204103) (lf 1499191) (lf 68725987057741) (lf 3490145)) (node (lf 32437539397643) (lf 139101174472861) (lf 15906660555) (lf 12482723864)) (node (lf 319523) (lf 14698520779) (lf 134706483601589) (lf 16912449571)) (node (lf 26941189349415) (lf 14295916693) (lf 3522847) (lf 16107044942))) (node (node (lf 720655664502898824) (lf 35737953558581) (lf 139103322218701) (lf 3482023)) (node (lf 120409073868947) (lf 35738222010417) (lf 15906480301) (lf 102265050841116)) (node (lf 1876141) (lf 14832738445) (lf 136905641238745) (lf 102266795671606)) (node (lf 35737416622125) (lf 118761685827734) (lf 3408183) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9a414c3bb07f5 0x1afa103c207041a 0x81610386b9040a 0x1854103c6ad0ba9) (w 0x1852415c11b0bab 0x106c377482d8d5a 0x46a417c81f1012 0x16d430f483181d2)) (q (w 0x1872419c30b0c3f 0x20d62ee830b0b66 0x186441bc6970d29 0x20ee25584c09073) (w 0x19722f9c6ad0be5 0x126c41ec6950d2e 0x4ec24d483f8af2 0x210e10386589083))) (q (q (w 0x181a422c6ad0d21 0x20e418548478d5a 0x211642285fc9093 0x1372425c41b0dcd) (w 0x16d42ef484d8356 0x213e20886ea8bbf 0x21463fe84530e1d 0x1c3a429c0bd1061)) (q (w 0x3a408e48558586 0x5ac123801090af 0x17de34e85f690b3 0xc1242dc28704c9) (w 0x96c2b84305858a 0x4d4057811e90bb 0x2186129824890bf 0xa9c431c8470c29)))) (q (q (q (w 0x219609d82c5060e 0x1702433c4f50a3d 0x1a3c31345c18d1e 0x1196232831f0caa) (w 0x47a434c5550a81 0x196a435c3090baa 0x1c6a436c6a30d4a 0x197a437c2ed05d6)) (q (w 0x21c630e865f8cc2 0x19fc31b48738932 0x16c62d886008c6f 0x185a300c8430931) (w 0xc2443ac6a30d4a 0x3c407a801090ef 0x21ee356864a90f3 0x16cc307487d8cb2))) (q (q (w 0x1826352860890ff 0x21fc32848818bae 0x1d0443c87a090ff 0x3cc3a7801090f3) (w 0x3be43c80f701de 0x42079c87b0d41 0x1d4c008474f8ec2 0x1d063a080108ea7)) (q (w 0x17a418f85af0c59 0x11fc23d832c8ec3 0x220e438830890f3 0x12e425d82e50b39) (w 0x17f2442c17f0302 0x211413448878d5a 0x222e41c85789113 0x9a4446c8870c29))))) (q (q (q (q (w 0x224611582a8911f 0x9a4449c5b30c05 0x12ec2cd48958bba 0x1a5c32248978972) (w 0xfc444cc5d90c8b 0x227635686409137 0x16c42ec489f8d22 0x1cf639e80109143)) (q (w 0x1ed43c382870fe5 0x229623a832c9147 0x1e2c3c3840b0f29 0x22a644e8658914f) (w 0x1772455c6a50d45 0x20b432045b38b66 0x1ee4143880c8bbb 0x1d2c0c146418f16))) (q (q (w 0x188c18f474b8fda 0x12e425d859c905b 0x1cbc2848724915b 0x22c628487b2915f) (w 0x16bc2f448b38f7a 0x28422145af82e6 0x22d62aa85868bd3 0x14fa45bc0a30021)) (q (w 0x12ac27348b98aaa 0x18ce35686329177 0x190c45ec6a50c99 0x140429248bf886e) (w 0x230e26687769183 0x1c6c3b6889b023d 0xb141618714918b 0x1bec16a877c918f)))) (q (q (q (w 0x232e28687b29193 0x20d408f48cd8ece 0x234639c8010919f 0x14f23a3c7470021) (w 0x149a469c4b50976 0x161246ac1a70356 0x149a46bc4b70976 0x14427448d986aa)) (q (w 0x1db4205877a91b7 0x7440ec84e891bb 0x1a1634b868491bf 0x1ab434048e18c16) (w 0x238e43a83068d03 0xec419648e58b26 0x1a0c35285fe91cf 0x23ae30a830691d3))) (q (q (w 0x1784476c69d0b45 0x15e2477c1730006 0x106c2bc45498a92 0x23ce2a3873291e3) (w 0x1cd2341c6a50d05 0xa1437348f391e6 0x16942d1800291eb 0x16dc2fe82668b47)) (q (w 0x17f62a385328b4b 0x23de13488450af5 0x23e614282870de5 0x1d9a47dc8630555) (w 0x1dfa47ec763050e 0x16d430848ff850a 0x184614588f08b6b 0x23c6027805109d9)))))) (q (q (q (q (q (w 0x139a480c2870615 0xa2c372490389ea 0x241e27a859a920b 0x14d2484c2870e41) (w 0x11c4452490b8466 0x24364468266914b 0x243e2d0825d0b35 0x147a488c2330551)) (q (w 0x13bc28f4913899e 0x245e1f285a0922b 0x188c31cc69d0c71 0x246e2a387e49233) (w 0x8143bb82030d9d 0x247e14587c0923b 0x1112490c3bb0891 0x11ac196492388d6))) (q (q (w 0x249e235843e924b 0x15da494c2cd0e01 0xcc20048899112 0xf84196492b805e) (w 0x24be1a783fc925b 0xcb2498c3770885 0x128a499c41f0846 0xf842214935829e)) (q (w 0x10ac1964937865a 0x24e61a7832c8857 0x15ba49dc3db0659 0x24f62c1858904b6) (w 0x15e249fc4691249 0x1a842ca49418822 0x23b431145b78b6e 0x24f2311c31f0006)))) (q (q (q (w 0x5ca476c5830976 0xf8c2cd47618ec2 0x1d8c14286da9287 0x251e1a7833c928b) (w 0x126a441c883092d 0xeec1fe439d873a 0x252e1f2853c9293 0x161a4a6c3b50886)) (q (w 0x10020d8c5830362 0xac42ce492f925e 0x254644c83ee929f 0x254e08d8843092d) (w 0x46a498c9310891 0x1a942eb49558162 0xaa4440811c92af 0x128a4acc2c5026e))) (q (q (w 0xa5406a495b82b2 0x12ac29e4037806e 0x257e44082aa92bb 0x258613388a1023d) (w 0xc1a4b1c2d5060d 0x16dc32549659116 0xfdc1f445b7886a 0x15142ba464b87f2)) (q (w 0x88c29049678992 0xa41a9803a92d3 0x25b6266852692d7 0x25be1f888a90935) (w 0x20c4326c9570c99 0x149a4abc0e90872 0x10aa4b8c1fd0992 0x210c24d442b8852))))) (q (q (q (q (w 0x1941cc811d12e7 0x25de06c811a92eb 0x2554058840d1135 0xcb41d8836492f3) (w 0x1abc09586d692f7 0x20c012803a92fb 0x114421c4025810a 0x10dc43e84968077)) (q (w 0x25fe27d84e48107 0x155c0c184f909b9 0x4d436d49818abe 0x99c44986469307) (w 0x228645082669127 0x13d43be49858236 0xfbc44c811e930f 0x25ce4b9811a9313))) (q (q (w 0x2f444dc89b0235 0x263626884c29317 0xe5424d498f831a 0xaf408986fa9323) (w 0x264e2c7859108b2 0x1df44cac2d90df5 0x1c6a4cbc45108a6 0x106c36d49839306)) (q (w 0x18b6316831e9333 0xfc4067c0cf0db5 0x196c3218579092e 0x163c35186a50d26) (w 0x15142ad877d08a2 0x1d9c0a586da9337 0x141c0c7898c933b 0xcc261498d8306)))) (q (q (q (w 0x26340bb89810982 0x12ac29e855f0ab6 0x21d42ca499f864e 0xb140a583071343) (w 0x269643787669347 0x1d9c4d3c2c50ec9 0x1d8c14586da9353 0x191e33086469357)) (q (w 0x7024d6c1bf10b1 0x1c6a4d7c2490016 0x187c4b149b185e6 0x188430249b38cc6) (w 0xfec01883fc8c0b 0x21bc17989a8936b 0xb143b349a98e36 0x26e616682a8936f))) (q (q (w 0x9224ddc1270945 0x26b42838183131e 0x65a4dec4ab03a6 0x12ac4c084c304ee) (w 0x6141358762937f 0x141c26884c304ea 0x1a942ff89bf02ee 0x12c02889930d46)) (q (w 0x27c00889bd09da 0xc9c27783fd0156 0x151439c8775133e 0xf941f383e30abe) (w 0x156c3be85430456 0x1302025c4ab0a7a 0x12ac0bb8981067a 0x2606302826a8d47))))))) (q (q (q (q (q (q (w 0x127c3b888dd1335 0x60c26884c1065e 0x12c3b686a30a0e 0x267c19384ef0ede) (w 0xf8c2af87390eea 0x156c2ab877b07ca 0x22da025c4ab0a7a 0x12c4a6843f00a2)) (q (w 0x267c29e854307ca 0x12e3ba87390956 0x1a8e24c88430239 0x127a45bc29b0b11) (w 0x26b44d74993884a 0x13042618033031a 0x95c0c1857109aa 0x12ac29e854309da))) (q (q (w 0xcb41bc84fb09fe 0x12e3ba87390096 0x1b6a4cdc0bd0235 0xd742db499f8526) (w 0xf641ed849e8b6f 0x195c34549af865a 0x154e18f85530c56 0x19744dec64507dd)) (q (w 0x130c0d48588937f 0x70427649c189aa 0x2716136853e9387 0x271e26a818d0985) (w 0x27262ac823d0a7d 0x272e3bb85090ed5 0xcf2313c627063d 0x13044e6c4c30066)))) (q (q (q (w 0x130442684c6939f 0x27462668582909b 0x131a4e1c3651385 0x270c002833d032e) (w 0x13440c1823d047e 0xf7429f84ab139e 0x13dc19683b50766 0x1dd439c89cb09f2)) (q (w 0x26a2025c4ab0096 0xa9c15689c381d2 0x27562aa859a93a7 0x1d924ebc9630ecd) (w 0xd7c49349d985e6 0x276e2a28592924f 0xc7a4eec0e90871 0x95c2b8462b8c56))) (q (q (w 0xc1a4efc53d0a86 0x26924f0c293027e 0x1d924d2c1350296 0x265607480db132a) (w 0x1d8a48cc919063d 0x89c35c49e385de 0x279609d81390ece 0x1d924f3c86f1339)) (q (w 0x8ac0da82b713a6 0x27a6330865093a7 0x1d924f5c1010891 0x2f413349b19362) (w 0x36c07089b093db 0x26964d286da9363 0x125a238c4710b35 0x14c1b249b39366))))) (q (q (q (q (w 0x1d9a4f7c4e709ca 0x11ec2cd499f933e 0x166c3be49f18ab6 0x1d8a4f9c44b08a2) (w 0xf8425249f5817a 0x132429049f78946 0x21e42cd49f983fa 0xacc0e881c093f7)) (q (w 0xf8c1f2849e93fb 0x15fc4e749ff8a7a 0x277c500c993093e 0x27fc19683770b42) (w 0x14c4fe853d0eea 0x22ec255854309ca 0x1d924ffc7390096 0x253406b82bb055a))) (q (q (w 0x15d215dc22b036a 0x1dec4e788dd0992 0x1a5c30582ba9407 0x444da8a030d2a) (w 0x151439c894d0146 0x14f42ab83e30a86 0x1dc4193805306ca 0x164c4e1803a8577)) (q (w 0x1ab433086a10ca2 0x274c3b286070c1e 0x22ea01dc451056e 0x12c25584e50576) (w 0xec3be42bb93fe 0xd7c1bb876f0b42 0x27fc3b882bb065a 0xd7429e85450eea)))) (q (q (q (w 0x150c272805313fa 0x1ce402588bb0956 0xaee266851e8077 0x1bea303c0650239) (w 0x65a328c4371362 0x12ec2b4419782ce 0x15b625d856c8ad3 0x7022b7c4bb0add)) (q (w 0x12ec2b541c182d2 0x9260b582488ad7 0x15c234ac4bb10b9 0x12dc26e45718976) (w 0x141e25c850689bb 0x2472356c16b10c1 0x5ac4fe473985fa 0x6de0b081b690bb))) (q (q (w 0x1542265c4af0995 0x58c11d45518966 0x8e60b182388477 0x13ca11bc163046d) (w 0xc5c1d744f38962 0xeae18b83aa875f 0x6221d6c3170759 0xc4c19a418982be)) (q (w 0x5960b284a8866b 0xa254c0091319 0x16b400145ab8b56 0x169e2d380028b5b) (w 0x5ca001c5a90005 0x178c0b945a98bc2 0x178e2f281728bc3 0xc7a0b9c5e702e5)))))) (q (q (q (q (q (w 0x18a418f45e58c4a 0x143e33e850e863f 0x17222e8c6a50ba1 0x19fc2de45c98d2e) (w 0x172e33085ca8b7b 0x17322e9c6610ba5 0x1a7433245cd8c42 0x188634e862e8bcf)) (q (w 0x169a2f5c69d0bd5 0x1a7c2f045a78d3e 0x179634f85e48bc3 0xa312c68f0cd9) (w 0x1a3c2f140038d1e 0x189e34786268bc7 0x18f218fc67b063d 0x195c2d546298cae))) (q (q (w 0x18ae32b862a8b57 0x16b22fdc6130bf5 0x59c00845ad8c26 0x5b60b6801082cf) (w 0x420b4c1690021 0x5d4008416b82d6 0x184e38c801082eb 0x42317c7570021)) (q (w 0x1d74008463d8df2 0x4635b80108caf 0x60a004c0090305 0x3c0c1400d801a) (w 0x12b418c8164801f 0x60e02788da82cb 0x25e2330c13912e9 0x12e42544665826a)))) (q (q (q (w 0x103c203862a8953 0x103e1bb849e880f 0x194622584810ca1 0x922336c21d0381) (w 0x131c0be867b832a 0xadc1e1833b0382 0x1d9a33ec0a702d6 0x7f418785771092)) (q (w 0x13240ca85251356 0x5a426084c7109a 0x1dec21783bf07ea 0x19f429f85451402) (w 0x14c24f84a3024e 0x26bc1af8377064e 0x13943ba803b1176 0xf0a33fc04b0956))) (q (q (w 0x1a3e053816b0676 0x26e234bc6090551 0x3243b1469d81c2 0x34004816a8193) (w 0x1a9616183068d3f 0x14fa35bc29312c5 0x149237cc3c3014e 0xa4c185471986fa)) (q (w 0x1d7617b871a8eaf 0x1c6c424c2f70ec5 0x21861f780b10166 0x15ea46dc5ab0bf1) (w 0x227c1f7491d933e 0x1a5c2eb49758af2 0x252e1ed894a8d2f 0x25e629f83dd0a85))))) (q (q (q (q (w 0x16b24c6c2e90ec5 0x2de08f80bb016e 0x10e24d7c2d30b5d 0x1164070859501e6) (w 0x32438d49b9859a 0xb1414983068193 0x274e4d083089387 0x27f624081550945)) (q (w 0x15ea4d3c2ef134d 0x13244ffc30b1072 0x2806292851f03fa 0x34007800911a1) (w 0x281e1cf8540940b 0x1b6c37d80db12a9 0x147a504c12702ae 0x7f44e9496792ce))) (q (q (w 0x133428f852709de 0x176420889bc93a7 0x21bc17489f4937b 0xb1407b876493eb) (w 0x258e4b183070df6 0x4cc37d80ed0e35 0x282e1498963027e 0x10da506c5450a79)) (q (w 0x13bc4f74a0f81e6 0x1a84297858f094e 0x10dc327887b0d0a 0x25d605989749423) (w 0xb544d48a090ecd 0x21ec2ef86a10b26 0x26c41d284370ca6 0x147c25e89ee9427)))) (q (q (q (w 0x175c455858f09de 0x2ac091871b0236 0x284c3b683fb07fa 0x1dbc25281271362) (w 0x112c3bd85471396 0x11ec3be83db07c2 0xcb4234847d0df6 0x48e33f87790eea)) (q (w 0xf941f089d11395 0x48e0918775065a 0x1dd414e829f1409 0x285632684369427) (w 0xb340708a0f0b25 0x8cc09080c8941f 0x21ec21c869d071a 0x1aac35085df0b6a))) (q (q (w 0x1d9416680e10b26 0x10da064c0ab0a8e 0x1a762c9869d0a5a 0xc2a50bc5d5060d) (w 0xa4c05883ef0bba 0x1d9c36d871b0822 0x5540ab814f040a 0x48c24f4205824e)) (q (w 0x286611989848bbb 0x1d8c4d58765015e 0x21bc17482e70db6 0x21dc2c94a1b824e) (w 0x21de2a3845905aa 0x141a50ec2d90b3d 0x28862768a1f83a6 0x1aac30f86b70db5)))))))) (q (q (q (q (q (q (q (w 0x1d9c22c82d50b26 0x26f235bc1270a8e 0x1c6c1d28a090162 0x224a4dec6db02a6) (w 0x227443048938466 0x48c25148618c2a 0x25d614589749413 0x167c15e8861060d)) (q (w 0x1adc3b3877d0526 0x81437d8127137a 0x1b6c5048777074a 0x100c20f83e30eda) (w 0x48c3ba832d0bba 0x81633f87790ef6 0x104405881311311 0x25944d387628d6f))) (q (q (w 0x2186149854712ea 0x269e43089070ef9 0x19da511c4f513dd 0x286a512c4f30c56) (w 0x54c37d871b01b6 0x19408f4a2782ae 0x28ae33584ca9453 0x21844c34a2d8bc2)) (q (w 0x26f43b382931402 0x107c3b686db074a 0x282409385dd0806 0x1dec3ba832d040a) (w 0x2342102c67f0ef2 0x1441fe89b5013a 0x28261d8843f0886 0x28be133852d0af1)))) (q (q (q (w 0x1c6c518c0650d6d 0x128a0a9c1530db6 0x282a50dc0d71436 0x286c3b382931116) (w 0x110c483877d0a8e 0xf8c36d89cb1117 0x1dbc2ee840307b2 0x48c3ba832d040a)) (q (w 0x48e33f87790ef6 0x283a064c4590191 0x14243bb420588b2 0xcb421485dc9417) (w 0x110a214c1230eea 0x15842cd45dd81ae 0x286e26689ce941f 0x1a72519c39f07f9))) (q (q (w 0x10da34ec45901c2 0x1d9a51ac0db08b2 0x14940fe830f10ee 0x1df42848777024e) (w 0xdf424088790df6 0x1dbc3b584290eea 0x168251bc67f0ef2 0x28c436d4a3984ba)) (q (w 0x15b2518c1550d72 0x28dc24f4a3b84ba 0x147a51bc4a50ef6 0x20dc51ec5750992) (w 0x282c3288a3f8c9e 0x1c6a328c37d0a8e 0x3242ef82f30242 0x15d4200869b0156))))) (q (q (q (q (w 0x10e426484bd071a 0x26c451f851f09ca 0xe943b685090eee 0x120437d8651073e) (w 0x100c225837d06ee 0x10a43b584a30a8e 0x18aa064c67f0ef2 0x59421a866708aa)) (q (w 0xfb4297838b0662 0x15d4348889d0d02 0x13dc51f851f0992 0x4861d2854706ce) (w 0x10d2064c0c90ef5 0x28ec2d04455947e 0x11fc25146518b36 0x1dbc064877d0852))) (q (q (w 0xddc27240c9946e 0xb8c0e084e69363 0x168437d8537132e 0x14de225845313e6) (w 0xd8429b835d08a9 0xe7c25589ef09ca 0x1dbc3bd804b0076 0x26c44f744558ef2)) (q (w 0x151402584ab120e 0x11563bc877d08aa 0x147a29bc7751409 0x265e171853709a2) (w 0x14044f985a10aba 0x281622986fb0896 0xeb251dc1451105 0x11544e543ad9232)))) (q (q (q (w 0x265e2b3899688ab 0x27cc32885a10df6 0x13d4295844b08a6 0xe1c24a49f38ee2) (w 0x22f4322865b07da 0x22a41f64a418c9e 0x10d41c2838b092a 0x272c4f988a99482)) (q (w 0x1dac3b8876d074a 0x19444cb85a093e7 0x1ddc4cbc4f5120e 0x112c22986fb0a12) (w 0x2906295876b0ee2 0x2472521c1a50995 0x147c35c82270992 0x196c24a83990a4a))) (q (q (w 0x1ddc32788bd106e 0x8cc3b1464f8a12 0x1c6c4a782f70eca 0x14d42a2859d132a) (w 0x129c32c86810a5e 0xe1427284e9092a 0x247621a843706ba 0x291627a8a3d0ef5)) (q (w 0x2ac3b1899f04cd 0x1c6c1fe82f710de 0x1514296859d132a 0x19743028837148a) (w 0xe7c27a877b0cc6 0x1ae4113899c932b 0x125424b83990a4a 0xab44a78764933b)))))) (q (q (q (q (q (w 0x151429684e9036a 0x20dc21c8a4506ba 0x198c32e89950b6a 0x13d4327891d133a) (w 0x27cc52085090eee 0x1dec3be876b0ee2 0x24761d288a88c9f 0x1dbc3b8864f08a9)) (q (w 0x1214243832c88ab 0xb7c327c5a1090b 0x4bc09d86fb0ece 0xd7421a494f8eea) (w 0xec255839f09ca 0x1dc44cc8454932b 0xc9c21844558ef6 0x250e1f08942933b))) (q (q (w 0x261e3be89870862 0x272a4cfc21f0a6d 0xc1a22ac455130e 0x27d43b349878296) (w 0xfec05083c693e7 0x72c2794a4187fe 0x13ca522c58f0b26 0x133c2604a478cea)) (q (w 0x1dea525c3371493 0x132448a4a4d9332 0xc2a48ac5750b1e 0xbbc47e857713f2) (w 0x27e63b382c50eca 0x293e19183371481 0x10c222ac43308aa 0x124422a89431226)))) (q (q (q (w 0x1ddc3be84f50a56 0x293448e876d0a12 0x6942f28a2a88ab 0x10d42ba85790746) (w 0x1a84353887b106e 0x189c1d184349457 0x29142778675147e 0xe541c98a2b0b1e)) (q (w 0x2912515c547070a 0x19c433c84cb0636 0x72c0d282510b5e 0x163c2c985750af2) (w 0x196c32e88ab106e 0x151c515831b892a 0x1cdc3b4877308aa 0x293428487770ef6))) (q (q (w 0x19e60b2853088ab 0x114c3be89970df5 0x1ddc22a844b08a2 0x130222ac52b0a12) (w 0x12ac5254997866e 0x28fe1a8851e9457 0x1d9a525ca2b0095 0x89c2934a518616)) (q (w 0x292e525877894a7 0x1ae4015802700fd 0xcec1cc8127098e 0x196c4688495092e) (w 0x139445e836106f6 0xefc19684ab132a 0x292c3ba803b0766 0x1ddc22a8779149a))))) (q (q (q (q (w 0x1ddc3bc8a2b0a12 0x277a4cac4550a12 0x12c1918a4b8956 0x11543bc877509ea) (w 0x22a41cf85090eee 0x295652689950eda 0xec19084ab13dd 0x22a41cf87790866)) (q (w 0x11544ca876d14aa 0x12ac27248a9949a 0x156c1d9853c932b 0x28142558a22949b) (w 0x14243bb87790866 0x22a4228877d08aa 0x22a64d2849a88ab 0x14fa502c3370989))) (q (q (w 0x166a52ac23d0aba 0x5ca4b3c77b12ce 0xc2c12582d10522 0x8943b385370612) (w 0x1cdc3b981fd044e 0xfc404983ae8497 0x197c45442d187da 0x1c6c076812494af)) (q (w 0x133c41d4117822e 0x27944d441258096 0xc0618087670622 0x2ac093805d022d) (w 0xc460768444822f 0xcb42688a3f1075 0x9742ad835f0a6e 0x166c45d899503a2)))) (q (q (q (w 0x9763ba84f50b42 0x3d452cc3630889 0x277c1e088d114b7 0x12c09283230672) (w 0x297612e84ab0eea 0xe1c1ca891905a1 0xcb41da803a85a3 0xce446849198eea)) (q (w 0x133c4ef883b0782 0x14c1af89190646 0x1bec52e88bb132a 0x12ac12e877d08c6) (w 0x92a52fc44b0eea 0x124c29286b9043e 0x195423388a90732 0x1da43b986270c56))) (q (q (w 0x119e1ca88a88497 0x253c38d80ed0885 0x11841b686fb0936 0x187c32f84670496) (w 0xc8c1ee869b0d32 0x13d42cd865112ce 0x2374225877b0efa 0x290c2bc424b8ede)) (q (w 0x98411b44678aea 0x89c3b382c50616 0x8da32ac24d03fa 0x93413089f5136e) (w 0x27cc4b1844284c3 0xfc41cf83a704c2 0x112c1c3849307da 0x22a64c6876684c3))))))) (q (q (q (q (q (q (w 0x1c6c3b2813b0466 0xe7c22180ed01ee 0x9844a7c52f0936 0x22ac32f85310b22) (w 0x1a6430f889d0d02 0x119c34d86910d26 0x19ac33385f902ca 0x1da43b985e50c56)) (q (w 0x151c22f85110896 0x98627784630df6 0x280c07b84df088d 0x27d43b382c50eca) (w 0x197445588370b22 0x258e277876d0cb6 0x126c22180ed1305 0xfc41cf88dd12c6))) (q (q (w 0x258e46e876d07da 0xaf4093827d0601 0x1a442c8849b0af2 0x191444e88ab0cba) (w 0xe5419889630c86 0x112c2778261067e 0x1de42a388dd0eda 0x92c23186fb0ef6)) (q (w 0x98622a876f14be 0x1a0418486550a61 0x1d9c34d86910c3e 0x17e4113857502ca) (w 0x13240fe83a70cce 0xfb41f8862b0d72 0xe64249851f0a4a 0x1da43b98387072a)))) (q (q (q (w 0xe42180c54708be 0x14c208bc3f1022e 0x1a64340865f129e 0x199c23381650d22) (w 0x1dcc2f2862b0cd6 0x1bec2a385110ed2 0x1db44fa89f88927 0x27ca2fcc77b0a8e)) (q (w 0x14840fe85f90612 0x187c41b85750992 0x1db424d86630cba 0x17e63bd854711ba) (w 0x18d441b80cf0af1 0x17e421f835d022e 0xcc41f683f1073e 0x1db422583010926))) (q (q (w 0x1de42a3845f11ba 0x92c23186fb0ef6 0x98422a876f14be 0x17943358466819f) (w 0x22743488a3c822f 0x92c2a38261019e 0x23743bd8a5f0ef2 0x1942067c4550ede)) (q (w 0x116c3be84f504ba 0x11543b780cf0792 0xeaa067ca0b0896 0x266298852f0132) (w 0x151c08b86910d02 0xea125c82d0c72 0x592130c3bb1456 0x92e315824b0cce))))) (q (q (q (q (w 0xc0627b835f09c9 0x1312249ca570d31 0x3c4468833b1256 0x17e621f844306c6) (w 0x3dc0e081cf0a45 0xd7c2748445009e 0x17e41d8832d09ee 0xe5424985750992)) (q (w 0x151c37d824b067e 0x1dcc3ba846308be 0x1de41f5844b0ed2 0x1dbc284877704c2) (w 0x19441f18a088497 0x92a249c4f5120e 0x984249877d08b6 0x1dbc3bd85090eee))) (q (q (w 0x33e067844b08aa 0x10c2125c37b00fd 0x124c3bb437b869e 0x266406744938a12) (w 0x22ac52240cf8ef6 0x189c08b86750d26 0x189433a45238a8e 0x1a44312ca4508ce)) (q (w 0xfb4321889d1156 0xe541c985230742 0x151c18d8547070e 0x1ae4268899e8637) (w 0x12541cc88670a4a 0x19442b386990cbe 0x1df427a890712ce 0x1cdc3b487730636)))) (q (q (q (w 0x1db429587770ef6 0x219a291c0cf0a12 0x18d64528627899e 0x1dcc3ba831b0efa) (w 0x1dbc3bd87370ed2 0x14243bb876d08aa 0xb4218dc523019e 0xe4c1ca8117113e)) (q (w 0x6942d78670822f 0x15e423381cb04a2 0x1a442c785930aea 0xfb4321889d1156) (w 0x45c1e48a4b073e 0x70208bc395070e 0x149402982b7043e 0x26a21e4c8bb132a))) (q (q (w 0x29742ca86fb025e 0x1df406783c909de 0x125c22a876f04ba 0x190c32288ab0cba) (w 0x15142a6853f05a2 0xe4c1cc86b9022e 0x1cdc3b487730eea 0x1df4255876d0ef6)) (q (w 0x33c284877704ba 0x11543b7831b0ef2 0x69419f8a2c822f 0x15e450181cb04a2) (w 0x1dcc2c785930aea 0x2462168c77b0e6e 0x494267899506be 0xe7c50643c99076)))))) (q (q (q (q (q (w 0x22ac41b83ed05a2 0x196432d865d113a 0x97408b877d092a 0xf2419784ab0eda) (w 0x14243bb831b0ef2 0x45e22a876f019e 0x124026807f0d71 0x125c4688399024e)) (q (w 0x19741a98339092a 0x265427686450096 0xe7c1e0843d07da 0x28fa024c32f0956) (w 0x124525803b09ea 0x12ac1e481171296 0x14243bb876d0eea 0x1dbc18d8779019e))) (q (q (w 0x20dc312404988aa 0x151c32d865d1156 0x27943ae88fc8097 0x15e4264852714a6) (w 0x2794292404d8aea 0x164c2c789a909de 0x125c02686931156 0xe4c1cc86b90096)) (q (w 0x12e2a38777072a 0x594522831d0131 0x178c31485e70cea 0x69412881730b52) (w 0x163c2ba85790396 0x1a0445588370b26 0x125432c865b0cba 0x1cdc3b985470096)))) (q (q (q (w 0x1ddc130877907d6 0xbc0cb404b8ede 0x1df431a8492809b 0x1dec3ba82610096) (w 0xfea025c7770ede 0x14240254117866e 0x12622a8049019e 0x164c025c86d092d)) (q (w 0x292c191803a819f 0x19dc52241a58eea 0x266402442518c56 0x17b40c440498ef6) (w 0x111402784ec84bb 0xd44261426186c6 0x26fc24b42d1898e 0xc761618a3a8637))) (q (q (w 0x12ac4ca837713dd 0x115619d83fe86a7 0xfea249c3211339 0x180408d4523947e) (w 0x18961aa88668c03 0xf12291c4f50a46 0x249c314c445014a 0x18d6193846b06be)) (q (w 0x127c201888b0db5 0x1243b889cb0cab 0x4b418446718ef6 0xba417b87670e36) (w 0x2fc4d582668ebb 0x59402386670b56 0x14c415382a9074e 0x1d743b182330a66))))) (q (q (q (q (w 0x1ddc267852703fa 0x18142da86810a12 0x164c35586a10c3e 0x112c23786fb059a) (w 0x151c3b687370ed2 0x2fe02487710ef6 0x1d9c0ac81530d71 0x49c20186db10c2)) (q (w 0x1db43bd84a3093e 0x54e1cf80490ee2 0xc8c2b480bf0ce2 0x1243b886350246) (w 0x48205fc77d0ef2 0x1da43b98a370806 0x1dc4214876f0ef6 0x28c438d41218092))) (q (q (w 0xe942518123829e 0x1243b8876d0ede 0x151c10286fb0ef6 0x1db43b783a50efa) (w 0x25d442446718ef6 0x100c07486db0e36 0xe942a384a51422 0x19c422584810ede)) (q (w 0xe9410286fb0246 0x1243b880bf0ede 0x1df43bc85470eda 0xf2205fc7650ef6) (w 0x1dc433f849f069e 0x1d72338ca0b0092 0x13bc0fe859510ea 0xce429388d5032e)))) (q (q (q (w 0xf2426782d1147e 0x112c33f82cd0956 0x2fc338846f0df6 0x1d943be80490ee2) (w 0x49428f46719416 0x19fc24f834f06aa 0xd3c09184a4824b 0x694267883b073e)) (q (w 0x123433f876d0ef6 0x19c4092c321024a 0x1243b8867f0646 0x2c1e140bf817e) (w 0x2fc50541a586ca 0x1db431a8120817f 0x1243b884290ef2 0x1dec0a986548243))) (q (q (w 0x54e3bc80490ee2 0x1b6c14582931151 0x275a32ac4030af2 0x49c17782e71356) (w 0x187c41b8655094a 0x13bc2c786ab0d4e 0x11bc37d84cf0a3e 0x1243b881530896)) (q (w 0x15a43bd87790a8e 0x2fc3be81210646 0x1d9c4d386da82a7 0x127c09389bd0806) (w 0x1243b8877b0946 0x25d44f14655874a 0x48c25284030db6 0x1dbc1d28655091a))))))))) (q (q (q (q (q (q (q (q (w 0x1de42a3876d02a6 0x1243b883210ef6 0x2fc09083230ad2 0x23540cb41218efa) (w 0x12ac1e482d10672 0x1243b8867f05de 0x49205fc121017e 0x1dc4090867f0646)) (q (w 0x2fe50580bf0092 0x1b6c37d88c913c1 0x1f40e7805a8243 0x13a429281830216) (w 0xd7c27b84450706 0x16c499849e80b7 0x282c02dc7750946 0x1f60248771017e))) (q (q (w 0x164c355861f0241 0x1f4225846f1192 0x151c3b380490ee2 0x1f63bd877d0ef2) (w 0x1b6c14984f71401 0x127c09384031266 0x1dc405f87750946 0x1d9c505877b0092)) (q (w 0x48621184a48217 0x293c51b40c98192 0x1dc405f80c9093a 0x1f603e810b0092) (w 0x45a085c1210cfd 0x2ac51941218776 0x1f4515867e8247 0x282c0248771017e)))) (q (q (q (w 0x28dc235849e80fb 0x16c05f41258852 0x245202dc0490ee2 0x1dba0a9c8ab106e) (w 0x1de4251805b144e 0x1243b8807d0ef6 0x11ac24e80c880b7 0x2fc214812500b6)) (q (w 0x13202dc0490ee2 0x13141ff82e911aa 0x16c21184cf066e 0x1243b8807d017e) (w 0x2fc085804d9416 0x28d202dc0490ee2 0x127a064c5d7117a 0x1232085c67f0846))) (q (q (w 0x16c0ab810b0242 0x19fc19083230846 0x1dc405f807d009a 0x13ec328404d8092) (w 0x1f6193804d00b7 0x10a205fc5010ca1 0x1f6024877100fa 0x1dc40268625093d)) (q (w 0x1f603e8a0b0092 0x1f443c86271415 0x1243b8804d0eea 0x19fc313804c80fb) (w 0x282c024877100fa 0x137c18886fa8093 0x274c4e7851f08c6 0x21bc3b389a9099a))))) (q (q (q (q (w 0x13602483eb0e36 0x185411980b30b49 0xc243b189450db6 0x21bc3b389a905ee) (w 0x7f43bc877d0e36 0x13402484d70a4e 0x1dc438d89d90efa 0x1363b889e71416)) (q (w 0x21bc3b389a913a5 0xcb203eca0b0092 0x1f2085c47708e6 0x4863be844b134a) (w 0x1394276837d143d 0x1dc4090804c824b 0x486213832c809b 0xec4222893d06be))) (q (q (w 0x13343ba85f901da 0x1bec23189d28307 0x6da0c1c77d0306 0x60a188c5e30bde) (w 0x1c6c43787671352 0x11520c1c0490efa 0x60c50540c7818e 0x1f43be418393ce)) (q (w 0x1343b681830896 0x1363b889e70ee2 0x282c03ec4f50575 0x1dbc02681838092) (w 0x12644368594809b 0x130401981968707 0x109c1ff43c98986 0x251c49e4477866e)))) (q (q (q (w 0xcc46883bd076e 0xede3ba84c10986 0x13344e883dd1279 0x15a626f851e893b) (w 0x110c2228363076e 0x9c41e443b7899a 0x9c626189c10b12 0x108421f835f0659)) (q (w 0x9c44a3834f07ea 0x169626084c30066 0x169424e8569087d 0x147a24ec775099a) (w 0x4841e245ef89ee 0x15a421f80a507b2 0xedc2d2849d0bde 0x1dd42848777099a))) (q (q (w 0x108419641218092 0x4843b743b7884e 0x13fc02781c08243 0x265a210c4e509da) (w 0xd3c4e7449d89a6 0x17744cd44ff8982 0xe244624569873e 0x1b6c3b680b1070e)) (q (w 0x11cc49e8403076e 0x89c3b389d31192 0x149c35c837d13ca 0x4543ba83990a3e) (w 0x124266844b0efa 0x16961f2893c88e7 0x29422fcc4cd13a2 0x16140fe827d1426)))))) (q (q (q (q (q (w 0x163c196854511b2 0x1dd4277837d09f2 0x149c4f283e10896 0x196c30f88ab0a3e) (w 0x17e420184950cc6 0x1df43ba84cd08e6 0x24f2239c0490896 0x24f232ac32309ae)) (q (w 0x11cc505467189a6 0x1dbc02681210ee2 0x486314843e809b 0x11ce27e88df0b41) (w 0x132314c4fb0659 0xb14183404d8306 0x1bee16283088d73 0x1cde2b182970b09))) (q (q (w 0x25ba3aec35f12fd 0x1323b2c1350162 0x19c42144773893e 0x1dbc3b9846908d6) (w 0x10a63ba8049009a 0x10a4338c46d093d 0x18d2214c76f009a 0x134214842b084a)) (q (w 0x13602487750ede 0x14dc214c1ad0a4d 0x16242b2851f09f2 0x1ddc26689d1127a) (w 0x1dbe02487750a12 0x13f43b9c2e30b41 0x1dbe0c1876e8ef7 0x136429081ad0b11)))) (q (q (q (w 0x1324433484989ea 0x21b60e7822890c3 0x264a43ac5091185 0x21d4024488b86ee) (w 0x22a626685ee913f 0x1dd41db85090eee 0x1144201891d0eda 0x1dbc0248779009a)) (q (w 0x1dde1628882809b 0x1dc402681830ef9 0x10ac2f78a0a809b 0x1dbc024804d0eea) (w 0xfd401d404d913e 0x20ec255834f09fe 0x60e4e083c88077 0x9c23b7c3c10a85))) (q (q (w 0xb144e942718956 0x1dd60ec859e8ee3 0x10fa3bec0af0235 0xea44fc37d06f2) (w 0xee026804910ea 0x13401d887504e1 0x140c2ce403b8092 0x13637c853c8093)) (q (w 0x1a7237cc4ab0939 0x74c0e0469d859a 0x1d860cd876090eb 0x84610885e10be9) (w 0xcb2461c4fd0b39 0x1112462c8a5141e 0x8419a48c98216 0xcb2468c3ef07da))))) (q (q (q (q (w 0x54c32e405b80b6 0xc2a0a9c4970cb6 0x164a28cc57b0a32 0x20f424b48dd8a8e) (w 0x23f6191848a91bf 0x154248ac0bd023d 0x24b2345c62b0d16 0x3141fe491986ee)) (q (w 0x1334138492b877e 0x18944a1832c84e3 0x20cc331462589ea 0x24f626889689067) (w 0x131249dc3771275 0x69c2624945832a 0x258e3238686929f 0x130a05fc327017d))) (q (q (w 0x69c0cb496791aa 0x25fe1d283ee92d3 0x25921f6c3a507d9 0xe944c449838a8e) (w 0xd3c41d498d8162 0x21fc155499786aa 0x16e43c805a90ff 0x1daa313c62710f1)) (q (w 0x158c2c3403b8076 0x266605789608ed7 0x147a4cec55d0b3d 0x16224cfc32d06fa) (w 0xf8c2b749a5853e 0x12ac42649a78b0a 0xbc0508166909b 0x26ae162877e9353)))) (q (q (q (w 0x126a3bbc4510eed 0x118c4d948339066 0x1e5420886dc9367 0x26f61498794936f) (w 0x1bea4dfc4ab09d9 0x3942d649a19342 0xb3c18349cb81c6 0x23ec37d49d3851e)) (q (w 0x11f419649d7858a 0x278624f89d98902 0xc1a18ec4530639 0x1cf2146c2bf051a) (w 0x278e3c7800f001a 0xd3c26281f311b1 0x14243c8850d0ec6 0x7cc26249e586aa))) (q (q (w 0xac0fa896893cf 0x25a64f2878483eb 0x54e2a3845102a5 0x1d8a4f1c00913c5) (w 0x24743c249e583e2 0xedc3c5878708a2 0x1e5c15d84f70856 0x1e4c201878f00fa)) (q (w 0x1aec5298780923b 0x132436e81490296 0x163c35388370aea 0x151c201845102a6) (w 0x10d41c5878482a7 0x1a8444e887b07da 0x1e121c5c3a50b1e 0x1c744c689f380ca))))))) (q (q (q (q (q (q (w 0x1bf40aa814f0d76 0x1e1c093838b08b2 0x1e2c49984a30dba 0x1e5c1f0854702a6) (w 0x13bc27b84f5065a 0x1e4c4b484030f1e 0x1bf449a871c82a7 0x114422c80e70f16)) (q (w 0x16ac21a843b0896 0x244272866706ba 0x14cc01084a702ca 0xe941f683ef0a5e) (w 0x1e02010c73b0f06 0x55c09386dd0eae 0x11643c586fd0946 0x34a048c44b08a2))) (q (q (w 0x1a7414a80390152 0x94411b85e30156 0xea41d1824d0802 0x5942978531073e) (w 0x19d42f385f70b82 0xd9c36e8a450ce6 0x1cec3c1878f1266 0x163c0e584030f1a)) (q (w 0x1e0201cc5470b26 0xe6c16286bb044e 0xe8c1268251046e 0x59429785310752) (w 0x291433985e70bee 0xe43c5849506de 0x1e1c048858f0b26 0x1a04455865f0042)))) (q (q (q (w 0x17342da889d10f6 0x1a4434986990c3e 0x1e0c2a385750d36 0x1e4c28884030f1a) (w 0x14940fe851f0992 0x8648e879502a6 0x13a43c2850d13c9 0x1e5c31280bf06ee)) (q (w 0x1e540a985250042 0x1bea010c78f123a 0xbc438e877f026e 0x8643c086bb05f2) (w 0x1d8c29281fd042e 0x26ac3c040398a1a 0x13bc2c882eb05e2 0x1a4c30f88ab0072))) (q (q (w 0x100c2a385750d36 0xe6264850d0ec6 0x24631288a5017d 0x1334069c9e70a4d) (w 0x1e5c01c80d282a7 0x1d8c0a987950122 0x843c487850a1a 0x864b4878f0f26)) (q (w 0xe61f183d90a79 0x7bc048c50d0ec5 0x13dc29288bb0f0a 0x12ac2638039065a) (w 0x864b4878f0042 0x34e3c885090f09 0x2c436e40218042 0x72e255803882a7))))) (q (q (q (q (w 0x8de1d289511061 0x1e02126c3d90785 0x1e02128c71d05da 0xa563ca86dd1386) (w 0x147a1b3c1f10a49 0xf84492436f897a 0x1114052843e8717 0xe8e2f7842a8737)) (q (w 0x1e1428488a90f21 0x1c741cc876487c7 0x149c10c82f90d76 0xf8c1db86dd0f0e) (w 0x1e3c26683a30f16 0x1e44010832f0806 0x1e1428687630a12 0x17060c584c287c7))) (q (q (w 0x139a2f3c2c51305 0x1e4401081f106de 0x1e1428687630a12 0x1e1428487910a4a) (w 0x4cc14985e68043 0xbc438e87810efe 0x1b743c982f905d6 0x13d419687970396)) (q (w 0xf8c3ca802109ee 0x142428687910ec6 0x100c3c789690f0a 0x125c43e84348043) (w 0xf8e3c789e286df 0x2140d983590049 0x7540eb85a0804b 0x26542558a20810b)))) (q (q (q (w 0xd661aa832c8367 0x10d625581cb09fe 0x19ce39e88590edd 0x19d611f85590a7d) (w 0x47234ec1d50a49 0x2294221475781b6 0x16962d285828ec7 0x9f429788e904d1)) (q (w 0x1d962c185890a8a 0x21f61fd89a907fd 0x131c264818511ed 0x23ec18448f78982) (w 0x223e447830a91f7 0x9220b5c09f02d5 0x150c29e891d84ae 0x25461dd8542924b))) (q (q (w 0xeec29e82570a85 0x25a4124854292d3 0x24c449b49a98776 0x223e142888e926f) (w 0x130426381ab032d 0xb0c0a183089357 0xff449789368287 0x24de19b89aa925f)) (q (w 0x21d6276887509c9 0x14ca4e1c3370659 0x235c40c49e38466 0x2796119826491af) (w 0x27d61aa835107fd 0x131a0efc1df054d 0xffa015c02b005a 0x80c37d402d866e)))))) (q (q (q (q (q (w 0xf161ed83c493f3 0x23ba501c4cd0985 0x147a02ac05500ae 0x13f434f405789ae) (w 0x94c25b82b709ce 0x161c0d885830d5a 0x10f41db804c91df 0x139c276859f0972)) (q (w 0x14f429f82b7055e 0xd642c242af8aaa 0xd6612486ad0302 0x14f405388ef055e) (w 0x922157c5550a7e 0xddc12a84eb0566 0x95627d859b0b3a 0x1a7c27e82d70b39))) (q (q (w 0x160c3568253096e 0xaba159c5870362 0x29c12a82b30072 0x9562aa853f0a7a) (w 0x5dc0d685270a0d 0xcb41aa85850542 0x19d417384e70972 0x29c12a8359056e)) (q (w 0x6b601c853f0a7a 0xabe273837909d9 0x1ef4410806512b1 0x1f7c36787a90e5e) (w 0x1f9410689d68567 0x1e7216bc5090d86 0xb5c45843598a12 0x35c09382b306b2)))) (q (q (q (w 0x10b422280810946 0x131c19d868f12d6 0x704015819305f2 0x5e40da822b02d2) (w 0x29c15b824902fa 0x26ac1fa833c8567 0xaca16bc005037a 0x9240be81c103e2)) (q (w 0x70417580a7056e 0xde41c084f705ae 0x9240be832106fa 0xace05382af056e) (w 0x7041fa81f9098d 0x13941af8361009a 0xadc124817d0566 0x29c12a81ad055e))) (q (q (w 0x6b601c853f0a7a 0x19e03380710d65 0x19c39280630d85 0xace05e83ee80cf) (w 0x1c1216bc35f1245 0xe063ce872501b2 0x1ea439780d90e1d 0x23be231849689d7)) (q (w 0x139a491c0af119d 0xb9c150496b89f2 0x6c42c382530d5a 0x14fc29e80a7035a) (w 0x94e05e8960835b 0x1e9c00680090e81 0x3430946ad801e 0x1cb4007872d0012))))) (q (q (q (q (w 0x14fc4bc86948e83 0x237e46f85788d2b 0x131a504c2d10679 0x12ac2614a0b8956) (w 0x283e1ed83c2941b 0x166a2b6c9170ad9 0x13f427347758eea 0x15b42b549178372)) (q (w 0x15b627a85208ad7 0x281a48dc91b0fc1 0x12dc4e74a078a8a 0x332508c4b5064a) (w 0x1d02066c3fd136a 0x6e44b54a1383a6 0x2886285871a943f 0x1262513c41b0db1))) (q (q (w 0x252c24f4a31872e 0x136c4b34a338072 0x259e0ac84a489b7 0x28de27a8a39120d) (w 0x1a7251cc4cd0a41 0x143438d469d8a06 0x28f628687249477 0x1622521c14b0db1)) (q (w 0x15840d844298852 0x294627a859c948b 0x9b42c383b70499 0xde40d6853f014e) (w 0x27140d6424d89be 0x50436c49c58956 0x2c43a41418dee 0x294e0c6818b0492)))) (q (q (q (w 0x150c2ac89ad0e82 0x1d0252bc4ab0a7a 0x13542614a5d9382 0x2986285872e94bf) (w 0x1d042688a530985 0x13b40d981d3135a 0x1bda529c4ab132a 0x26e40ed81d90226)) (q (w 0x44e39a84ef0a0e 0x62c26184d1115d 0x14c25587410382 0x168419389de83b7) (w 0xcf4497835306ca 0x7440dc83c906a2 0x28c04f81db02ee 0x1c0538241048a))) (q (q (w 0x14c27084ab0e5a 0x14940ea874083b7 0x7024dcc4d10b42 0x1374531c17705ea) (w 0x1342ae82491372 0xd94193868f13be 0x273c270872d06a6 0x76c30983390676)) (q (w 0x28ea347c4ab00a6 0x92453187410372 0xcb41da853d0abe 0x184c19c868f06be) (w 0x1c94255872d03b6 0xf0a0edc2b700a6 0x184a347c33d000e 0x1a3a4dcc33b077e)))))))) (q (q (q (q (q (q (q (w 0x184a531c32d06be 0xc8419c89ef0782 0x150c4bc89b914c6 0x1cb4270805303b6) (w 0xd8c30941db8956 0x22ba0d2c1a50782 0x6944ef8a6589ea 0x1cb419183370672)) (q (w 0x12ac0ed82af09ce 0x27c497833c94cf 0x1372534c0070146 0x12a44e7817712d6) (w 0x156c53486130676 0xd8c1da853d0abe 0x299c196897909ce 0x12ac39681db055e))) (q (q (w 0xbc412183c894d3 0x25ac26e81130e3e 0x25e44a584e70e82 0x12ac39682af065a) (w 0x130c0c58a3a94d7 0x29ac0bb850709a2 0x293429e855f07ce 0x14028833d0766)) (q (w 0xcb4534872906ca 0x76c27382af14ce 0x1c94255872d06ba 0x14f42af8a5283b7) (w 0xc9c4bc83b3149a 0x6f451d43e78956 0x12ac0ed84ed0e4a 0xf9c31489de9477)))) (q (q (q (w 0x12ac396833b1372 0x277a1f3c1db132a 0x12ac196868f09f6 0x1c8422889a28c53) (w 0x28cc175828b0e56 0x1c7c0e0871d0db2 0x1cd4254823f047a 0x13b44ca81d309de)) (q (w 0x29942558979064e 0x28ec1f3833d0c52 0x2654399872d0e52 0x156c254462983b6) (w 0xc9c1da853d0abe 0xcb418088ae8953 0x74c396833d0952 0x12ac0ed84ed132a))) (q (q (w 0x13c1f344a98c52 0x13b431484a91242 0x111a027c4ab03b6 0x150c4ef80a30b2e) (w 0x25d21f3c3c10a7a 0x12a636c84478822 0x21d41238543073e 0x1d040c6818b0e3a)) (q (w 0x13b44ca81d30aba 0x21d2314c5450956 0x25d438e819105de 0x277c1cf86d90822) (w 0xf9c02685450c52 0xb443938a3b0c26 0x13c19183370672 0x1cb439981db132a))))) (q (q (q (q (w 0x74c52e404f8956 0xce40d2899509da 0x155c2558321069e 0x284a0edc04f0ab2) (w 0x273c157899509aa 0x26e40ed832d14c6 0x15642ab84ab0e5a 0xcc52b41db809e)) (q (w 0x74c3a084d50986 0xf9e02784ab132a 0xf2401982450c25 0xaec45746298986) (w 0xcb415783e706f2 0x13c2ac85570e5a 0x287c45743798956 0x297425581770c52))) (q (q (w 0x150c1bc834f09a6 0x13c255855903b6 0x14fc11e81ac83b7 0x298a1f3c4ab06f3) (w 0xbd42c388750396 0x14fc053824904da 0x6b2136c4ab0a7a 0xce41f3826d0486)) (q (w 0x14fc4dc80a70c26 0x12ac39681db0a7a 0x93429e41db809e 0x139c27683630e5a) (w 0x12ac02781db0376 0xb441378588849b 0x155c196834f09a6 0x1d040dd82af049a)))) (q (q (q (w 0x76c396823d138e 0x60a126c4ab009e 0xd3c269818385e2 0x9244d682af065a) (w 0x12ac39685570ab2 0x13c0ed800b000a 0x12ac12681ad049a 0xcdc0d2424d809e)) (q (w 0x1cb427682af065a 0x25e42a181db000a 0x27020d2c4ab049a 0x22bc27b832d11b2) (w 0x1d0426a84c3034e 0x69402981bb132a 0x93429f89790ab2 0x12ac396804f03b6))) (q (q (w 0x13dc267832c809f 0x137419081b2834b 0x15640edc55d034a 0x1d0411e853f12f2) (w 0x6f40dd89951356 0x6ac396800500a6 0x13c41d84ab098e 0x29c0c98612849b)) (q (w 0x19d429e853f0382 0x64c0e0426d8ab2 0x14fc053823f0c26 0x157c0ed423f8a7a) (w 0x13843a0826d047e 0x131c0d5872d03a6 0x934027883b0956 0x64417781c083b7)))))) (q (q (q (q (q (w 0xf9e51e871a8673 0x184c1df84a90e4d 0xce438e83e70326 0x157c2ae89df073e) (w 0x9b411f87330a8a 0x12ac263872d02fa 0x184a11fc24d009e 0x9144d5424d8cf6)) (q (w 0x936263824d000e 0x6e438d852514c1 0x76c11f8741039e 0x20ec25584c70356) (w 0x299427341db809e 0x92211fc4ab03b6 0x9b60be819105e2 0xc8c2b8853f1442))) (q (q (w 0x20ec26381ab09ba 0x141c0be872f009e 0x76c273823f055e 0x155c0d644a98956) (w 0x13c41d84d3065a 0x1cb425581db055e 0x93402881128c27 0x1ca430982430e3e)) (q (w 0x14f413683b507be 0xcb42ab894b12f2 0x141c0be84a909a6 0x13c263883b0e5a) (w 0x13b41ae82af09ce 0x14611f84ab03b6 0x102c14580b311ed 0x1c7424f872b0db2)))) (q (q (q (w 0x8f429e83b30e4e 0x252c0e589790abe 0x25ac0d287330e82 0x6ac3968051099a) (w 0x139c027883b098e 0x25e2028c4ab03b6 0x25ac0d287410482 0x20ec26381ab0e5a)) (q (w 0x12ac0ed84e7009e 0x155c426411380a2 0x134c196423f8646 0x1d0427e823f13be) (w 0x1cb405382410a7a 0x13c41d84c70356 0x12ac0ed82af09ce 0x15c2028c11300a2))) (q (q (w 0x141a11fc74109fa 0x134c11f817d0aba 0x14429f8979065a 0x76c27382af0226) (w 0x13c41d84c70356 0xffa027c72d0956 0x104436f405184f2 0x102c42741138f5a)) (q (w 0x1bcc206880c83b7 0x212c3f441db83b6 0x1f520edc1db0fe6 0x247211fc6e5081a) (w 0xff429e809f04ea 0x90e4bc80390766 0x1b62126c04f0e61 0x1364293426d8166))))) (q (q (q (q (w 0xf7e094877c84eb 0xf8a254c4fb0b41 0x128a10dc21b0442 0x24cc252422188de) (w 0x184e038878487c7 0xcb20a9c1530f0d 0x108c1c545678ace 0x11c62ad84708717)) (q (w 0x1952314c00f0d3d 0x12e40d24325864a 0x195646989de834b 0x1a2a1d6c3170759) (w 0xce413d46758966 0xc2dd80728673 0x16ee3d386ac80e7 0x15c64bc85710a7d))) (q (q (w 0x149a33dc0af0dbd 0x12ac4e6468b8432 0xe6436a469f9076 0xe6438246ad8fca) (w 0x12e44f7471b8d62 0x12dc25c85208e5b 0x130c16884dc8efb 0x3ce07988dc9097)) (q (w 0x139c27280530381 0x186030807a909f 0x237203dc1490db1 0xabc2834149859a) (w 0x3c32b48f789ce 0x195e40c8009001a 0x12240cca09098d 0x24ca2b5c5030ad6)))) (q (q (q (w 0x3c0b6491d8902 0x25ae25a8009001a 0x15ba4bac00f02cd 0x151c40e456f87ba) (w 0x116440049a39042 0x151c3ca49ad8e26 0x27364db87869373 0x26d24e7c3bb0a79)) (q (w 0xd8c4f549df8776 0x10041a7892c93d7 0xf842c3492d87fa 0x14142924a098ac2) (w 0x10dc50385928a0b 0x284e1198266940f 0x287e14b829b12d5 0x2886007800902d1))) (q (q (w 0x3c00680090e8d 0x16642904a3b8fba 0x88c13a45998b0a 0x1584460832c94a7) (w 0x1404504832c9183 0x135c460859d0b3e 0x23062b988d70a4e 0x14762ce851d0b09)) (q (w 0x2302504c0d90e11 0x13341e4451d8a3a 0x240b4890294af 0x29764b5800f001a) (w 0x294c28e84bb0ac6 0x14da28ec8c1043a 0x235c52e453785d6 0x147416d82dd0ae6))))))) (q (q (q (q (q (w 0x235e2aa85849183 0x1662504c0e91411 0x1474460822309b2 0xa640ee8a568447) (w 0x88c14e829f12d6 0x88c14f829d0a6e 0x14842c080488533 0xa6416e821d0446)) (q (w 0x2bc373404989ea 0x243a94223817a 0x1bda14cc00d001e 0x54a070c0e101d2) (w 0x4d436441538446 0x34008429d8262 0xa6640382988023 0x20a228ec3bb125d))) (q (q (w 0x20a2290c35106aa 0xcb448c894b097a 0x110c49889210a42 0x2f413445218776) (w 0x160606c83de8a6f 0x1baa2ccc16b07f9 0x4cc18347538266 0x11c0db48c1850a)) (q (w 0x132a48cc2a70552 0x18c46749218696 0xe944f14a538406 0x15442fd868c93c7) (w 0x160a11cc24f0472 0x9222a8c4bb096e 0x54c50c45fb8016 0x19dc279468d8f0e)))) (q (q (q (w 0x19de22d862a89e7 0x26ba4c3c293130d 0x116c31649af859e 0xd8c2764a5788be) (w 0x264620b899094bb 0x62233bc45f0ced 0x5c40c44a618336 0x8cc4f2801f1232)) (q (w 0x298e42388871426 0x1c9a532c01f0311 0xa042d74a6782a6 0x4cc37342818512) (w 0x29a60bc82488513 0x15c2535c1b91175 0x23043734a6d82fa 0x29c64238a6f8c2a))) (q (q (w 0x1612539c0e50b45 0x29c41534a75899a 0x14fa538c7f10466 0x62c52f4a778956) (w 0x291a53cc4ab14bf 0x69429245e38bc6 0x7e40f884c31096 0x5e42ac855f0956)) (q (w 0x12ac53c85708abf 0x6e42c5855f0e96 0xb143c38a7114ee 0x1e7c0da87270f6a) (w 0x149c0fe83048abf 0x6942c886ab0c3e 0x13bc29f89790a8a 0x291e16288bb0956))))) (q (q (q (q (w 0x291c2558a6d11ed 0x228e3da858b1146 0x13e43ea85090fdd 0x29e40d685590e96) (w 0x228e45188bb0956 0x298a1d5c3ab0a69 0x11c2d585ed0be2 0xa9c154801f016a)) (q (w 0x221c42382651426 0x1d243e38a6f0466 0x13a2523c7f1058a 0x291a531c4f706be) (w 0x1c9c3c387b511ea 0x1e7c2af81dd1146 0x15602a80788abf 0x228e2a189790785))) (q (q (w 0x281a2afc2f90abd 0x157a47ac8ab117a 0x2434460455f85d6 0x1e1c3738153050a) (w 0xb142af822b140f 0x157e393879f0f6a 0x7ea523c0b90b45 0x1740c28a6d836a)) (q (w 0x211c08f8263054e 0x29be30a8207110e 0x188a2afc2f90abd 0xf5c0448019068a) (w 0x12642c98371007e 0x41c08e811b092e 0x16cc32f86a10212 0xaa430788470ba6)))) (q (q (q (w 0xfe16680d908c6 0x157a044c0650fa9 0x69c506410785d6 0xb8c3a54345835e) (w 0x13442b6437185c2 0x174e28185248abf 0xb42535c4fd14d5 0xdc2538c18b0956)) (q (w 0x1fca53bc7f5068a 0x167c2a285550c22 0x20c43f3847914ee 0x185430c8207106e) (w 0xa143fa87e90616 0x17453647f383fa 0x81c08e82ab14db 0x12a41964a77908e))) (q (w 0x156c2ae874b14e2 0x1d2a2adc7ed0b3e 0x2141a28371133a 0x1c9c3fa87f30906) (w 0x858f0e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(16,14564114486),(18,1049435480939176076),(21,15167774855),(22,118761685852310),(27,693282995252667918627511648273),(28,133605831155925),(29,1425454),(31,20771215915279992755492794126762762269),(36,139104932995265),(37,1715924790516842528),(38,9003105606939157643476),(39,16308748318),(40,972895730301067431),(42,203543699298603833271004418297796624095009789440016390),(43,136905372827849),(45,76473708765682324488224968),(48,673463562802440916150167601159),(51,86871082655759),(57,1582191371073917348503010435743750),(61,711622069653323793),(62,16980582641),(65,29319845736440270149648410),(66,22198942544454306339754018412931509867821582721046),(68,963817601337794575),(72,100067235717174),(76,916177787583101432530488442964),(91,8296213655892576140887563882840074),(95,9335169527061703000269),(99,118761685508231),(100,10588994098295986184221),(102,7969961829223346978962),(103,37783211944482009621430304),(105,16107618358),(112,711654509138894875),(119,707150362641645626),(121,12802603403636021887036),(131,7896044233145682206806),(133,1026942225773822109),(137,1116994968142667834),(139,118761685926089),(144,8929215044004330766538),(145,118761684885527),(146,1135039062661112010),(160,711654509541335070),(161,11806208973588706598929),(164,114852565094406981989916701),(169,117659958239255),(178,2900067),(179,91819019944070),(180,94018043199622),(181,98416425255046),(182,124804368777350),(185,14905419600110310195234),(186,95117554827398),(193,9187523508080217645238),(196,1324083581899038726),(203,819750800968704134),(210,132507057856724),(214,1121530463943147702),(216,136905573990569),(217,1135040712867938506),(219,1342097980676988938),(224,837765199746654346),(229,16309231829),(237,136354475982937),(239,94902890714777104454901799),(250,100067437764751),(258,4612208486017445355549),(259,3383583),(264,2271877479334687806636249575604240),(269,7121262966551994310710),(272,123709756276893),(273,117651435413527),(283,284753715345052498618726211606),(284,36272091640008663909163026),(285,11289920815357093109778),(287,117654254461006),(289,1094498968695120058),(292,837769598330101906),(293,7564079388915934544008),(294,10604134430),(296,100059853537310),(297,26296202859679909463449614),(298,1139547611231699126),(302,1819479540909793286),(304,124259579682955),(310,711616573571579927),(312,1121529914053034158),(314,136905372336297),(320,123617129618052973334986786),(324,963817603619627039),(326,11806208973589042167833),(330,792356585627828931104357138464),(332,1008905284121591904),(334,1008885483583037465),(343,15168282794),(345,12617969311018801094687),(349,16712081644),(360,15168250022),(363,123709756645530),(384,132506319544525),(386,11806479192865622130736),(392,247603725590029681966163705866),(397,29319845722928921511723030),(398,29319808829428677921341469),(399,14794739153262386675778),(402,9298280542513911234761),(410,1468216364308684806),(412,55617340012339222881157258),(425,133606502277338),(428,12483174458),(435,132506990272683),(439,29319845736440270149992480),(440,9335016375532414804054),(444,1121530463943147701),(445,1117015867454554311),(448,837756402579128347),(449,37782916796576829731733536),(453,8412728729038447386839),(461,120960977551507),(462,12987016787981636993041),(465,9187564043776204480729),(469,7505328435577908255056601729613842),(470,282280555275775397087943393298),(471,12470512453668838203410),(475,1121521666105204940),(482,1089992620221554834),(484,1044959370579132584),(495,10551785325185745502233),(497,1026944424528674976),(499,11678236702),(502,12618090910408166268998),(515,122408203798455938494070850),(519,123709555318987),(528,8338851670303486361755),(532,1121528813937426601),(533,1121521666642092236),(538,1094500068340973772),(547,4464634531228745654297),(554,118761685434503),(562,2028478672963555933725056765018140),(563,113652309244507547402698824),(568,1139544312226996437),(569,139102986518701),(571,136903627710614),(578,1139536064882999453),(585,136354476007629),(590,136904366022857),(596,139102986543292),(613,1621357445551554600),(621,132506319397033),(622,1117024664621220008),(629,8855274911783164182555),(633,1819515829424324652),(639,127558517203158),(642,132504909906093),(643,1135039063399170220),(647,222108865642542),(652,931027628072796158036596424736),(654,8966144560948835467414),(656,8966167083895043580058),(657,1139543211306008777),(667,11437373169657520111647),(676,13872496542212319518776),(680,16711983320),(681,2515308503280075497729613917339700),(685,626471110239475273939618725974),(687,139104395591849),(691,9335156008563756302517),(692,708168201471382084932696539167),(693,76473708765689468830515373),(694,139104396050608),(695,1135041812513841332),(696,9298276039463032750258),(704,10551803352778528759833),(716,7969961829223145488518),(721,14351864145614343323654),(722,76171514204269013838307544),(723,14499438098204019736582),(724,14315123789751604543522),(725,14942159955973048975366),(726,15089733908562725388294),(727,15089887040847405711394),(728,3449143),(729,3514655),(730,3547451),(731,61357597517900201402712124),(733,837768498281513018),(734,3481873),(736,127558516859049),(740,3449113),(741,3514649),(742,3547417),(744,3416349),(745,139104395591853),(746,2629919),(750,120960977616923),(751,3547423),(752,14499591230488700059682),(753,277331515718200797126260490274),(754,14499591248083033849922),(755,309521584070535900715809177632),(756,990912324880752787),(757,3186983),(759,16175136973),(761,3383599),(763,3186995),(764,76171514204273961640632536),(765,837769598330101899),(766,13651153631026661179442),(768,29319845686869884500394006),(770,3547447),(771,10551893412126692425745),(772,3416379),(776,13872496542762679066649),(777,819684822149750799),(783,3547457),(784,3187015),(785,2028448957264014187361744988487686),(786,1139543212178481356),(787,1139543212178546909),(788,1026919683100868776),(789,14942313105852063088706),(790,15052993570294320398402),(791,1080944184179867760),(793,3383631),(794,1089994819580379341),(795,3481935),(796,3187027),(798,702641815480746012),(800,9150593972441799458873),(802,3449175),(803,3514711),(805,73752592532275843088703636),(806,2842911),(807,9335115476166841434269),(808,9335169527061367455956),(810,9298276039463033012434),(811,1116991675178483832),(815,3514721),(816,3579064710499651502097),(818,3579060201952221806617),(822,72844901912760708811284618),(824,139103322202328),(825,601707171482019217629267410998),(826,297140974714950986839901093940),(827,122408351372412926619615298),(828,1666526483470770226),(829,837701420219359255),(830,559614792036530726736619724938),(831,1094498417932353582),(832,3383667),(833,3416435),(834,3449203),(837,132506721837201),(838,4340886300115547768789208360280090),(839,8043744303020015943879),(842,9298276039463032791218),(843,1292566082363998234),(846,139104395698349),(847,133606233784520),(849,29319845686869884500393998),(850,11806208973589243494429),(854,1134986279256858705),(859,36573216146123571549315086),(860,11806479192865622130720),(892,136905506873545),(893,11806479192865622065184),(908,132505983885488),(909,702640713217220636),(918,125909249769676),(923,1139547610493149365),(924,1080959577744744497),(926,819735405792378934),(928,810742502202261534),(931,80273610948686),(935,1134987379708313724),(937,1008859097451470879),(939,10551947455322220896270),(942,139103389311181),(944,16617053857906804222948496783695994914),(945,9335079442422691332250),(946,5050894460773731803735194545209366),(949,1139547609419415733),(951,1094498968963268755),(952,75264524164654729448087584),(953,1139540462862180509),(954,139104597278893),(955,309514329630174497402702397472),(957,139102986281117),(958,16175112368),(1036,124259176595590),(1044,1094495120471548102),(1045,1445673074652561430),(1046,14315123807345938333762),(1047,1117024664016519257),(1048,10551947470165694996502),(1049,29319698112935438443741216),(1050,1292568830941724704),(1051,3449209),(1052,3088705),(1053,16309354694),(1054,3088737),(1055,36574286124865180886564896),(1056,12986944725439260139551),(1057,2892063),(1058,3088695),(1059,3383611),(1060,1139547611097399465),(1061,1117024664151195814),(1062,9150679567226086424774),(1063,1062973769357050028),(1064,8855419025868775497821),(1065,86441553801713007995387935),(1066,8855139778499468304443),(1067,10551947470165694996494),(1068,1094477525801844870),(1069,11437526296992653131814),(1070,851278747542053002),(1071,10551974489564368805902),(1072,16980516969),(1073,2629947),(1074,309514328670813196232205615135),(1075,16980517096),(1076,1139547611231568050),(1077,19647258394216945615552526),(1078,7084346957107501006992),(1079,12952387614),(1080,2892097),(1081,1445708812874547232),(1082,1017924578943811722),(1083,309521584070549411513952895005),(1084,1139536065151606984),(1085,3383643),(1086,972895730300936330),(1087,1562782060006162458),(1088,2580767),(1089,29319845722916825407553568),(1090,1139536612692541596),(1091,3383607),(1092,36574286156372784414244886),(1093,1121520016703463627),(1094,2629943),(1095,19647073926779507122053142),(1096,1414228693312036890),(1097,12654984380961251581974),(1098,1292563883072208918),(1099,16980418780),(1100,2810143),(1101,26599578080260235488083990),(1102,3383639),(1103,130306826453197),(1104,1292563883072307222),(1105,8966135553199758000274),(1106,1139536064883155144),(1107,9150593984536427307062),(1108,16712081613),(1109,3416445),(1110,16980418748),(1111,16107421726),(1112,12885827648),(1113,16107700288),(1114,1139547611231617208),(1115,1121523865061089449),(1116,1139547611231699122),(1117,16309387434),(1118,3416411),(1119,1544785255830536218),(1120,11806208974138932191257),(1121,139104597016749),(1122,76473745632148873740386504),(1123,1134992872366907451),(1124,8412701696994047139994),(1125,12885426223),(1126,12886327360),(1127,19647110820264355939139598),(1128,103375185250551454533009480),(1129,16309330130),(1130,16174620839),(1131,1139547611231748280),(1132,132505715417264),(1133,11326598117525976858630),(1134,14020088512500852293692),(1135,36574286124867380446691360),(1136,3039547),(1137,1715907196183052320),(1138,37783211921949166198521888),(1139,8412701704141611303112),(1140,3039543),(1141,1855518784631537696),(1142,9298280542513307254996),(1143,12987070831177165439005),(1144,15167873163),(1145,9298275992726473170974),(1146,1032515441575152628765896966170),(1147,1135039062660710570),(1148,136343804387383),(1149,19647258443765338347929626),(1150,8265136760399987286172),(1151,6863008486290155315225),(1152,11806461178466844147744),(1153,139104396001450),(1154,66525688438839),(1155,139104597450972),(1156,7084261359569871495198),(1157,13651108582383788974135),(1158,1445686270402904086),(1159,139104060407989),(1160,11585073225236054728730),(1161,16175169737),(1162,10551929453568162258958),(1163,139103388950701),(1164,94911671369464737698267180),(1165,1135040155125456974),(1166,8412728729038313152669),(1167,9150449786876590481433),(1168,1621357445551693864),(1169,160949132097932079029763121166),(1170,8966135548799832473746),(1171,123709756686541),(1172,7084252354570109820987),(1173,1094493471136735379),(1174,8412710711340798935190),(1175,8412701704141543784598),(1176,120410617782426),(1177,1026944424662982860),(1178,123709823377565),(1179,8338896705749735817350),(1180,1026940026280837319),(1181,1026942225236975816),(1182,132506990420137),(1183,1026944424931451080),(1184,13872496542762007986201),(1185,139104060383445),(1186,127556637876359),(1187,119311374540934),(1188,1094495120471548054),(1189,133605831188693),(1190,1094498968963555482),(1191,127556637827241),(1192,1094498968963571890),(1193,29319845722898681519357974),(1194,10551929440923711389721),(1195,27808651491856696322809878),(1196,309504657042854804172140847118),(1197,123709823656081),(1198,16376553682),(1199,1292566082363932698),(1200,16926990841650492131688462),(1201,3039575),(1202,36574286084320138514333728),(1203,123709555220625),(1204,1094498968963571893),(1205,124806650757288),(1206,16712081584),(1207,29319698144468883111936022),(1208,16174096433),(1209,29319698112917294823981078),(1210,68915413320611904489603206),(1211,10551803340134145040406),(1212,133605831123122),(1213,68916704768357243251392650),(1214,702640708921843736),(1215,12618090910408166268950),(1216,1950088878576943126),(1217,309521584070535900715876286496),(1218,16926990841650492131721238),(1219,11806461196059701379097),(1220,26599578134303431016497166),(1221,26599578080272879938953242),(1222,284753715345052483775252078606),(1223,132506319249577),(1224,12987052816778052313120),(1225,136904298954967),(1226,16309387466),(1227,16309231817),(1228,16926990841650492131713038),(1229,10551929453568162258970),(1231,8892375604000712196296),(1232,309517654212968340240143351840),(1233,9298249016208954138736),(1234,1121523865061171369),(1235,76171514204269013099806900),(1236,73450582456316567458594962),(1237,1017922379652120710),(1238,9150566931049000927325),(1239,123617277192009961460531234),(1240,129757540491469),(1241,37782510927659966457446429),(1242,118761685926023),(1243,1116992769119412278),(1244,9150404784419448447030),(1245,15101296673),(1246,9150404751430072582169),(1247,16309108906),(1248,136904366031017),(1249,1026938926769209543),(1250,136905574211769),(1251,136904365760681),(1252,1121529913046130869),(1253,123615100291544634567647238),(1254,1117010367546597430),(1255,1099011914909573335),(1256,136905574195416),(1257,11806479223652350337056),(1258,1139547611231781084),(1259,37781330205425513064038426),(1260,1026944424931295389),(1261,1711502556964552764),(1262,12765561280205473407007),(1263,1094495120471548039),(1264,1026944424595751069),(1265,111829918476942290041921591),(1266,11437499272096421175334),(1267,127556637827247),(1268,3514715),(1269,120410617634955),(1270,11437373169657520209951),(1271,129757540466892),(1272,1139544312227045589),(1273,819684821075894287),(1274,128107534688406),(1275,15101239456),(1276,96718677547955175890878481),(1277,9335151509363786260680),(1278,123708816728209),(1279,36573843362462369216593952),(1280,72846488039968136470396960),(1281,136905372745894),(1282,127557778874534),(1283,64684246351570797232275487),(1284,981870484633411611),(1285,16309076134),(1286,16309354662),(1287,995415378779332754),(1288,1876182),(1289,11437499272096421175318),(1290,1292583676697788442),(1291,1292568831210225696),(1292,284744042757759830836367278102),(1293,1121528813534757064),(1294,1139544860908806301),(1295,1121521114201645228),(1296,8412526040113959207050),(1297,1139543212044271820),(1298,277331515718236839119298248748),(1299,711635268088307742),(1300,10551893412126692392977),(1301,133606837772489),(1302,277330306792363168098576302114),(1303,7626953570371634206016490371997718),(1304,12987016787981905813536),(1305,133605831221461),(1306,12765709898993713274909),(1307,139104395952309),(1308,136905372827824),(1309,98967590600782),(1310,10603585566),(1311,132506990485703),(1312,8929206035155875692742),(1313,711622071800832030),(1314,1139547609419653289),(1315,963137299869344482792256454666),(1316,132506319397062),(1317,9298276039463167230162),(1318,1139544311555875029),(1319,1089990971088363721),(1320,139104597450940),(1321,19647110815760756311769105),(1322,1139544311555612853),(1323,123315045737123898500644930),(1324,120960977158283),(1325,120960977182859),(1326,124259512172683),(1327,136904365695145),(1328,1324085231569133574),(1329,132505849667754),(1330,1324083581899038743),(1331,963870386419318807),(1332,837769598262911122),(1333,139104529801389),(1334,792729752825061391),(1335,436951805691962506513655571898978661556246),(1337,963137300016918435382201303046),(1338,136905574195384),(1339,8377070974098597536367892620369946),(1340,136905506545833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505101,get4 s2505101 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505101 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39400d85ab04b9 0x221c53b885f04d2 0x62c30a8231040e 0xdc44608a070332) (w 0x1e7c3a487c7057a 0x54c08387f503ba 0x6663c386e7050a 0x1b12118ca6b0ab5)) (q (w 0x47c25181550112 0x23043f48615040e 0x1e1c11882bd0332 0x54c37381070fea) (w 0x1b9c3938153010a 0x76a042c79f020e 0x10dc24b839f10d2 0x175c10388bd0cb2))) (q (q (w 0x1f9c3f480e91062 0x21422584790906 0x1c9c3da879f02a6 0xf7a042c1070fea) (w 0x2302044c0d9040e 0x1b9c16180890c2a 0x2143da87270e0e 0x16a2042c7870f3e)) (q (w 0x2143f840898bd6 0x1e1c3cf822b0466 0x7f44868302810b 0x1b9c142872702a6) (w 0x29bc46041998f0e 0x1b9c3c38153050a 0x16020ccc7270332 0x1fd20edc0d90d2e)))) (q (q (q (w 0x1ed40cc82bd0462 0x8c63cf8107010a 0x14cc1cf85dd0d19 0x20c43f3859f0a8a) (w 0x180c2ff85b30d06 0xaf411887f11426 0x1b9c0a982850332 0x41c3fa87870f3e)) (q (w 0x66604287270f6a 0x10c1e583690c45 0x125c24c80b50172 0x47415689dd086e) (w 0x211c43d865f0236 0x3a430a861d040e 0xb041e587608087 0xda421b8263092e))) (q (q (w 0x1964460828d0616 0x10c30088bd0b62 0x255c2eb85d9040e 0xcfc3f480e91062) (w 0x11e424284830fce 0x1d243f687eb0f8e 0x76a021c2850896 0x54c02187070586)) (q (w 0x1e7c04281990dce 0x1ed408387f50f0e 0x1ed439382890e4e 0x2162aa859e8087) (w 0x2442021c2f90085 0x10a083c615108e 0x14343ea404385d6 0x10e02181998eda))))) (q (q (q (q (w 0x149446c837d0659 0x8c60718a7283b7 0x125212ec0b5148d 0x10ac2524263882e) (w 0x128c19fc4810607 0x9562558254868b 0x5cc0b2854b0a61 0x22942cf43718cce)) (q (w 0x156e27a8524892b 0x23d20edc3e103b5 0x10a2aec45101d2 0x15722f5c19905ea) (w 0x13a22aec0e91122 0x2952346c1cf03ae 0x134443346978956 0x1b16267852689a3))) (q (q (w 0x193a1a7c34f0989 0x9143b7464f9226 0x1c1e14386fc8dcf 0x20023a4c8db0475) (w 0x15e23a5c82708a2 0x1d8634883070b1a 0xe00185cf01d5 0xfca075c5d50239)) (q (w 0x1d222e7c313062e 0xc2a04ac163012a 0xa0e14181638416 0x1d2605e88a11335) (w 0x21aa3b6c4510b25 0xb54382476f80c6 0x10241ca896e8f0f 0x80c3b743318662)))) (q (q (q (w 0x1f5628687d88edf 0x254a3f4c3a51469 0x135426247eb81b6 0xf841aa842c8fdb) (w 0x1c721aac5870b0a 0x26f436e442d8c26 0x247c370461391f2 0x54c13647f391f2)) (q (w 0x34510426d87d6 0x1fae22987ea9123 0x1f7a450c8991229 0x13a246cc50d0a16) (w 0x8942af48db86c6 0x23d628688d91476 0x23e638780db0ff9 0x1176230845d0c59))) (q (q (w 0x118613581e70559 0x185415581e10611 0x24362eb82070c12 0x215c0f281e913ad) (w 0x247e16280e9121a 0x12ce25984af0ae9 0x1622430c8610f79 0x2f43c44953899a)) (q (w 0x26bc52b47e78fce 0x24007801092af 0x267612b86288023 0x3d607a80f10e8d) (w 0x98a060c5c50181 0x102c2bd4263872a 0x1c1c38945c5850e 0x1e1414387e28e0f)))))) (q (q (q (q (q (w 0x24007863c8e8f 0x3c317463d801a 0x14d24d7c00d0012 0xaea4dec233074a) (w 0x73c44849d78a02 0x25aa503c1af13bb 0x1c7a16dc2dd05b6 0x25da510c79d00e2)) (q (w 0x16c42304a47825e 0x11862eb85d90c12 0x29ae377814b0f79 0x29be09d81350dc1) (w 0x1b5a521c13b1485 0x5060a08135025e 0x26ba49ec4f51279 0x106c3f149af9026))) (q (q (w 0x1b340084a718dca 0x1bd420d88268023 0x1c1423187e48d9b 0x1ee09c807a94e7) (w 0x1ec35981350d5d 0x29de31488b880f7 0x200a53dc4f5109d 0x25d253ec7af01d2)) (q (w 0x1f5a4bac00d0012 0x46c0388a2101d2 0xb744614a21823e 0xff41bd840085bb) (w 0xc41fb894686f7 0xfde06d87a08063 0x48231ec70d0c79 0x1c36193835f024a)))) (q (q (q (w 0x230e377840d0fdd 0x9b2290c4b70a41 0x5f42b5426d84be 0x251e2588a248ad7) (w 0x1dba2f1c4b10bc5 0x4dc529476f826e 0xfe097803e944b 0x1faa0edc77d03b5)) (q (w 0x5144d9477d825e 0x1c36180870c828b 0x159a3f5c1d31121 0x604452859f017e) (w 0x294e0e382a69367 0x10be25289f7085d 0x27de3d084590dfd 0x1ca436381310dd1))) (q (q (w 0x1ac609886b08d8f 0x1c3a4bec97d0db1 0x1ac253fc72f0252 0x2062358c97d0252) (w 0x24006800f02ce 0x3e23684a28013 0x1e7e3cf840b0f45 0x1fd6407840b0fe9)) (q (w 0x1c2a40cca7f0ddd 0xeec21f4a7f8252 0x2a0e06c82a89503 0x45c1964a85859a) (w 0x52622c8148822f 0x2a1e251822703b5 0x18a429f4a89894a 0xb742ce896b0972))))) (q (q (q (q (w 0x1bdc09e86b285bb 0x202209ec6b112fa 0x18a640f87ef0816 0x1ca2358c79f0f59) (w 0xe723cfc0e11412 0x5a447b41398272 0x29bc5218720873b 0x1144025876c92fb)) (q (w 0xe7c225831a8097 0x297218dc449088a 0x20dc28c476d837a 0x1466331865d0c3e) (w 0x126c28d851713fd 0x11e422145198a32 0x297623c871293ff 0x15aa0b1c29102c5))) (q (q (w 0xa4653d890303a2 0x29ea545c2f50075 0x33a546c90303a2 0xea067c2cd0a8e) (w 0x9641724a8f85f2 0x28c05285429523 0x2964a584888147 0x27ea244c1330dc9)) (q (w 0x150a4fdc32109f6 0x147a549c245077e 0x10fa54ac4b70972 0x238c2c84a9786c6) (w 0x2386470891091c7 0x110c1fe809d0199 0x9b61368a66819b 0x23540f98027032d)))) (q (q (q (w 0x133c29384c506b6 0x21164228a1286b7 0x16c49983bb124d 0x1b9244bc41f112e) (w 0x5d41ce49278822 0xb542a388e482eb 0x5d60b68174873b 0x20a252cc0fb14b1)) (q (w 0x133427f49c39386 0x2a6614586ee94cf 0x10da3f9c7f30f01 0x19436a4a9b81d2) (w 0x20c43268a9a953b 0x1bac14e872a953f 0x4d4377407b80f6 0x1b840948720853b))) (q (q (w 0x4cc36b41298e02 0x2a8e0a784a49543 0x12ac1be894b0919 0xa4c372448d86a6) (w 0x20aa553c7e3154b 0x1cb2415c8c1015e 0x143401d472d896a 0x1cb451589d89553)) (q (w 0x2742555c48d0902 0xbe45544aad8ab2 0x12ac1be80a4955f 0x2aae55580a586a6) (w 0x21fe074887f1535 0x1c6254dc2eb0075 0x922346c3770d1a 0x136445b471985d2))))))) (q (q (q (q (q (q (w 0x45e4698116916f 0x4dc357c1330d5d 0x4941cf85b69563 0x12ac277894b0caa) (w 0xb142dbc44b06a6 0xb143de4ab38f66 0x2aac55985b70a12 0x12340ab84a48b6f)) (q (w 0x1f5a2dbc0a50b6e 0x2aac559c7fd0a12 0x12e44ec45b78b6e 0xd4c37c848d014a) (w 0x18242ae45b78b6e 0x961bf80248abb 0x1f9255ac1570689 0x16dc55bc8210a12))) (q (q (w 0x142441045b79556 0x234c1fa84c09557 0x123448e84b5096e 0x4b455044b78b6e) (w 0x1c661df87188b6f 0xd6a25bc4b70149 0xcdc550c4c500a2 0x27c2a14ab9899e)) (q (w 0x1caa55dc3fd124a 0x1d4e4be87b90ea6 0x1b1244ac8950235 0xbdc49b4abd8432) (w 0xdf452682f9065a 0xd4c25580c70972 0x2a7a49bc4b7018f 0xcdc1cf83ff0156)))) (q (q (q (w 0x2934196804f022e 0xd4c25584b906fa 0x24dc027c4b70896 0xdf4526848a822f) (w 0x202254fc3530956 0x1f645158abf8a12 0x1e2414388949583 0xffc0c280510156)) (q (w 0x2004255833705a2 0x120c49b87291412 0x1fec3db87f710f2 0x23f208bc4b7022e) (w 0x2a7c25b47fb8642 0x1e2247ec1170922 0x14433180ab1302 0x28c411583ff030a))) (q (q (w 0x1ff429f833705a2 0x13d42cb87d7090a 0xd4c255804f0972 0x16a2027c4b70896) (w 0x24dc0274981851e 0xd4a027c11711fa 0x129454f411789ea 0x23f60278127096e)) (q (w 0x120c4038ac10909 0x25f2403c4b711fa 0x12dc0278807018e 0x22d42aa89c4809f) (w 0x14fa027c4b7009e 0x60425a88d30e32 0x12ec19640c790f2 0x31e23d847f018e))))) (q (q (q (q (w 0xb441ff802f1355 0x236223dc4ab066e 0x13c175803b022e 0x12ec16e404f896e) (w 0x21e208bc18102f6 0x1fec218417b8846 0x22140bd82dd87c2 0x12d615184b7009e)) (q (w 0x1f6238cc8550f79 0x10c23fdc8090a12 0x120c02783e1132e 0xc2a218c4b7096a) (w 0x108c06344b58c26 0x12dc027843105ba 0x265c24240c78546 0x12dc06382df022e))) (q (q (w 0x2a7a063c431009e 0x13c06384b7084a 0x121c3968484822f 0x13c0638427022e) (w 0x4fc37b404f896e 0x31e09485b70db2 0x16ea08bc7870fc9 0x1fb2094c21f044a)) (q (w 0x64c263418b8316 0x2ae44ec421f8676 0x123405287a7123a 0x14243d44225809e) (w 0x13c3ce82250547 0x276216ec2f1044b 0x1cb4177891d08f6 0x123424082dd044a)))) (q (q (q (w 0xb7605786ee844b 0x2252052c2250149 0xb441ff81850156 0x36c09684ab066e) (w 0xa1c3d082f90e3e 0x1dfc3ce8aa90f5a 0x21e437c87990dfe 0x29424187a702f6)) (q (w 0x14343ce417b809e 0x10c601d804f044b 0x2920bdc17b05d6 0xa8a0bdc17b153e) (w 0x1e9c242879d1456 0x13e0bd80a5009e 0x12920bdc99708f5 0x5ec196415182a2))) (q (q (w 0x293423f84b905e2 0x2942558a9f06a6 0x14243c8447b809e 0x1214178817a890f) (w 0x11ec02782d9115a 0x25ac53b404f814a 0x13c17a8430814b 0x1f8a027c04f05de)) (q (w 0x2474527417b9236 0xe1435142d993b2 0xe2424c4385871a 0x21ec2ef8659023a) (w 0xe161c284390ca6 0x26921c6c2ed0e61 0x136414f89a709b2 0x1c7214fc04902f2)))))) (q (q (q (q (q (w 0xea136c15304da 0x22641f94431842e 0x254c12d856e88f7 0x48c21d448d93a2) (w 0xb6623782d88247 0x1efa25bc25b0541 0x175435c456f85da 0x3ac0a145b790ae)) (q (w 0x113c24c465381b2 0x36408e46a38726 0x1cb610c86d08df3 0x188a3c3c14b0de1) (w 0x188a04bc3cd012e 0x27421e6c3d50116 0x75c4b643d58ac2 0x22c08d41d78576))) (q (q (w 0x15ba045c0ad01a2 0x142c3bc40ad8f0e 0x1cc409a86f08adf 0x44403f40ad815a) (w 0x188e0ed84a28223 0x1f822b7c2eb0add 0x15bc40e47878a12 0x202c0938967150e)) (q (w 0x4c41c640ad815a 0x2b637880ad0da2 0x2a3c1c6c50d0fc1 0x1bc409987310adf) (w 0xaca056c0ad0f7e 0x2bc37847a78ad2 0x201e09886e08fdb 0x1d2242ac5471281)))) (q (q (q (w 0x167a442c23301b2 0x22662b1858704b2 0x278a456c96307e5 0x193421d48d391c2) (w 0x193611987a88877 0x1fca470c26d023d 0x11fc05f46138c26 0x23f654587808fe7)) (q (w 0x15a48dc23304d5 0x140c3b940578a06 0x3a421d88568ee7 0x24de1d284368877) (w 0x223e0578133111d 0x1eca415c1331055 0x4cc4aa47478e8e 0xf7e06d83de92ab))) (q (q (w 0x1c9a4b1c2f10075 0x17aa144c28905e6 0xa243da472785ce 0x125a144c5eb0e4e) (w 0x12f42c1472788a2 0x160c25b85888f6b 0x25f60d18a2c896f 0x10e0cc82f10085)) (q (w 0x66629d82b90885 0xae620284090c59 0x2602102c5470409 0xc2418382090416) (w 0x14ee21188968813 0x1bba44bc12d0d49 0x32c31749818266 0x1f9c39440cb818a))))) (q (q (q (q (w 0x1e621f6c3ed07e2 0x24524d2c7ad050e 0x269e3c98731015a 0x27163fe80e90f51) (w 0x178a4f1ca6f0f71 0x3241ef45e386e6 0xf7e4408a848193 0xfc22c0c2330b02)) (q (w 0x28b605988939126 0x223435c4a318822 0x3a4091488d9426 0xf2c1d741239062) (w 0xea1d7c3f107e6 0x1bc21e5c2eb0a16 0xa143784a6f9182 0x1ffc1af88c894ef))) (q (q (w 0x51406b80e90e22 0x202c37882851056 0x20542128427076e 0x1e4c55787310806) (w 0xbac3df82c505ea 0xfc20a2c50d0ef2 0x22744d386f1871e 0x1cc43c980bd040e)) (q (w 0x202c30a8a6e9017 0x1e4c16281450fe2 0x1de417582f50f7e 0x100c55787310a1a) (w 0x1de62058a00828b 0x139a1c6c38d0075 0xc2a0e8c5a103a2 0x5144a944e794ee)))) (q (q (q (w 0x1e4c13e82871046 0x47a405c82505ea 0x1ae430a82070fda 0x1cc405688251016) (w 0x17417a87930ade 0x7de3f081f70ab6 0x35c2b686070e59 0xf742bb87630992)) (q (w 0x205445289070a8a 0x81c2b78731015a 0x1cb630c88370c2a 0x1ffc42981230fe1) (w 0x29dc1ea88230e5a 0x15bc39880ad1286 0x13a41ae82f50f26 0x185443d820709ea))) (q (q (w 0xddc15d86508247 0x13a440a8123065a 0x133c4f3412389ea 0xdde27a8a3f0ab6) (w 0x2b42b681fd09cd 0x208c0fe890087ab 0xf5425f84cd03f6 0x2b448183770246)) (q (w 0x156a091c2f50f26 0x7dc3f0812303e2 0xdde05e83f28247 0x25ec26387f1065e) (w 0x110c271835f073e 0x1ffc388810b1192 0xaac06b80e901b2 0x1cc440a8847113a)))))))) (q (q (q (q (q (q (q (w 0x178a1eac1b50ade 0x15142c885930392 0xa1c41181450b0e 0x1ae413e81a104fe) (w 0x1d6430a86a10df6 0xf520a2c2c5015a 0xbd43c981bd03f2 0x24bc53188e687ab)) (q (w 0x2ac06b87ff0fe2 0x28a43038857134e 0x1cc4056881500ca 0x1fb413444e38ade) (w 0x1b4410c81fb030a 0x1cc41ea880b09c6 0x7dc17a87930ade 0x81c0918825058a))) (q (q (w 0x28a20fbc7e1110e 0x7dc55e86d10fda 0x48c4128145040e 0x1cc405682f50f26) (w 0x2aa43f0881d0ade 0x2b63d587870fc2 0x1f84091c2eb1551 0xc22056c0ad0f7e)) (q (w 0x2ac08d40eb81d6 0x2742f441458bbe 0x7ee142892283ef 0xf5614281331331) (w 0x1622086c10d0221 0x4462c285611272 0x11ee05e847b1229 0x2022271c13313c5)))) (q (q (q (w 0x156453a44e79186 0x17d4107456d852e 0x2cc1f8420f8bc2 0x27a421b456f881a) (w 0xf7e1ef8976886f 0x1252244c4890e49 0x125a24ac3230ac2 0xec43b145858816)) (q (w 0x12e43f543238646 0x2fe23a80be8973 0x12522f4c4831269 0xca44fd44958656) (w 0x7ee09981fa8653 0x1692191c32b0645 0x454510432b8aa2 0x17d63ae870c8b4b))) (q (q (w 0x194a188c1610621 0x12bc4be4653825a 0x1c361458a308da3 0xfb204bc317012d) (w 0x109429d43ed87d6 0x18c10180ea8a77 0x3ae19783f280c7 0x1c72388c40b11bd)) (q (w 0x21c42c2472d9212 0x1d660ab84a08e63 0x1cd21fbca0907ed 0x3bc37f4763953a) (w 0x10cc2258463088a 0x50453f86ea81df 0x1e4e06d83848f0f 0x1b923d5c50713dd))))) (q (q (q (q (w 0x281c28f47bf815e 0x1f8615784f70a4a 0x1c943eb80e90f39 0x17ee2fd81c08fd7) (w 0x1fb61df82470a85 0x207a3f8c9a50efd 0x1ffe3c887bd050e 0x207a405c7e11445)) (q (w 0x1efc3c248158a12 0x2140ec89d4903b 0x208e14386b883b3 0x1eba438c4510fc9) (w 0x231e46386ff05aa 0x1122438c8710fad 0x26821e2c445078a 0x12e42764449858a))) (q (q (w 0x8cc41244b989ca 0x139615582ad058a 0x1eca276c3e1133d 0x16221cbc7bd072e) (w 0x270425c48258856 0x85413a48e78956 0xde62ac837884eb 0x5ac04e816d0a85)) (q (w 0x26d41b183fd0886 0x12e204eca810776 0x70c188455986f2 0x240615482a7008e) (w 0xf8a232c37308c9 0x13b42fc490993fa 0x142c5454923899a 0x24e61d28446926b)))) (q (q (q (w 0x1e8406d80e10dfd 0x285408d49439412 0x267e281891292fb 0x1eca4d0c5550361) (w 0x1bca4d2c7050586 0x157a460c7c11182 0x245437e49a7842a 0x4b438747578eae)) (q (w 0x17bc499412d8e5e 0x122624487b293c7 0x21024f3c8150fc5 0x176432283f1070e) (w 0xc92420c2070cb2 0x13f40e843258a56 0x1ee432987a283a3 0x292385c70b0e56))) (q (q (w 0x22d44d0855104b2 0x12ac05140a5810a 0x265c43e82d084b3 0x16622a8c4ab066e) (w 0x16661d989790072 0x1e6243ec0bf0c49 0x177c41888b585e2 0x126c28b857a9343)) (q (w 0x184c4d086630d36 0x142e285803b0f82 0x15ec28588610f85 0x2684331869b0e4e) (w 0x138c30987c10836 0x1b843c080af0922 0x6c02080028a17 0x46c04582691426)))))) (q (q (q (q (q (w 0x177c2e6860510be 0x151c47785790d36 0x1d0c3d888670f86 0x2bc24884e30836) (w 0x181450988b48007 0xc1cb408b815e 0x1a6c24d857b0992 0x106c285808b0cc6)) (q (w 0x138c30987810f82 0x1ef2001c6e10922 0x13243e188670a2e 0x1a6c308857b0a8e) (w 0xd241e6408b8836 0x9a400d8069072f 0x217c08d80d501a2 0x22c2ef85cd0c0a))) (q (q (w 0x1eec24d849706da 0x138c20d87430f62 0x9a2034c0af0922 0x177c302885f03d6) (w 0xc01d80690cc6 0x1e043e086e1015e 0x134411440038c26 0x14243de40698ab6)) (q (w 0x2960ec80a48117 0x134627a89b11445 0x138e55888070d7d 0x142e0e589970659) (w 0x145e35c85d51061 0x1d82294c37d0a51 0x1d86324889d0c3e 0x262403c5090e09)))) (q (q (q (w 0x146c1c1409982ca 0xfe449243838a2a 0x25ac50145159356 0x1364214451b92ea) (w 0x13663da83fa8853 0x1ed61fd84bd1575 0x150425e809f0801 0x12f43f648618a7a)) (q (w 0x21842bf83fb0f6a 0xd601a8060897b 0x47c08d805f0461 0x112c51b874a80bf) (w 0x1ed60aa890880c3 0xc0a056c2f10159 0x352430c4a308d6 0x188c252407780ee))) (q (q (w 0x1a434e856a8c47 0x2b6056838c80d3 0x1be21c6c28b04d1 0x253a433ca851102) (w 0xbd43b341af835e 0x4c4514476785d2 0x22d628486ee9103 0xbc436f48ef8dca)) (q (w 0xec10b86e1058a 0x13bc29286e50a1a 0x15d434988ab0b1e 0x24cc20185ef0992) (w 0x19fa10bc8ef0dda 0x13dc45d81f10a1a 0xc3c25a86e08cff 0x12d609381fd05de))))) (q (q (q (q (w 0x10c628684310dc1 0x187c25a86df0df6 0x1bd42a385750d36 0x49c33f80ad00b6) (w 0x1bcc21184030946 0x17bc26486e5084a 0x24cc27b852503fa 0x237202dc6ed083e)) (q (w 0x15d434988ab042e 0x1bd402780ad0a8e 0x16c2258879127e 0x108c20185ef0992) (w 0x109437986ed1266 0x168202dc6e5116a 0x20a40274217856a 0x24fc2678aa0856b))) (q (q (w 0xfec1ed82b51482 0x21dc21842b5893e 0x10c6293842383fa 0x184a211c1270845) (w 0x20dc2bb82f505d6 0x163c28686a70076 0x1324211852509de 0x17e437985470862)) (q (w 0x1b5c374804f015a 0xad419b89d9127e 0x127c252844b024e 0x16c37286f50dda) (w 0x127c236804e856b 0x19c2211c05b056a 0x127a218c2b500b6 0xad43768a4f10f2)))) (q (q (q (w 0x23bc211843100b6 0xad618882aa80b7 0xc4625583010869 0x108e36d850d0dc9) (w 0x282c056443185f2 0x20b22c7c32f096b 0x290a338c44d089e 0x2792218c6eb0862)) (q (w 0x108a0efc23303be 0x2544056442385d6 0x276285809c8cff 0x1aea2aec55d0159) (w 0x1943f1469393e6 0x2bc02d46d78da6 0x12ee25d899c8db7 0x2b2376c46d0885))) (q (q (w 0x8bc15445438a86 0xd4c05642c7858e 0xb9c255884e86a7 0x21a643480ac9053) (w 0xd3a43bc04f13a9 0x1b6c111434f89a6 0x75c556851a8db7 0x22743788914916b)) (q (w 0x2f433186590bbe 0x1f5c48f879c8de3 0xea484c50d0fca 0x10c4370427584ea) (w 0x1e742c087048863 0x1c943f286e50f0a 0x1abe35786b28b03 0x1abc0a381370db1))))))) (q (q (q (q (q (q (w 0x8cc13f8900826f 0xe244b741478342 0x1abe420811f071e 0x2b2359c0b1081a) (w 0x12ac1bc48bb9176 0x253e51387329203 0x2b21ddc3bb0159 0x904056423d847a)) (q (w 0x14fe29f80ac8483 0x2b229ec53d0159 0x12ac05645418a82 0x216642c80ac8957) (w 0xf1a29cc5390159 0x155405643c78a56 0xece1d980ac8aab 0x2b21dac3b50159))) (q (q (w 0xf0405643b98772 0xefe1df80ac8783 0x2b22abc5570159 0x9140564247848e) (w 0x23b629588ec848b 0x2b24a6c94d0159 0x275405646558caa 0x25be4f880ac92a3)) (q (w 0x19424cbca4b0159 0x293405646518a56 0x268651580ac933b 0x2b241dc83b0159) (w 0x25e4056494b9296 0x11c623880ac92f3 0x2b22fcc52b0bf1 0x2654056427184e2)))) (q (q (q (w 0x26c62958a4e932b 0x2b2090c52b0241 0x24ac056404d809a 0x18d629586349257) (w 0x2b2426c84d0159 0x72c05640398072 0x26a64d480ac8397 0x2b24b4c9690159)) (q (w 0x6cc05641ad835a 0x19ce33980ac8367 0x2b2195c52b0655 0x28cc0564435886a) (w 0x1a5634a80ac93ab 0x2b245cc8b90159 0x1a7c05645718ae2 0x27664ef80ac8d3f))) (q (q (w 0x15aa4e7c9cf0159 0x14ac4d1456b8a56 0x90e12180ac9347 0x2b246bc8d70159) (w 0x14840564925924a 0x147628e80ac8a43 0x2b2042c0850159 0x295405646978d2e)) (q (w 0x27264e480ac93bf 0x2b2451c8a30159 0x26fc056425584aa 0x27c653c80ac937f) (w 0x26ca4aec95d0159 0x14ac2fa49b38a56 0x27ce54980ac8beb 0xa42373c6e70159))))) (q (q (q (q (w 0x14ac05f42918a56 0x28e05180ac817f 0x2b2027c04f0159 0x270c05649fb9576) (w 0x5ee295817a9387 0x123214fc52b053d 0x14ac3f9448d8a56 0x27f650680ac8fe7)) (q (w 0x2b20ccc1990159 0x14ac1e2456d8ada 0x7660ec80ac878b 0x2b2473c8e70159) (w 0x14ac272437986f2 0x1fb63f680ac89cb 0x2b22acc5590159 0x14ac49145518aa2))) (q (q (w 0x96612c80ac9247 0x1a2285c50b0159 0x145405640698a56 0x29605280ac8a2b) (w 0x2b22ccc5990159 0x14ac43e49499292 0x12f625e80ac90fb 0x2b216cc52b05b1)) (q (w 0x27405643118622 0x14ae41480ac813b 0x2b2414c8770159 0x24040564877916a) (w 0x22d638c87a8815b 0x284a1cec2870739 0x159a480c615110e 0x6042d0859f0a02)))) (q (q (q (w 0xd661ac87a88303 0xc9c1af84750241 0x10fc1ec81208a03 0x237423285908243) (w 0x7242d744658a8e 0x52c12845678b22 0x49c2524251826a 0x1e2a2d7c0210b3f)) (q (w 0x94636e85af04a2 0x16be01081550949 0x128a14ac2510529 0x28944b14a0182ae) (w 0x2826010849e940f 0x1aea505c0211545 0xb6424f4a0d8b5e 0x263250ac78f0042))) (q (q (w 0x11bc2fc8789139a 0x28540218a090906 0x84128878f0dba 0x14243c885af0d26) (w 0x2636505871d0f0a 0x12da4e6c46f009d 0x844f0842909ae 0x135e3c780d3156a)) (q (w 0x215c4f0c5af0d25 0x1dfc505871d04a2 0x35c3038a0c942b 0x94402183bb0886) (w 0x26342378a0b0e3a 0x282c4f0871c8c0f 0x1e2430383eb11c2 0x282c38e8251142a)))))) (q (q (q (q (q (w 0x185414a46078f0a 0x1dfc26b8607040e 0x27340108758852b 0x11f44cb4607931a) (w 0x8435b84a1073e 0x1a4c30380430dba 0xa540ab85af0d76 0x282c38e878f0b16)) (q (w 0xa5626b8795131a 0xa543cb84831411 0x1e141788090852b 0x14343f14091852a) (w 0x5fc4cf88a488fb 0x135e34e85a08943 0x15aa250c5030942 0x15c24242e385c6))) (q (q (w 0x292202bc77302fe 0x15c171456b947e 0x156c4ee88ba80af 0x15c0bf817702fa) (w 0x13242bd40578a06 0x15dc41c830685c7 0x1d1c3f187b30b17 0x162e143858a8b5f)) (q (w 0x16741f2868d0915 0x174c0ea85a10942 0x21e202bc0570a06 0x135c02b817f133e) (w 0x13c42ca40578a06 0x18c42f285e10596 0x67c1a18023066a 0x99c532826482ff)))) (q (q (q (w 0x1e1c0a0872a833f 0xe9445f897e8283 0xeec29180d283ab 0x147219ac78f114a) (w 0x26a433f80a3013e 0x227c10b89308147 0x1094499865508d6 0xe601c867f0776)) (q (w 0x28c33f8199139d 0x27ac39e41998f1e 0xeec49883b713b2 0x1e3c051867f048e) (w 0x20410d815c842f 0x1004014869300fe 0x46c08e80ab00ba 0x3f4103871d04a2))) (q (q (w 0x276420184970cb2 0x404247867306fe 0x195410b80d701ee 0x28c4b483bb04a2) (w 0x252c22584910f1e 0x198c0a2892c8053 0x1e2c014849708ea 0x1c744ec84030072)) (q (w 0x94408080fd0ce6 0x112c3c780a30776 0x85c19a86548053 0xa201cc3bb1296) (w 0x12ac0cc803901ae 0x11c42b5832c8053 0xe6255830109ea 0x119a014c02902a5))))) (q (q (q (q (w 0x1e3433b89b90cde 0x8fa02ec7950f06 0x151c223407f8a12 0x209c38687ae8103) (w 0x1f6207bc7970dea 0x96c28d40fd847e 0x854109895313a2 0x51642484b68203)) (q (w 0x220a9c74b1019 0x284414d8297143e 0x57614383068013 0x66650d8a670649) (w 0x85646389290f85 0x1f7210bc73102b9 0x86e54a88130a12 0x8fe143840b0a31))) (q (q (w 0x1e62123c7390611 0x1c8210ac215118e 0xbc43cd40038006 0xa5e21e8a0e84b7) (w 0x1ed214dc3c7009d 0x86c3f043358436 0x87610e850486ff 0x21e2196c21b0659)) (q (w 0x86c45243c78436 0x111e10d8932887b 0x10aa233c21b12f5 0x86c4cb442b8436) (w 0x3610d800c88d7 0x2312238c21b0bf1 0x86c1db448b8436 0x135e10d8624876f)))) (q (q (q (w 0xe8a085c21b0215 0x86c42643a38436 0x121610d848489e3 0x10d2282c21b125d) (w 0x86c49d44358436 0x15ae10d892c8a47 0x193a28ec21b0a39 0x86c19f459d8436)) (q (w 0xd1610d8344867f 0x23222e9c21b1121 0x86c4e145e58436 0x181e10d893e8bf3) (w 0x189a312c21b1239 0x86c1f146278436 0x18c610d89dc87c7 0x442327c21b12e9))) (q (q (w 0x86c27641118436 0x195610d882489db 0x202a339c21b13c5 0x86c491468d8436) (w 0x142e10d850a8d6f 0x218228dc21b0a35 0x86c43e470d8436 0x27610d809c8e63)) (q (w 0xc0a16cc21b05b1 0x86c43b43038436 0xc4610d83108e73 0xe2a051c21b0145) (w 0x86c01c438b8436 0x40610d81008073 0x21a210dc0b30719 0xe5c06a438d873e))))))))) (q (q (q (q (q (q (q (q (w 0x1b8a1cbc36d01a2 0x25dc12d474b826a 0x2f42e786490bbe 0x1d6610c862284b7) (w 0x100c03b478782aa 0x1ec424f81fb050a 0x10ec3e482eb08de 0x18dc17883910f36)) (q (w 0x22042ec85db0b92 0x1e1c36080650262 0xc5418986e30db6 0x9fc15a4077862e) (w 0xa0c44b82c30412 0x182430a87b10286 0x1be42eb820705d6 0x4ac178879b01b2))) (q (q (w 0x77400087cd00ca 0x4ae1d884428003 0x1f243e380d70c0e 0xb54064825b1056) (w 0x6943e987b10dc6 0x149c2ad812702b2 0x86455e86230a4a 0x1dc38180010d82)) (q (w 0x6d443f4001862e 0x1f2416282af08a2 0x90c05187b1065a 0xc5c25589a105d6) (w 0x1bea03bc2f10f36 0x1ec416286b9028e 0x1a2430f85b505d6 0xc6403b82330a6a)))) (q (q (q (w 0x77412f83170f9a 0x43e582f10f36 0xc2c0fe855a80ef 0x242c45d40c9850e) (w 0x1854340855b03e2 0x1ec403e87d10192 0x1dc3e984f505d6 0xc5c18c82f10f36)) (q (w 0xc5c18c890a80ef 0x25b43e841438f36 0xbac3e987b11046 0x214c3e481430072) (w 0x1b0410c82f10f36 0x19430f85df0d06 0x173c23d86490c86 0x1d2c03b87c7017a))) (q (q (w 0xc5c18980010f96 0x14343e240018f8a 0xcb41f2809c80ef 0x12ac4d08301139e) (w 0x50e03b8768813b 0xbe40a140018002 0x1f12000c0010e46 0x600087cf0a12)) (q (w 0x50e25582f10145 0x600082f50f05 0x156a0acc31104e1 0x263c34b89030c62) (w 0x1a5419c41f18956 0x2a0a121c17d047a 0x119c221425b8586 0x43b4427186be))))) (q (q (q (q (w 0xabc1b2400180ee 0x95c15b84b900ef 0x6ac29e8543124a 0x12ac00380051076) (w 0x275212bc4b5032a 0x45c2d742838956 0x5542a2850d119a 0x49c18782290a7e)) (q (w 0x694292867d039e 0xcb427882af0946 0xa0c1e1804f0aa2 0x20ec0d584c904ae) (w 0xec00280070956 0x45e25a81950326 0x155c2bf840f0659 0x45c0d684d30ab2))) (q (q (w 0x65441d81ab0956 0x28dc3274117896a 0x13c2a881d109e2 0x95412b82830786) (w 0x140038195022e 0x12d441d81ab0956 0x142c027849e822f 0x26ac25a81f9055e)) (q (w 0xf0a12bc1170956 0xd9400589250506 0xbc40fc89bf055e 0x45c25589ab096a) (w 0x9cc2a1411784ae 0x25e212bc4b50956 0x45c25a84ab04e6 0xad402883c2856b)))) (q (q (q (w 0x12ac157850b04ae 0x1460058117096a 0x69426e83210365 0x8f44e489df12f2) (w 0x14402989950972 0x12d441d81ab0956 0xd9443a4051822e 0x12ac26e832105de)) (q (w 0x45c0c8883b0356 0x127a0c8c051096a 0x14fc2a1857f0a46 0x12ac269855904e6) (w 0x90c2b841ab8356 0x64413c827303e2 0x20ec25a84ab0356 0x26fa08bc051022e))) (q (q (w 0x12ac028811700ee 0x195427e846a80a3 0x22ec0c6826f0976 0x12ac157832d05a2) (w 0x45e2cb849e80ef 0x249408b818308d5 0x2c45183c300ee 0xd4419b8365009a)) (q (w 0x142c4df88bb065a 0x1de02884ab055e 0x141c0bb84dd0d3d 0x60e285849e822f) (w 0x12ac03b894b055e 0x165c027804c80ef 0x142c255849f1296 0xfd4347404f89f6)))))) (q (q (q (q (q (w 0xd4c190849f031b 0x144027896f13de 0x14244e241918956 0x23020d5c11b0fd6) (w 0x81c41b86150afa 0x93436d81ab0bb2 0xbe414a86130992 0x49c17282f50b82)) (q (w 0xc3442e84030d1a 0x151425d82bd0562 0x74448784a30a86 0xca42d08951093e) (w 0x14c4f783530322 0x1dc255804f132a 0x264c2bf869e809f 0x12ac0c6853d08d6))) (q (q (w 0x63624f804f00a2 0x12ac4f783530642 0x6320c8c4ab13aa 0xa0c0c8832d06fa) (w 0xbbc00581c0831b 0x7bc25d83c91146 0x6cc293804d034e 0xc841688351066e)) (q (w 0x138402780510956 0xa0c03b819103a6 0x134c25b404f831a 0x1ac073811c80a3) (w 0x63650b811a80ef 0x1b420c8c8350239 0x6ae2bd85790a96 0x40a0d9c3b10659)))) (q (q (q (w 0x5a2081c4450736 0x6cc2b541c1877e 0x74e4af811a8367 0x1b8435f81310e41) (w 0x3a40e941ef826e 0xc2c47f86de83e3 0x1c9c331861f0eee 0x113c2268552847b)) (q (w 0x12ac2b842438002 0x25243ae850a84af 0x142c016426f8956 0x11540e0402d865a) (w 0xabc029849307fa 0x13c27d89951052 0x12ac4ce802d04de 0x21c41b787d68383))) (q (q (w 0x14aa137c7d50a1a 0x149210ec4f7043a 0x9bc093824b10da 0x13dc4ca835d043a) (w 0x13c25582af09e2 0x15fc0d6421d8076 0x16841588a8c8497 0x92c278821d09ea)) (q (w 0x63c1cf83bb0536 0x10041578195004e 0x72c285883b096a 0xac10f85510806) (w 0x1400384550676 0x166423540058956 0x9e255800b077e 0x1e4440f88230f51))))) (q (q (q (q (w 0xff2015c8210f7a 0xb6285802d0766 0x265401d84f711b1 0x9c0b48053037a) (w 0x12ac01682af000a 0x271c4e4800c80a7 0xde4473400d8956 0x344d5892507ea)) (q (w 0xd840de81bb037e 0xb415780050016 0x360e080530956 0x7e40cb81770bf5) (w 0x12f42a189fd0482 0x5a41df87ed13e6 0xabc0028053001a 0x360e084ab005a))) (q (q (w 0x126a016c4d1146d 0x118c06740538816 0x19141c3856e819f 0x1bc4457418f8bb2) (w 0xb434641bb8936 0x6fe12387bc805b 0x6320e0c9f51409 0x12d210ec27d01ae)) (q (w 0x16002802f0676 0x1140e685ab09e5 0x1654049801906d6 0x46c51a84390212) (w 0x81c43d85d11156 0x422c86150c2e 0x1ef445a882a8033 0x1bbc017c72f05d6)))) (q (q (q (w 0x3fc07880f901ae 0xea022c2f50f22 0x116022809391b2 0x2024145813511bd) (w 0x100c213838b103e 0x11bc40440f98896 0x3fe3978819026a 0xf9419680f90bf1)) (q (w 0x1cbc37785410a8a 0x24c428e80c3013e 0x4261e080450886 0x1f7a0e6c8d9151d) (w 0x73439742478de2 0x112c4618497048e 0x1fbc1e080450886 0x91e40487910212))) (q (q (w 0x8ac45589db0a81 0x2f44bb83df0bae 0xbb4150424b859a 0x15042c381b10482) (w 0xbb417c81be8363 0x15142c986ab0c3e 0x92c39781510362 0x10ac3878821059a)) (q (w 0x24c4123846f0dda 0xf0402284430896 0x1e4408487ef0f52 0x114498830282a3) (w 0x6c60a881270782 0x6c440482ed14d5 0x3fc37741b182a2 0x11422181510362))))))) (q (q (q (q (q (q (w 0x5fc2bd41518782 0x22ac41b821b07e2 0x15342a78605113a 0x196432d865d0de2) (w 0xa2c2c287110cc6 0x112c408875501fe 0x1bbc000872f017a 0x11422189ff1042)) (q (w 0x1fbc40f87a90782 0x3fe08486291012 0x20644bb88430b09 0x112c40480ff0e1e) (w 0x1ea41e080450886 0x1fbc39780bd103e 0x92c41040ff8212 0x11bc376870f1032))) (q (q (w 0x3fc39787a90896 0x1fbc1e080450886 0x1e440a881cd0212 0x3fc25586e681ff) (w 0xf04255854281ff 0x1c00580ff10b2 0x1fbc35986ee81ff 0x258a084c8090276)) (q (w 0xbbc3d441518a1a 0x6c64d1881e82ff 0xa1405781331119 0x86e275802e837f) (w 0x2a2a0a8c1510fbd 0x91e3ef82418a1a 0xf52125c8d91515 0x5543de86cf00ca)))) (q (q (q (w 0x8cc3ef822102ae 0xbc01d426f8f22 0x1bbc13784eb0a1a 0x1ea43ef82470f22) (w 0xbe39780ff02a2 0x6ec0c7838910bd 0x4d43de82e90f22 0x1f7c377810909ce)) (q (w 0x42640487ef0e5e 0xe1c1c488a107e1 0xbe0178108831f 0xfec21381b101f1) (w 0x86c4ff810b066e 0x141406586ef0f22 0xef446c803b0886 0x3fc022800b005e))) (q (q (w 0x152017c72f02a2 0x1a9201ac001006a 0x73401740459202 0x156061800c805f) (w 0x30e0ae85d51229 0x1cba065c02f009d 0xb140bf40f99302 0x2a2a07fc2e90f7a)) (q (w 0x18942514151923e 0xcfc40f417f894a 0x1e4424188210102 0x1fbc1d286ef0496) (w 0xbc3fe80cb02fe 0x271450c417f8946 0x281c36741b18f52 0x1ef414281b102aa))))) (q (q (q (q (w 0x5fc09386ef02ae 0x32c12587910db6 0x5fe01781cd0e5e 0x1ea417587191221) (w 0x1cbc0bf88f905e2 0x175c304802f039a 0xbc0bf88f90236 0x206404981cd0e5e)) (q (w 0x1cbc36d81cd02fe 0x92c3c84093839a 0x2f40c640938126 0x24e04980ca82ff) (w 0x1ef43c887ff02fd 0x22e425f88d68197 0x3fe07f882082ff 0xf3c2da82390551))) (q (q (w 0x1c9c02580830cc6 0x21a441080ff08a2 0x21c2b982ef0f52 0x91412f802f0ffa) (w 0x1cbc17487bd0276 0xefc0498809039a 0xdea025c92b0806 0x314495804b0396)) (q (w 0x90a025c093077e 0x2504332857b0686 0x20dc408881f0526 0x196439384970bb2) (w 0x4ec3f78955040e 0x287c0bf827a818b 0x21a40ec88b90142 0xbbc3d4828d018a)))) (q (q (q (w 0x125c393844b1042 0x255410386150cb2 0x1bbc02587ef09ce 0xba412287bd0276) (w 0x734397802f0ffa 0xe32025c0931012 0x1ea415482b30456 0x29450e82bd0806)) (q (w 0x11444108555010a 0x18243fe844b10a2 0x2862ec86450bae 0x196405084e7092d) (w 0x1fbc404899b040e 0x24c404802f053a 0x734397804b0f22 0x1c9c12782428143))) (q (q (w 0x20dc32c8579092e 0x1d242ec82070682 0x2f44cd898b12e6 0x18a437781350516) (w 0x20443f780a1103e 0x734397802f0ffa 0x12c3c880931012 0x93c1a382428143)) (q (w 0x15e42bd84970e4e 0x176410388370cb2 0x29608d8973130a 0x24c404881f05ba) (w 0x1cbc408802f0ffa 0x2a640258791039a 0xa74025881f0f22 0x24c40481cd0e5e)))))) (q (q (q (q (q (w 0x10e2062c093105e 0x175c1d688bd06d2 0x114408d897d0c02 0x208409a84150832) (w 0x2ac04f88690dde 0x2044043840307fa 0x20240e6872f0ffa 0x2841df83eb0126)) (q (w 0x1ef2043c0c5005e 0x21415e82df1056 0x125c393844b1042 0x1df4103870f0cb2) (w 0x1bbc09a80af0236 0x12c3c880c5010e 0x734397802f0ffa 0x101a025c0931012))) (q (q (w 0x42d540858002 0x24e00085ac810f 0xc7a04fc001016d 0x431540a18002) (w 0x316000882c816f 0x168a07fc0010c59 0x42d3417f8002 0x72e00086748377)) (q (w 0x251a0ecc0011395 0x433b421b8002 0x90e0008a568473 0x97201fc001007d) (w 0x411842458002 0x91e000845c8463 0xf3204ac0010129 0x415c425d8002)))) (q (q (q (w 0x1ce000807284df 0x255a02fc00100bd 0x433842738002 0xa0e000846484f3) (w 0xfda000c001072d 0x4544a14105820a 0xa6e1c5853a851b 0x1aca097c12f0f25)) (q (w 0x484246429d826a 0x49c11042a1887e 0x8d40bf80c48563 0x251211ac2670a92) (w 0xa1c51742b58676 0x1ab40a68832856f 0x4044b6414d80ea 0xb3628687e48573))) (q (q (w 0x11e15380470551 0xc2207cc0f90f79 0x13ac0968107820e 0x4b63d487bd116a) (w 0x1bbc14280af0361 0x54227825c8363 0x34424b849b0692 0x180c2e5865f01aa)) (q (w 0x266413389850082 0x2020c0af026a 0x125c24d801501ce 0x197c06a811b10be) (w 0x2bc09a85cb0b66 0x113c29680828003 0x5fc050823b01ce 0x2a42df85c30bee))))) (q (q (q (q (w 0xd3400b808d07ae 0x93c09a80d501a2 0xd1c11a8094802b 0x126c073801b089e) (w 0x198c08d885f092e 0x542e385cd040e 0x18442bd8269049e 0x10400086990c06)) (q (w 0x620d8135015e 0x1d4a00ac9050fc5 0x5e24882f905d6 0x4d400b82ed07cd) (w 0x5e00b814b119a 0x12ac4de83a51159 0x12ac492401b894e 0x20e00b84308083))) (q (q (w 0x6f446d408d8922 0x2a64228578812b 0x1eca068c64d0f21 0x35616280e9070a) (w 0x21c209ac0af1309 0x52e55984511556 0x1bac0dec28b0269 0x6f437242358466)) (q (w 0x1f8c3c2823b8466 0x6f611981bc849f 0x976488886302b9 0x1dc4c8824504f1) (w 0x1d7c40d85b30cbe 0x91408f427988a2 0x1a8c24c80c50712 0x15da145c5b30cbe)))) (q (q (q (w 0x187434c830b0da2 0x28dc3d742a98516 0x60216ac44b08a2 0x3120c0c2e1090a) (w 0x3a43cc42dd8c42 0x6ec06042df8f6e 0x1dc42b883100de 0x6ee00b84228183)) (q (w 0xea178c05b0dd5 0xc3617583038faa 0x12d20ddc3350376 0xc4e006830f87f2) (w 0x14a218ac4ab0791 0x206411383e3004a 0x6ec0a0895b0796 0xf8a012c2ed024e))) (q (q (w 0x1ec09e81270902 0x1ec25182ed004a 0x9609382ed004a 0xcb203dc8070e1d) (w 0xcd40f7413d866e 0x5060128753018e 0x3c61de80f10881 0x10c400bc0170fa9)) (q (w 0x7be17c83028377 0x20e0f780250105 0x233409f850d0e09 0xec01289bb0c4a) (w 0x20c02d859f05f2 0x16e2848488804b 0x1e12012c0250281 0xbe401d80838a1a)))))))) (q (q (q (q (q (q (q (w 0xfc41a0849a827f 0x50622f824304de 0xea0f7c4d30879 0x70c0e9418b8316) (w 0xe00187b883a7 0x28b4119838f12c1 0xc0e255802c85f3 0x176405288370965)) (q (w 0x163a18bc83101d2 0xe2424d4319830a 0xc7e42086f1023e 0x16c432282b707dd) (w 0x242446642b7906e 0xe7c4c443298076 0x146c28489ae8673 0x21c2f6433f9476))) (q (q (w 0xe943d041898312 0xd0e298852f0466 0x10220a3c2ff028d 0x21c0bf81730582) (w 0x177c0b1811f0176 0x38c07286630c3e 0x1aec1cc86610936 0x1e1439d878d0d26)) (q (w 0x1e7418f879882c7 0x25f20b9c0bd0d62 0x28dc3a040db81b6 0xbfe05e891a82ff) (w 0x1bf211bc0bd046d 0xd2604887890fd2 0x1c4c4d680bd01b5 0xe3c1bb40db8f2a)))) (q (q (q (w 0x191c4f487570692 0x14bc34486870bbe 0xd261d280db0a8e 0x27dc04282370df9) (w 0x24da042c45708b2 0x594333808501e6 0xd241468215095a 0x1bf2042c3a501b6)) (q (w 0xb14102825d0122 0x3ce20183ec81b7 0x816162855d0bad 0x126c1a08023012d) (w 0x197c1f882b304d2 0x1d8422f80e5110e 0x85c0c686150c3a 0x8e14382c51046))) (q (q (w 0x1e5210bc3210679 0x1e043bf88a702c6 0x256436941638bd6 0xa211bc7ad0e66) (w 0x102c0114029817a 0xa361cf85428047 0x1672044c089033d 0x243c4b542b389ea)) (q (w 0xb1448843218ee6 0xcf63e08795104e 0x4ce3db81330dd1 0x54e40681530709) (w 0x98c03b84130515 0xb54103865f092e 0x3242dd86150c3a 0x143401d8057134e))))) (q (q (q (q (w 0xaa203bc73f0f4a 0xb4c07384170826 0x23941c288df059e 0x1dc3d7854708a2) (w 0x1e643d6877f0fe2 0x14443d187a50e7e 0x15c030865680ef 0xec4068385134e)) (q (w 0x15c31e40618a1a 0x112c2298a370642 0x1e2a073c4f5070a 0xb44d380e7046a) (w 0x184074850d0076 0x186120807701d2 0xc2c4f2819b0111 0xafc13c861d0c06))) (q (q (w 0xa1c12e89850582 0x1d7c40d87970466 0x3a4286838508a2 0x39e162825c8113) (w 0x3a4044880f0f16 0x8d622883848113 0x224131c7b90f86 0x1dc074806102a6)) (q (w 0x18608a87530482 0x185435e82071451 0x25ac3138a3680ef 0x22601689a700ae) (w 0x15dc2bc866b1241 0x82410588370bc2 0xf5446785d9045a 0xcd435e80651452)))) (q (q (q (w 0x1b7c36d89390bd6 0x8b639f87a50a22 0x8b437f89f70739 0x1fc404487af0a8e) (w 0xec3cc87ad0efe 0x8b612080610a1a 0x22628680890075 0x9e641381bf0de5)) (q (w 0x302145c7c10f2a 0x5241d486ab0bbe 0x1e5c37e808501b6 0xa4c14380910e76) (w 0x642db408581d2 0xc1c39d87970dfa 0x66074821504ba 0x24411986db1309))) (q (q (w 0x3a428880850032 0x6f437040198516 0x22414580190f02 0x184120822d01d2) (w 0x49c3ac84e28033 0x143401d80610032 0x1e8c0b985ea8033 0x4bc00086de80c3)) (q (w 0x1fc418187af08a2 0x1e9439f87ad0efe 0x143400c8a8b0f46 0x21600c83028003) (w 0x2263c582350f2d 0x614006830f13f5 0x29444a84030fea 0x29640d880f0956)))))) (q (q (q (q (q (w 0x2ac05e800d0bd5 0x30428b80a48183 0x224131828701d2 0x4074808502a6) (w 0x13c28680191516 0x13c3a940018032 0x45400c8001010b 0x1c240e081808003)) (q (w 0x96c05587e7030a 0x221c4238a1313ca 0x269c064896b0c2a 0xa1c119802d00ae) (w 0x90c14140198f12 0xf44455810503b2 0x185c05c825d0696 0xb142c5896511ca))) (q (q (w 0x200c2a38823111a 0xbd43c482870032 0x20043d087f90e9a 0x61418780408033) (w 0x9a40068005004e 0x185401188870bd6 0x1e240ae82870182 0x1fdc40182f5058a)) (q (w 0x4cc00c804f0606 0x1fe43d087b71002 0x143401d80010e9a 0x661e3849e8003) (w 0x1f8c3c288230fc9 0x2692011c7b30f3a 0x215c48682bd0b3a 0x9e01d84f50f66)))) (q (q (q (w 0x23ec38282bd0565 0x9c0f281e9063a 0x29c401d87d90f66 0x4543f5879d05ea) (w 0x127a013c0010fb2 0x9c3f984d70c4e 0xaf415989a4804f 0x1fac3f1878504ba)) (q (w 0x408a87b30f3a 0x9743c24027804e 0x1f9419482c505ea 0x1ecc3ce87eb0fc6) (w 0x9e0008027022a 0xc0a016c33706b5 0x5443f24027804e 0x20ac37240898f66))) (q (q (w 0x1f9416280890f0a 0x4543d9879d0fd6 0x15d2013c0270002 0x7f426486fb1072) (w 0x2262a385250a3e 0x20dc37d89710ae9 0x164435586a70c3e 0x151c162808909de)) (q (w 0x401387d68113 0x29608a8488804f 0x92c000c001004e 0x40d88790804f) (w 0xd64074824f0a12 0x45598001004e 0x36e120879c804f 0x3e2082c9350fbd))))) (q (q (q (q (w 0x3e60138001022a 0x3e4013811500b5 0xc4a013c0011166 0xc5c44a8629030a) (w 0x1e443ff80c10082 0x1ea43ef88090482 0x2714025881f0ffa 0x9c02780270002)) (q (w 0x12d202dc5090097 0x27ec44a83f9030a 0x100c25580c1001a 0x1d1c11f85190bd6) (w 0x1fac3f187d90f0a 0x12c49a811500b6 0x12e013804f004e 0x22ca02dc23f0bd5))) (q (q (w 0x212000c0010096 0x60008027022a 0x9e1c9845f0931 0x90a025c3230ca1) (w 0x1b2c08d899103b2 0x81c32f84990d6a 0x18741c4806f00ca 0xb1437d886b0c2a)) (q (w 0x199c00f8086810b 0x14bc152816503da 0x3e6221839f0a66 0x1a0445588dd0896) (w 0x35c07280e30be6 0x18c3b786150c2e 0x5ec3f282c513f2 0x1f8c361820300d2)))) (q (q (q (w 0xec28680670e8a 0x36c000811505ea 0x168434e88f480c7 0x13d4489843d146e) (w 0x39407180f880d3 0x81c08e886b01ae 0xc2430a86810be6 0x18fc0a0809881f3)) (q (w 0xaac08c81d90cd2 0x116c07c806d03d2 0x22ac32f85930896 0x1874423889d0d02) (w 0x10cc18486150c2e 0x274c2f1406d858a 0x22ac30a85910b26 0x1b9207cc5d7040e))) (q (q (w 0x178a097c2c5130e 0xa9c2c88593045e 0x185430b88471156 0x8040ff81e1025e) (w 0x5ec3f282c500da 0x1d143f187d900d2 0xbd401d850d0fb6 0x144400080db00c6)) (q (w 0x28dc225849880c7 0x128430e85bb0cbe 0x3ba034c0c9134e 0xcbc24c839106ba) (w 0x11541ff86330cbe 0xc2c05586150c3a 0x20f42bb40ef919e 0xb3c13986d10932))))))) (q (q (q (q (q (w 0x19ba097c83f082e 0x2394099c4cb0472 0x824105812f0b16 0x184201841701de) (w 0x43d78547107e 0x1dfc3d6873f0f4a 0x1e741cc80650fe2 0x1a455440ef8f46)) (q (w 0x1e8c35e839901de 0x43ce87ad0efe 0x28da034c0630a22 0x1b5c32b865314ba) (w 0x21cc06440ef8da6 0x112c23c86fd0e36 0x13d415e82c30b42 0x244c0c08010825f))) (q (q (w 0x17aa008c3990e36 0x1264029844b0096 0x47437c80d70022 0x97408c82668023) (w 0x12e3498233050e 0x1e140a0c0b9010d 0x23c07287450a1e 0x12c435811d0022)) (q (w 0x187410388870cbe 0x144409783090c2a 0x28da008c0ef09ea 0xa64032870b08f2) (w 0x84c00887d90d92 0x18c08a81dd134e 0x13d429281fd00d2 0x18c08a82fb0002)))) (q (q (q (w 0x16e40e280588023 0x9141538079004e 0x39442385bd0cbe 0x21ac30a861b0c3a) (w 0x194c16286fb046e 0x1b5c41382330732 0x4543ad87950da6 0x1e41ba84988097)) (q (w 0x7642de865f01fe 0x186c30e84170826 0x233c185814d0172 0x1b5435682870322) (w 0x1663cb875f1036 0x18ec04f86670131 0x28407f80b702de 0x39422d84b10436))) (q (q (w 0x23742c880271322 0x1a04455865f023a 0x185430b861d040e 0x16416285470df6) (w 0x39c08c808480b3 0x12c02c86930ec6 0x38c0a0404b822a 0x143c423804700b3)) (q (w 0x8cc073888d058a 0x1e143a387e50c2a 0x12c3a287e30046 0x17a023c0010866) (w 0x183c2d485b3048a 0x82c104814704fe 0x6dc04385f08097 0x219403cc0b900bf))))) (q (q (q (q (w 0x394071804b111a 0x209c1198209046e 0x1d6c3ca86d30dae 0x67a025c115102e) (w 0x2162f6837111d2 0x11541fe83bd0e9d 0xf407286610806 0x2d405c8085010e)) (q (w 0x94c4b085eb0156 0x8cc14382090416 0x1e5c3af881b0daa 0x42c52d873c807b) (w 0x11541fe8337077a 0xa3c4c1408f87fe 0x1bf40478163114e 0x3e451486f90156))) (q (q (w 0x8435d82090416 0x18c28880010e76 0x27e2a38069058a 0x5840e182390109) (w 0x239425781a30696 0xa1c2c588651306 0xb142a3809f0466 0x11c0258001007a)) (q (w 0x18c03480110a22 0x39c08c888c807b 0xf43498763050e 0x1444023804b022a) (w 0xf603180690022 0x223428780e500b1 0x1e143a387e501ce 0x11c025803d0e8a)))) (q (q (q (w 0x4403480630a22 0xd2c4558282807b 0x162c023c61707a2 0x208c433898311ca) (w 0x19416285470466 0x1b24407878b0c82 0x12e402880d0fb2 0x5ec3f2820300d9)) (q (w 0x14343ed87450d86 0x1a4008804b007a 0x4603180010866 0x28dc094855f0b75) (w 0x13d42508913087a 0x199c31c8098807b 0x264420980b7018a 0x20dc32f8579004e))) (q (q (w 0x186430e83eb0d02 0x10cc18580610c2a 0x1e8c3ce87a50002 0x4ca025c7ad0a8e) (w 0x23942c584170346 0x126202cc5471306 0x19ec44440658486 0x144410881a30336)) (q (w 0xb3c39f87a500ea 0x16428687af05a6 0xf43d785470096 0x1eb43bf87f10f46) (w 0x144400087a50f3a 0x195a025c01100c6 0x128401d8069934e 0x36c7e30a1a)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117012567241736223),(1,74961665822243225328312384),(2,14429511794),(4,1121513967376064684),(6,14429634674),(7,139103322202272),(8,41210956484702045014619432504019648543),(10,136344676802615),(11,123148456697881),(12,139103322177736),(13,68609897962403275251048470),(16,14564114486),(17,792357796619728951528634564640),(18,1761313),(19,12987070831176561827872),(20,8080493622094966546455),(21,6490995069910590485377454237941792),(22,1085486271882141878),(23,131956093378672),(24,14564253847),(26,203543699298621527954084307097896719574600089744842766),(27,693282995252667918627511648273),(28,139104395944050),(29,1425454),(30,9335137989216236085306),(31,309515236545769524621889232925),(32,945858188544196722),(33,14362787926),(34,284745856257174233466464870422),(35,3579439765654531656797121927446583486213226524),(36,139104932995265),(37,41210956484702045014488800626565447711),(38,9003029041347177382002),(39,15101280370),(40,9187451436740673716392),(41,12987052816778589241376),(42,118208171499634),(43,16980517037),(44,1393961290683677997463400031978914240824483872),(45,529894556329375863839729836064),(46,511825889608668849076150611316769359986742),(47,13904270432720198832308230),(48,5030592243527829852310458660552735),(49,41210956484702045014795072889487097887),(50,1010265462141132823406867709984),(51,86871082655759),(52,76473708761152333226016888),(54,9335169526510470463608),(57,193132550029904561722414415878),(59,794813725584844326228759666710),(60,1115646431984226717193080787845130),(61,16107405340),(62,16980582641),(63,117655328268377),(64,37783396492984790827851801),(65,12214255663),(66,549916411850397513164181052158627478306850),(67,1823976541990764550),(68,596724882332046277840820723744),(69,131954280882240),(70,12885696545),(71,66196658585714775821566006),(72,123707273224246),(73,1841990940500246534),(74,129757070352523),(75,2028471242300489109506482273075206),(76,916182631476738772719704391764),(78,132505849749618),(80,1805998431794724936),(81,8338914727845095194738),(82,105558351028255),(84,299616552598978336931411582998),(86,16711590002),(95,9335169526510470668403),(96,837732206544936983),(97,299607786041985620508739362830),(98,1747451636638908488),(99,105563720744993),(100,96723400707105666021908512),(101,41210936123061253803760776063729524762),(102,66499000725604620498813086),(103,309521584070576445756839034909),(104,8855274924974552252467),(105,16107618358),(106,3894532158230787802892022227140639),(109,12483747898),(112,711654509138894875),(115,309521584070432314625576140826),(117,1540340479806816278),(120,8117553798961654112403),(121,846816881335075775312286113862),(122,986374640459890766),(123,623996740063656284287564177478),(126,123159664336974),(127,1837523629186318408),(128,1121528812863365295),(129,66499000662538279307149450),(130,16107626574),(131,284745856294081232413839851546),(132,1080987070233821296),(133,121510733349021),(134,8154168030943002083464),(136,9335174025161289031864),(137,1116994968142667834),(139,623996742056152391711697993842),(144,8117553800061971415155),(145,1581135),(146,1135039062661112010),(149,990912328974901402),(150,4868253730072366973605221719531568),(154,16926990841650492131721241),(155,86871082803233),(156,12987016787981636984849),(158,118211728736455),(159,12215115830),(161,986406528109371506),(162,76473745654669070699069622),(163,6368961371981203983421693099384878),(165,1135039062123225181),(172,9187564036628438958194),(174,11806461178467179749408),(178,2900067),(179,91819019944070),(180,94018043199622),(181,98416425255046),(182,124804368777350),(186,1135039057291722886),(189,1135043453391888462),(191,76473450412155310601125918),(193,123709823746162),(196,13904122840753210646413318),(197,136902486597678),(198,19647258430245742634549270),(199,217903744039531901117022855190),(200,19647110820264355939172366),(203,819750800968704134),(204,9298280541963148771443),(207,93702597957880921314410536),(210,132507057856724),(213,62476170258213150084138149229938180130),(214,1121530462801936498),(215,13289005225),(216,4868318102952823195203302232162335),(217,8154447287109207785622),(221,123158187597857),(222,299616248301339463385859964953),(223,37783174906860529969782809),(224,118210990227606),(229,36272091640008665385730100),(230,1966239),(232,139103389319341),(233,148570638178068547569256185878),(234,34760011924706101771321366),(235,16712081581),(236,15089702383366206349318),(237,132505983983792),(239,6369444173129812637842476311650351),(247,1139547610560569563),(248,27505276271257128777539606),(250,100067437764751),(251,120960977133715),(253,2398324453952106733582),(258,710615365687965782955581202463),(259,3383583),(263,2271877482961575959456478019256354),(264,2271877479334687806636249575604240),(266,1135012671697158205),(267,117661503119494),(269,4132561611054912176172),(270,55918537940606412566814742),(271,124259243778183),(272,123709756276893),(273,117651435413527),(274,12482723887),(280,14351832620417824284678),(282,37782510941178460310331418),(284,14942425704640249831496),(285,299616249002333765229783277594),(286,3772978834236021518457662347804704),(288,1499215),(289,15053106169082507141192),(291,15052993577442286829597),(292,837769598330101906),(293,1966263),(294,10604134430),(296,12214255649),(297,26296202859679909463449614),(298,139104932511858),(299,1135043457620263026),(300,10403078258),(301,11584848044704326213661),(302,299616248522722925113529073690),(304,124259579682955),(310,117659959279639),(311,15052993577442018517068),(312,66499000721094423130357898),(314,136905372278830),(316,623996737628384292943518162975),(320,123617129618052973334986786),(324,14362001441),(326,124256760250451),(328,76473708761177622731669619),(330,1013412182954844214),(331,995413179554685074),(333,1139534415481479383),(334,3579060206902305873945),(335,1121528811319795827),(336,623997044324424225072195649651),(337,131953878229050),(343,15168282794),(344,123709756252193),(345,139104395690141),(346,127557778727047),(347,1042382087327481035551121268758),(348,136905372663983),(349,16712081644),(355,11585073224685896048666),(358,16912449583),(360,15168250022),(363,123709756645530),(364,1013431426622922867),(365,1139535513248047272),(366,1472732059369308232),(367,8043645209524696244251),(369,1693481561116835896),(376,14429192216),(380,156544512056350575145378800630730953269270),(383,93695994163116321102151711),(384,132506319544525),(385,139104395935858),(386,11806479192865622130736),(390,15033966688),(392,1085487921283907698),(394,1044935180786401394),(396,7650992167),(397,542278793642921171429886263318),(399,1967611635298177712997310776205334),(401,1139531116678127770),(402,9298280541962477576307),(404,76170370280931170084716575),(405,9298280537015010918515),(406,14228750536),(408,3579060206902842753046),(412,63774084003459423694667790),(414,6369300612286909530330409959120922),(415,136901278662824),(417,916141522391061676920597569591),(418,136904298463389),(423,136903761928358),(426,9187577550176570228920),(428,16107651130),(435,132506990272683),(447,132506319429812),(448,837756402579128347),(449,37783101264017565484982304),(453,1013431426891849943),(461,120960977551507),(465,1121528813937500377),(469,7505328435577908255056601729613842),(471,846853145309220564801958363154),(474,120410819158130),(475,136903762043084),(476,117112149532786),(480,120410684416114),(482,8080637785666051260531),(483,139103322218696),(484,1044959370579132584),(490,2398324455051618361358),(495,37781108803955435071840278),(528,8338851670303486361755),(532,136905372663977),(533,136904298930380),(534,819741997224288271),(535,1117016417008943264),(538,119311374581874),(539,1932094823784398874),(542,139103053766856),(547,123709622509772),(548,37782916774043986778521632),(554,118761685434503),(560,86742604520875811462660118),(565,1135043459768008818),(568,9298280541962813243507),(569,139102986518701),(571,136903627710614),(574,16643981359),(579,131953609793590),(581,9335174027361318961352),(582,9298280541962477658227),(586,1139547609620979900),(590,136904366022857),(592,139104395944109),(596,139102986543292),(597,1859698),(602,13288915058),(603,9187523502581048852648),(619,139104395927756),(620,9187577551825502134482),(621,132506319397033),(626,777502511240898437642916806682),(629,8855274911783164182555),(630,1085495068377948360),(639,127558517203158),(640,1139531116610953331),(643,1135039063399170220),(645,14564294770),(650,4584356940863936239962730404036722),(652,36574175444400737622622240),(653,1121528810447405224),(656,1049459124130234482),(667,11437373169657520111647),(668,134705409581170),(671,134155586650226),(684,1121520565586559090),(685,16980517040),(691,67964488909673283996701188193312374818),(692,708168201471382084932696539167),(694,1121528810648805490),(704,76169189644259062029639758),(706,12987052816778924843040),(709,36574286156377732552253472),(722,86446239720557494717898774),(728,3449143),(729,3514655),(730,3547451),(734,3481873),(738,113643491624268673533354039),(740,3449113),(745,98967590625448),(750,120960977616923),(751,3547423),(754,986399382491603098),(755,309521584070535900715809177632),(756,139103321710749),(757,14362820694),(759,16175136973),(762,1017933926671949939),(766,13651153631026661179442),(770,3547447),(771,123709890977992),(772,3416379),(777,136352328237113),(783,3547457),(785,132506252083360),(791,1080944184179867760),(793,3383631),(794,1013430327044579443),(795,3481935),(800,9150593972441799458873),(802,3449175),(803,3514711),(805,73752592532275843088703636),(807,98967590600871),(810,1121523865665241272),(815,3514721),(822,72844901912760708811284618),(825,1085495068646383831),(828,1666526483470770226),(831,1017933926738837618),(832,3383667),(833,3416435),(834,3449203),(837,132506721837201),(841,819734300642762767),(850,11806208973589243494429),(855,240186967199484584104573526038),(856,9150593984536695742522),(859,9298280541962813112435),(860,11806479192865622130720),(866,16174882992),(867,981871589849776161),(870,1135043453861503065),(875,1116971880478400527),(877,123698749366295),(883,1017933924591100018),(888,106690950599804599530684447),(892,10551803340134145040398),(893,11806479192865622065184),(899,9150404801458388541468),(902,136904298946720),(904,36574286124867380379582496),(915,12987070831177367224352),(918,7084369466306188484638),(920,9335169526510470766707),(923,1139547610493149365),(924,1121528812863291506),(928,810742502202261534),(931,1116998272918601785),(932,26296202859679909463449626),(937,123158188507169),(942,139103389311181),(946,5050894460773731803735194545209366),(947,12281446446),(949,1139547609419415733),(950,124259512213643),(952,75264524164654729448087584),(954,139104597278893),(956,596758430023459518457370312736),(957,139102986281117),(975,981871590654828571),(979,6937292252650342671580691286982687),(981,9298240001319628275884),(991,42884644724759),(1013,981886983951990811),(1017,9335169526510873321587),(1021,16107962464),(1023,9150666030035837517881),(1034,136355548954703),(1038,100060792872983),(1041,96718677800160054364004384),(1048,10551947470165694996502),(1051,3449209),(1059,3383611),(1060,1139547611097399465),(1061,1117024664151195814),(1063,1062973769357050028),(1066,113643639274792352479641625),(1069,11437526296992653131814),(1074,309514328670813196232205615135),(1075,37781108803955435071840270),(1077,19647258394216945615552526),(1079,12952387614),(1080,1135026959375114318),(1082,1017924578943811722),(1089,29319845722916825407553568),(1090,284752505349182113926925770781),(1091,3383607),(1093,1121520016703463627),(1094,309519768837001462063827255318),(1095,2398324453952576544793),(1097,284752808613717738307371589654),(1100,1139547609688113333),(1101,26599578080260235488083990),(1102,3383639),(1105,8338910223695174844530),(1107,9150593984536427307062),(1108,16712081613),(1109,3416445),(1111,16107421726),(1112,12885827648),(1113,16107700288),(1115,1121528812863414441),(1117,15839084658),(1125,12885426223),(1128,103375185250551454533009480),(1129,287236849089221411937397956634),(1130,16174620839),(1132,1966127),(1134,14020088512500852293692),(1136,86446092128651529427345422),(1137,37783211994006760236449824),(1138,37783211921949166198521888),(1141,1855518784631537696),(1142,9298280537014675341427),(1143,1966104),(1144,15167873163),(1145,9298275992726473170974),(1147,1135039062660710570),(1150,105557411676206),(1153,139104396001450),(1155,139104597450972),(1159,139104060407989),(1160,11585073225236054728730),(1161,16175169737),(1162,10551929453568162258958),(1163,139103388950701),(1164,94911671369464737698267180),(1171,66526426882126),(1182,139104395731113),(1190,1017933926604423282),(1191,1116979575516766238),(1193,136905372663992),(1198,16376283250),(1200,16926990841650492131688462),(1201,1531950),(1202,36574286084320138514333728),(1203,123709555220625),(1205,124806650757288),(1206,16712081584),(1209,29319698112917294823981078),(1212,124259109585010),(1214,27808651527870649867649046),(1217,309521584070535900715876286496),(1218,16926990841650492131721238),(1220,26599578134303431016497166),(1221,26599578080272879938953242),(1222,1013409982253522998),(1224,12987052816778052313120),(1225,136904298954967),(1229,10551929453568162258970),(1235,139104395583657),(1237,1017922379652120710),(1240,981903480452620403),(1241,626472622171535567917967384691),(1242,118761685926023),(1243,1116992769119412278),(1248,136904366031017),(1256,136905574195416),(1257,11806479223652350337056),(1259,139104932995277),(1266,11437499272096421175334),(1267,16644964472),(1270,11437373169657520209951),(1271,129757540466892),(1272,136900943093874),(1278,15570616434),(1279,1139531116342124698),(1280,123709823656093),(1281,136905372745894),(1284,123709823565878),(1289,11437499272096421175318),(1307,139104395952309),(1308,136905372827824),(1309,98967590600782),(1310,10603585566),(1314,1139547609419653289),(1315,10551974491763392094230),(1320,139104597450940),(1321,11585046203638290464813),(1324,120960977199243),(1325,120960977182859),(1327,136904365695145),(1328,1324085231569133574),(1329,132505849667754),(1332,837769598262911122),(1334,792729752825061391),(1336,136345952133198),(1337,1134992874514653262),(1338,136905574195384),(1341,9335137993064527020204),(1342,9298140900131283918875),(1348,1085491218207735953),(1349,1499182),(1351,1302574),(1352,7084401006901038776476),(1355,120960977617035),(1357,1581102),(1362,66525688504377),(1363,136344676868153),(1365,138554572243023),(1369,16107913306),(1371,16913399932),(1374,132504641462417),(1375,131956428505167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505101 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x143401d82190ab5 0x35c036825d0f0a 0x16841ee82bd0886 0x10f41968907146e) (w 0x1b605f84f51226 0x1bc1ca83330721 0x59433380870472 0x11141cf835d0a6a)) (q (w 0x86a04fc44b0886 0x12641e981c7072a 0x27c44185930892 0x22ac32f82a7004e) (w 0x38c42386330d02 0x185c30e80d701ca 0x8cc37d81070c2a 0x27c2ca40b7858a))) (q (q (w 0x18dc34286a10392 0x183430588470422 0x8cc0d0814704fe 0x38c07280d7058a) (w 0x22340e18078813f 0x394071809f10ca 0xeaa03cc0b70466 0x19a431f845b02ca)) (q (w 0xe2405a80930932 0x46c4cd806b00de 0x16cc32f8685023a 0x1e419e860f0c16) (w 0x209c3ad88170866 0x1f8c28687950466 0x199c31d809880f3 0x17411c80a10816)))) (q (q (q (w 0x2374013899108b6 0x1a0445588370cbe 0x185430b86190c3a 0x19204cc5470f1a) (w 0x196037838903b2 0x17ac453805d0b09 0x19408f80ab011e 0xaac4c880d90dfa)) (q (w 0x177c2da865f106e 0x164435586a90d4e 0x68410881c90386 0x2644e986fb0d72) (w 0x843cb82c50a8e 0x176219878d0e76 0x23e52d82710bc9 0x35c0c88a6d09c9))) (q (q (w 0x1c540e0810b011e 0x96c0c280ab0bd6 0x211c42d8a1313da 0x8cc1858615110e) (w 0x1b340d54099850e 0x221c32f86911322 0x8440cd89e50c06 0x1d428882c1057e)) (q (w 0x27e40d875f050e 0x66c0e180870109 0x216c50982a7003e 0x57430a8887108e) (w 0x8cc07280e3013e 0x21640d875f050e 0x474272806b00bd 0x180c2ff85b30c12))))) (q (q (q (q (w 0x2e4108819b13ca 0x261416082bf016a 0x206c04c808504ba 0x86403a85110ebe) (w 0x17e14382330076 0x105c25780930485 0x39407181610172 0x22344c1858b11ca)) (q (w 0xb142a380e710ca 0x174119828700be 0x12c03680790a1a 0x1444031801100ea) (w 0x117c04b405d8002 0x39405c85fd082e 0x2234340898311ca 0x185411982c501ce))) (q (q (w 0x1e143a3817b0fca 0x1743ed87450046 0x1b403a851100f2 0x403180110096) (w 0x239406c804680bb 0x39c41189830b16 0x1e2c32082c50a8e 0x174402880d101e)) (q (w 0x18c008804b00da 0xd64008c0010866 0x100c17184c4808f 0x2ac2f584550676) (w 0x20dc0c98a1313da 0x1864317803b110e 0x11e452d88d90c2a 0xbc08a812d0616)))) (q (q (q (w 0x216c46c8a608097 0x59429a86890c0a 0x76404386690bda 0x296c1cf862f0026) (w 0x38c27589ff08f2 0x1d5408a80d701ca 0x6f43774013805e 0x1e443ff804b0026)) (q (w 0x142440a800101a2 0xbe02380110482 0x1f7c5388aa50a31 0x44017805d8fc6) (w 0x2dc1628058805f 0x20443c887ff1042 0x92c28488150eaa 0xbc02380110002))) (q (q (w 0x443fd801100ba 0x904030877e8023 0xa8c0088001013a 0x2ec19c846a805f) (w 0x12ac06b8231129a 0x197c032899a808f 0x21ac30a861d040e 0x16616283310df6)) (q (w 0x9fc13781cb0acd 0x196418380270342 0x175c10388ab0c2a 0x22741d7405d880a) (w 0x76432c805f8c7e 0x1bc1c780e300ca 0x1abc02e811f1336 0x1e5441382c500b2)))))) (q (q (q (q (q (w 0x16619888170eb6 0x16402ec40b0d5d 0x2742f582410052 0x4400084330072) (w 0x1861258059805e 0x17ac014805d1029 0x402c80610146 0x17a02cc0110956)) (q (w 0x1bc1c780e303b2 0x208c061818d0c2a 0xbd43c586410052 0x17ac162850d0076) (w 0x10cc01c809d101e 0x1d4401780110002 0x16455f8059101a 0xdb416e88d0805f))) (q (q (w 0x14c2c2839f068e 0x20dc32f895d0af6 0x18742a2854d113a 0x1ae44b286150c32) (w 0x17ac553840b058a 0x401c809d0fca 0x1663f1879d0fb6 0x5ac4fe88f10a41)) (q (w 0x34002867f04ee 0x164082405d8956 0x17e008802f0fb2 0x17c3c280a300b5) (w 0x1f8c3ec80590fbe 0x400884ab005e 0xbe05e888c8023 0xa02cc0bd056d)))) (q (q (q (w 0x4408a88cb0ece 0x314023898a8007 0x9c22d83870712 0xcc4378858500a6) (w 0x232c3b387810052 0x2743e185eb0816 0x1d0c00080030072 0x1ee43e087990f76)) (q (w 0x1ecc04580110f66 0x112416640038022 0x133c277852703fa 0x112c303846d1226) (w 0x1cc404487e48023 0x44286849f0806 0xbd401d847d01b6 0x9e12580030002))) (q (q (w 0xb6303838b0059 0x111c0d2836714c5 0x33201cc49f0ce6 0xb401c841f0762) (w 0x1b5c433402d85f6 0x11b455e8713104e 0x97201cc60708de 0x1ebc3cb871501b2)) (q (w 0xc2430b88ab11ba 0x133c10a852703fa 0x112c303846f08da 0x128451b8068808f) (w 0x8cc01d803904f2 0xe63d6879508fa 0x16404085d90ad1 0x14e3d781130dbe))))) (q (q (q (q (w 0x14c064803d00ed 0x17ac3ce877f017a 0x9c0168039008e 0xf60008003022a) (w 0x1c52029c731093d 0x16637e8707005e 0x16406c825d1411 0xe3c07b4059842a)) (q (w 0x8cc44682530fca 0x1644c686130446 0xe4023803d00a6 0x4001802d0bd6) (w 0x127a01cc027022a 0xe41ac403d8536 0x36412e80d2808f 0x11bc236807b042a))) (q (q (w 0x97424340538002 0x16603d821501b2 0x1b6c02dc88d1555 0xc02c898d050e) (w 0x162c289859080bf 0x1f9430b82c51156 0x1f7c3c2802302f6 0x11c029803d00be)) (q (w 0xe44f380010006 0x4c025403d804e 0xa1c11987490a12 0xf42f58359090e) (w 0x4013803913ce 0x55410686c28027 0x221c30a82210616 0x2f44428a130e0a)))) (q (q (q (w 0x4c3ef87850e8e 0xe401e85eb06b2 0x4e0008003004e 0x263405e828700b5) (w 0xbc3f2404780b2 0x4c02387850e8e 0x279c01e85eb06b2 0x4e00180270072)) (q (w 0xec1128011093d 0x4c02e831105ea 0x60a013c0010006 0xbe255846d0eba) (w 0x11a4092829708d5 0x5dc42740398956 0x654168884b022e 0x17443a817506be))) (q (q (w 0x98417a84ab0dce 0x1b9c013802f0072 0x12ac000800300ba 0x7cc29340278026) (w 0xf630384cf05a2 0x25341da82590081 0xf417d40478956 0x12ac0518311093e)) (q (w 0x142427580ca807b 0x3aa025c115042a 0x64c30a84b5113a 0x2364284803b0056) (w 0xe40258a5b02ea 0xbc235839f0782 0x17ac0148047007a 0x4c01384ab0146))))))) (q (q (q (q (q (q (w 0xae00181150002 0x227429b831907e5 0x1d1c0118615110e 0x11ac1cf802b0f0a) (w 0x17ac0148047005e 0x4c25580270146 0x232c009c0010006 0xc016808a804f)) (q (w 0xa600981150002 0x1b84309841105f1 0x17ac3c080bd0f82 0x1e6401387670052) (w 0x1d9a013c0130f66 0xa600987b30a1a 0x9c014803d0115 0x45400080030f66))) (q (q (w 0x4543a980038026 0x45415880c68027 0x600080030026 0x16141648281048d) (w 0xd0430486591222 0x262c4b985d7040e 0x102c06c8885148e 0x13bc4714003817a)) (q (w 0x46c06b831a8027 0x23540f98228804f 0x193a014c1d712da 0x142c4f789c109f2) (w 0x2b425589fd06fe 0x10a439c402b899a 0xbe0ec80fe805b 0xf635b842708e1)))) (q (q (q (w 0x1114246835f076d 0x3d2025c03d0886 0x14e266804b056a 0xe0202cc1250889) (w 0x156a02dc0d7011e 0x1764818a7b039e 0x51202fc4270649 0x28e2030c4cd0042)) (q (w 0xb1413e85450026 0x1e5c4a989d10202 0xe7c3b240138042 0x13141fd80ab030a) (w 0x18e269833708ee 0x13f42c3810f1521 0x125419183b107d2 0x10f4196848b0ac2))) (q (q (w 0xedc3ae849d00cb 0x2a5c0b640698eba 0xff44da83e503ee 0xcb2035c3b109b2) (w 0x1ae03588ed09a6 0x1b60ce815f0311 0x4f2037c1570441 0x1d61fe83ff0762)) (q (w 0x284c071806d04d5 0xba4470406d8466 0xbc1564077822a 0x79c0c3834106da) (w 0xbfc1f8849b0b0a 0x18242d886450cb2 0x175c2ec82070742 0x8cc05e89151312))))) (q (q (q (q (w 0x191c3d3402f8816 0x9ac08586030b66 0x19c0f582270d8a 0x8cc2058705005e) (w 0x1e143f18003017a 0x143446c87db0e8a 0x4e2001c11505d2 0x1b403986030cbe)) (q (w 0x2a6a017c0e301ca 0x126a001c5eb0006 0x1ac437880bd031e 0x1244001879d0efe) (w 0x74a001c5eb05d2 0xe1c01a820f0592 0x262444d8037074e 0x26dc06c850d0a12))) (q (q (w 0x16f4163826d0dba 0x17642ed86090b92 0x1bf403b80d90bae 0x259c14a86930d76) (w 0x1e3439d87950f16 0xba417e80210f0a 0xe0201ac5eb022a 0x1f6437281bd00de)) (q (w 0xde08a850d0fc6 0x2a6a036c9270fc5 0x1e7201ac035006e 0xc01a80378246) (w 0xd646c8a9a8007 0xcb426784db0629 0x1be25580470602 0x1ce174803505d6)))) (q (q (q (w 0x22ac1658a530b21 0x25842eb82810c12 0xba440e4077823e 0x19a4341867880f3) (w 0x8cc08f80770bae 0x16cc02d811a80ef 0x9ac36286030216 0x1dc03381eb044e)) (q (w 0x5ec3f280cf0e0a 0x8cc3f187450fb6 0xd403c82e90f0a 0xec08a80730006) (w 0xb6c48989b280b7 0x13d4148893d1476 0xd4039805b00ae 0x48c3ce8a7105d6))) (q (q (w 0x19e16c8a0080b7 0x1f6417881bd0702 0x16c17487850fc6 0x48c08a80730006) (w 0x11842d24003806e 0x45428687eb0f3a 0x1f8c3f5823a806f 0xec286879d0f0a)) (q (w 0xbac001811505d2 0x8ac146897c80b7 0x304181803710e2 0x1e143eb87eb0956) (w 0x2a6c08a850d11b2 0x1ce00182e900b6 0xc3203bc04f0ff5 0xc039805b009e)))))) (q (q (q (q (q (w 0x16e26f82ba8007 0x2444298858d092d 0x81c30486830cb2 0xc6c01380d70bae) (w 0x129c3ec80fd00b6 0x2f411980490fca 0x1c32013c2e90f0a 0xf7c382802702ae)) (q (w 0x13341e485eb017a 0xd402487e5053e 0xba43c282330006 0x9e01d850d0f3a) (w 0xcb44b6866d14c5 0x10fc38283b114b6 0x1f6c3ec805b007e 0x1e1411987e50e8a))) (q (q (w 0x17c01e879d05d2 0x19c2c0403f8092 0xf242868027007e 0x12408a82e90076) (w 0xc01a829f099a 0x1efc01b402785d6 0x14343ce87850466 0x9e0138a9b05d2)) (q (w 0xae015809d02b1 0xc013803505d6 0x1af409886de8007 0x143400b86e4804f) (w 0x5e17580030076 0x5ec00a806d0151 0x49c007870d0fc6 0xba412880250512)))) (q (q (q (w 0x1b1c07481d4801f 0x128c20182270896 0x49c08a84a50c46 0x9440128289017a) (w 0x2f4091800f05d2 0x9414482e904a2 0x3e00b80350006 0x3c0938a89004d)) (q (w 0xe0018035002e 0x12ac02383010659 0xbac037804e801f 0x5c00182e9006a) (w 0xef40fb83fc8007 0xbb451e886e802b 0x7740cb40038006 0x9e0dc803a802f))) (q (q (w 0xbea01ac1dd0451 0x7e401d403783ba 0x1260ee83c8807f 0x21d202fc1dd0841) (w 0x7744d5406783ba 0x1be0ee884e80db 0x172039c9f10075 0x1db401d405d83ba)) (q (w 0x1ee345803a80f3 0xea040ca5f0075 0x2af401d4085843e 0x22e48b803a8113) (w 0xea047c1dd0a29 0x50c01d40938202 0x26615c803a812f 0xea04ec1dd0651))))) (q (q (q (q (w 0x77418a4095812a 0x2864d3803a813f 0xea015c1dd0055 0x9414440138026) (w 0x1b410b83648077 0xc01b406d80ce 0x2a61c181068147 0x1d4a05ac14f0689)) (q (w 0xa1409a40b78006 0x1cd453e86f50173 0x86c4238a528177 0x30e0df86e8817f) (w 0x22ba062c2bd14a1 0x32e54780030002 0x28415982e10e81 0x253c2f340cd80ae))) (q (q (w 0x1ccc39680cd0e6a 0x336395872104be 0x179c39a84f50ef1 0x4ac19640cf8816) (w 0x6d40e08a630366 0x211c42d82a7030a 0x2ac06b879f110e 0x1a94022825d0c2a)) (q (w 0x10c06686f70586 0x97c399872d019e 0x23439582330e42 0x2840bf408d8e56) (w 0x2fa050c0570906 0x18541e8841d06e6 0xb142f388e311ca 0x28439a88f31046)))) (q (q (q (w 0x8cc39985110db2 0x67c0b889188143 0x7c04385ed0be2 0x374443884710b6) (w 0x11412e861501be 0x28437b82c30d4a 0x7e11987170e66 0x49c09b8089085d)) (q (w 0x1c84046801f004a 0x97c399872d0e3e 0x2a3c06580030002 0xc12022c8d9003f) (w 0x187c30285b503be 0x232c00f4087858a 0x314153408d8006 0x216c29881e70a8a))) (q (q (w 0x185444388470d02 0x129c3f182330192 0x14343ce808d00ba 0x216a050c01f008a) (w 0x221c42382a703ce 0x8c3f28615058a 0x8cc286825f0006 0x1e7405087e3003e)) (q (w 0x8e00f850d011a 0x7a046c225003d 0x28600180230376 0x2fe3f984d70949) (w 0x1f9442a80870d35 0xec46582870dca 0x1f8c09380bf0a1a 0x8c050808d0a1a)))))))) (q (q (q (q (q (q (q (w 0x7e00f8003008a 0xc0008a8f0499 0x1540474023803e 0x162558005001a) (w 0x8c255805d11b1 0x734126400d803e 0x8e0018001003e 0x1240bc824904ad)) (q (w 0x3c23584cf0782 0x93454784ab008e 0x29a2007c0030002 0x257429f8049014e) (w 0x1c442bd85450992 0x20dc309840b0956 0x102c22887270cba 0x10c3dc87c30f6e))) (q (q (w 0x41268a8f000a 0x92201dc00f0006 0x1244ae81790772 0x17142bc84c90a8a) (w 0x14021840b050e 0x97c0018001049a 0x11600f84ab12f2 0x181418581e304c9)) (q (w 0x8ac022869b0c3e 0x93454784ab12f2 0xa1c001801f0002 0x15144388710808b) (w 0x10c2558045009a 0x2a3c286800f000a 0x4126825f001a 0x1f641438003003e)))) (q (q (q (w 0x934547850d0076 0x7c01180030002 0x2a3c23e800d04be 0x7c0018001049a) (w 0xd7c21a849e8047 0xf0401c8a5900ce 0x13c023800f08d6 0x3454780050046)) (q (w 0x12ac0018001049a 0x2a3a002c01f04be 0xc000824d0376 0x128a011c01f000a) (w 0x3c23583c10072 0x34011804f008e 0x7c0028127004a 0xc458400584be))) (q (q (w 0x12da006c0030f7a 0xba007c89903de 0x224c05c83d5003a 0x4243a286e50466) (w 0x7620186af06b2 0x3405e833f001e 0x10c01b808b0102 0x97c001800500d2)) (q (w 0x2e4477401f915e 0x2acc1ac80e90466 0x3400f88af0047 0x100c35786e4803f) (w 0x1405e833f0ed6 0x1a402186d9005f 0x1401b808b0102 0x1b6201cc25f0006))))) (q (q (q (q (w 0x9f414280390046 0x19200fc00d003e 0x1400183b700c6 0x25ac19d818a8073) (w 0x40c078847302da 0x11d41af8095121e 0x1401b803909f6 0xe6253825f0006)) (q (w 0x97c02180bd0039 0x134c27e848a803b 0x7400784b7067e 0x3400f80390a02) (w 0x97c0018005006e 0x42403f8892801f 0x3c0c5832f06b2 0x7c01c8043017a))) (q (q (w 0x97c0018005006e 0x100c18f86e4801f 0x13f424584d30b12 0x4440c5401d817a) (w 0xa1400e802f09aa 0x1401b800f04fa 0x97c021800d0006 0x22bc00f80390a02)) (q (w 0x1dd41ed84d8801f 0xedc4d8832d0ac2 0xedc522832c803b 0x340078022803f) (w 0x1403e87fb115e 0x6a4088400f839a 0x8e26a84c30982 0x7e1db89b1003d)))) (q (q (q (w 0x3e002807d001d 0x1d4a017ca8f0ea5 0x1f4001800f039a 0xb4400c400f800a) (w 0x134c1e340198c9e 0x158c44c85830077 0x6621580230032 0x1bc48780810ba5)) (q (w 0x6427d847f055e 0x74401d80488033 0x6600c81770116 0x226448784fb0855) (w 0xee215849e8047 0x12a401c80ed05c9 0xc01d863505ae 0x11b4011825f0032))) (q (q (w 0x14201cc005001e 0xd7c19680458856 0x5dc3ba84730ac2 0x3c001846d0072) (w 0xf1a01cc25f000a 0x25ac011847f008a 0x23bc059801a8047 0x13141978ab306b2)) (q (w 0x195442480430352 0x3c00c842b003e 0x1426a803904be 0x22bc36d81f08037) (w 0x13a40da8ab306b2 0x17bc01c888b0bd2 0xb9415e84fb09aa 0x6c0bc847f0952)))))) (q (q (q (q (q (w 0x1400780190046 0x127a00fc00304be 0xdc0c5832f01e6 0xd0c34386470006) (w 0x13ec2cd85450086 0x129c01c801b08fe 0x1412f800f0032 0x5e425482e5016a)) (q (w 0x64011801b08fe 0x3c001825f000a 0x6c012801e8037 0x7e07088d28037) (w 0x8e002803b001d 0x2a3c1d280e1086d 0x236455983590d0e 0x134c2c185450686))) (q (q (w 0x8c2258483078e 0x129c215801d0086 0x97c002800f0032 0x6600d80570072) (w 0x2acc1ac8a8f003d 0x1514445804311b2 0x1dec3ba8473057a 0x15c00c847f0952)) (q (w 0x97c00780390036 0x2194380400f800a 0x192c13e83df0216 0x161c0ba80ab0136) (w 0x1e41db808500ea 0x10344774019865a 0x177200dc27d1126 0x100c1ec898b06aa)))) (q (q (q (w 0x10c05e801b0b0e 0xd6445782330032 0x15943a987fb156e 0x131c168832f065a) (w 0x2a3c040803f0ba6 0x23dc28381b500de 0x3c002825f0006 0x5447881668033)) (q (w 0xcc01e83b70096 0x133450184c10332 0x5600780050032 0x23c402f808502d1) (w 0x17d402c81250736 0x54180835f055e 0x6fc4774015801e 0xd6454788af1166))) (q (q (w 0xedc0354019956e 0x3c00180188037 0xa7436f401991b2 0x1e643d1879d0e3e) (w 0x11c421f401d8006 0xa41a7401f891a 0x7c09084ed0112 0x6c26682bb09be)) (q (w 0x1415d80188047 0x43400383c48053 0xd40fa848f002e 0xf841a7835711aa) (w 0x7c09084ed03b6 0x6c011802909be 0x97c0018019099a 0x5600a800f000a))))) (q (q (q (q (w 0x1400a88a90031 0x6c407480a8802b 0x22cc457814b01aa 0xc55987fb156e) (w 0x5e547800f06b2 0x343fd813b115d 0x236400a8017151e 0x5e1db8098801b)) (q (w 0x23b40fe84030479 0x133400b832712da 0x5c00e8042802f 0x1e64006800504be) (w 0x3c3d787a30006 0x5e54780150f42 0x1edc3d982df0469 0xc39087b90f86))) (q (q (w 0x5c11980ba8037 0x7600780150036 0x1dc200fc0c30e51 0x6fc375402388a2) (w 0x7400f80230e56 0x3400a800f0036 0xbc5478017000a 0x3c16640178006)) (q (w 0x21c43b8401b802e 0x232c112850d0fb2 0x3c00280030036 0x6ec00b800d002a) (w 0x62006c003002e 0x36006800503ae 0xe8c007832b093d 0x3400c8005099a)))) (q (q (q (w 0x162413e88e2801b 0xcb445d84d309de 0x15141af8027086a 0x2b40d68559067e) (w 0x2adc16280730956 0xd644598047012e 0x97c006800504aa 0x814418400f8006)) (q (w 0x3c03b8ab3156e 0x1412a80031166 0x9341ac80c104be 0x236454788d9001a) (w 0x56283806e801f 0x5e54780b7001d 0x13c5478221018d 0x3c0938003002e))) (q (q (w 0x3ec02c4017801a 0x5dc00a401986c6 0xd7c19684d3013e 0x954023801900ce) (w 0x5f43d540158956 0x228c1e18249064e 0x1b200cc4ab0082 0x12ac00c80070016)) (q (w 0x1c00a8036800f 0xc0078025002e 0x3412f800504aa 0xdfc285802c800f) (w 0x342558007015a 0x2a2c38e4005800a 0x1e0018001000a 0x2364545800501a5))))))) (q (q (q (q (q (w 0x1c9428680068017 0x23f2000c0030002 0x1dfa003c0050006 0x182006c0051516) (w 0x2c00280031516 0x3c5458012801f 0x2c002800d000e 0x1c00188ca800f)) (q (w 0x1f4005400d8002 0x16c150400f8002 0x29cc22580530332 0x1e143ec87e50ee2) (w 0x34007809d0a1a 0x140018007044a 0x82007c00b0002 0x2c00280931516))) (q (q (w 0x3c015800b12da 0x23aa007c0010016 0x1be44a9820704fa 0x10b437e80210586) (w 0xc3c0877f0122 0x4e003800b000a 0x22dc15d85030a35 0x133439b89d70856)) (q (w 0x5401e8992802b 0x2c000800f0026 0x2c410e8442802f 0x444a9848d058a) (w 0x2741d1879d0dca 0x5c2f582cd0a1a 0x1c0098015001a 0x2c00084cd0006)))) (q (q (q (w 0x15b4048400d801e 0x1ec13a815b0a36 0x75c26680050006 0x10ac15d837d0946) (w 0x46000800b005a 0x6bc29c803104f5 0x2428d8a75034e 0x13fc00880a30ada)) (q (w 0x75c293802d084a 0x4266800f001a 0x143400340098016 0x1e00487250002) (w 0x49c06383450ea5 0x60018001000e 0x417b8005027d 0x2001c2e70003))) (q (q (w 0x258c000400585de 0x61798000800f 0xa140fd81e304d1 0x28f40034009815e) (w 0x3604180068017 0x17642d880090dc9 0x1efc08f40098a1a 0x232c003850d0012)) (q (w 0x232a004c0070006 0x28f2007c0070006 0x1b92004c0070012 0x1ecc0f581e5111e) (w 0x2400380710006 0x140068007147a 0xbf428680a48007 0x2c0018007001e))))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h95 h97 h103 h104 h115 h117
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2505101 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4131,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1187,(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨(R Z402 u104 104),Z1398,Z2370,Z3833⟩,⟨Z664,Z1618,Z2793,Z3946⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),Z3112,Z4035⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1225,Z2252,Z3620⟩,⟨(R u65 Z447 65),(R Z1441 u76 76),(R (R Z2484 u111 111) u128 128),Z3873⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),(R (R Z2907 u119 119) u128 128),Z3966⟩,⟨(R u18 Z981 18),Z2067,(R (R Z3227 u125 125) u128 128),Z4055⟩⟩,⟨⟨(R u1 Z205 1),Z1271,(R Z2324 u111 111),Z3716⟩,⟨Z536,Z1502,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3904⟩,⟨Z790,(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z3986⟩,⟨Z1070,Z2109,Z3415,Z4077⟩⟩,⟨⟨Z307,Z1344,Z2344,Z3763⟩,⟨Z628,Z1545,(R u117 Z2736 117),(R Z3925 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u117 Z1888 117),Z3003,Z4016⟩,⟨(R u55 Z1133 55),(R u98 Z2154 98),Z3488,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,Z2228,Z3591⟩,⟨(R u1 Z408 1),Z1403,Z2376,Z3841⟩,⟨Z695,(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2814 55) 63),Z3951⟩,⟨(R Z940 u51 51),(R u55 Z1968 55),(R (R Z3122 u123 123) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z118 65),Z1229,Z2261,Z3637⟩,⟨(R Z484 u2 2),(R (R Z1470 u31 31) u61 61),(R (R Z2511 u51 51) u53 53),Z3878⟩,⟨Z778,(R u98 Z1740 98),(R (R Z2911 u104 104) u128 128),Z3971⟩,⟨(R u82 Z998 82),Z2083,Z3321,Z4061⟩⟩,⟨⟨(R u65 Z226 65),Z1282,(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z557,Z1508,Z2647,Z3909⟩,⟨Z795,(R u34 Z1812 34),Z2968,Z3995⟩,⟨(R u18 Z1089 18),Z2117,Z3434,Z4083⟩⟩,⟨⟨Z314,(R (R Z1366 u31 31) u59 59),Z2356,Z3774⟩,⟨Z634,(R u127 (R u95 Z1586 95) 127),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3930 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),Z3012,Z4020⟩,⟨(R u55 Z1145 55),Z2166,Z3496,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4145,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1205,Z2233,Z3596⟩,⟨(R u1 Z420 1),Z1412,Z2435,Z3858⟩,⟨Z706,(R Z1658 u128 128),Z2859,Z3958⟩,⟨(R u115 Z961 115),(R Z1980 u47 47),(R (R Z3199 u61 61) u64 64),Z4046⟩⟩,⟨⟨(R u65 Z129 65),Z1247,(R Z2275 u76 76),Z3644⟩,⟨Z519,(R u95 Z1475 95),(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨Z782,Z1751,(R (R Z2934 u59 59) u61 61),Z3978⟩,⟨(R u82 Z1011 82),Z2091,Z3333,Z4065⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),Z2332,Z3739⟩,⟨Z588,Z1514,(R u115 Z2680 115),Z3915⟩,⟨Z812,(R u98 Z1828 98),Z2989,Z3999⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),Z3452,Z4099⟩⟩,⟨⟨Z320,(R u95 Z1372 95),Z2361,Z3800⟩,⟨Z651,(R u127 (R u95 Z1594 95) 127),Z2773,(R Z3937 u76 76)⟩,⟨(R u18 Z890 18),(R u34 Z1918 34),Z3017,Z4025⟩,⟨(R u95 Z1157 95),(R (R Z2195 u47 47) u59 59),Z3524,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1218,Z2241,Z3616⟩,⟨(R u1 Z426 1),Z1427,(R (R Z2459 u47 47) u64 64),Z3863⟩,⟨Z735,(R u34 (R u1 Z1669 1) 34),(R u55 Z2866 55),Z3962⟩,⟨Z970,Z2020,Z3221,Z4050⟩⟩,⟨⟨Z161,Z1259,(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨Z529,(R u95 Z1485 95),(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨Z786,(R u115 Z1782 115),Z2947,Z3982⟩,⟨(R u117 Z1053 117),Z2100,Z3372,Z4070⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1325 82),Z2339,Z3758⟩,⟨Z621,Z1536,Z2691,(R Z3919 u76 76)⟩,⟨Z823,(R u98 Z1841 98),Z2995,Z4011⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3463,(R Z4105 u103 103)⟩⟩,⟨⟨Z377,(R u95 Z1384 95),Z2365,Z3817⟩,⟨Z657,(R u127 (R u95 Z1599 95) 127),(R u117 Z2783 117),Z3942⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z4031⟩,⟨(R u95 Z1166 95),Z2211,Z3560,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1190,Z2223,Z3578⟩,⟨(R Z403 u104 104),Z1399,Z2371,Z3835⟩,⟨Z665,(R Z1627 u31 31),Z2794,Z3947⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1955 u104 104),(R (R Z3118 u123 123) u128 128),Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1226,Z2254,Z3632⟩,⟨(R u65 Z449 65),Z1447,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3874⟩,⟨(R u95 Z756 95),(R u98 Z1736 98),(R (R Z2908 u104 104) u119 119),Z3967⟩,⟨(R u18 Z983 18),Z2070,Z3317,Z4056⟩⟩,⟨⟨(R u1 Z206 1),Z1274,(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z551,Z1503,(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z3906 u103 103)⟩,⟨Z791,(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨(R u18 Z1077 18),(R Z2112 u97 97),Z3417,Z4078⟩⟩,⟨⟨Z308,(R Z1362 u31 31),Z2345,Z3764⟩,⟨Z630,Z1546,(R u117 Z2745 117),(R Z3926 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 Z1898 117),Z3004,Z4017⟩,⟨(R u55 Z1136 55),(R u98 Z2157 98),Z3489,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1199,Z2229,Z3593⟩,⟨(R u1 Z411 1),Z1404,Z2377,Z3848⟩,⟨Z699,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),Z3952⟩,⟨(R u115 Z950 115),(R u55 Z1970 55),Z3177,Z4041⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2266,Z3639⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R u117 (R u115 Z2525 115) 117),Z3879⟩,⟨Z779,(R u98 Z1742 98),Z2912,Z3972⟩,⟨(R u82 Z1000 82),Z2086,Z3325,Z4062⟩⟩,⟨⟨(R u65 Z227 65),Z1288,Z2329,Z3733⟩,⟨Z558,Z1509,(R Z2670 u51 51),Z3910⟩,⟨Z796,(R u34 Z1813 34),Z2969,Z3996⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3437,Z4085⟩⟩,⟨⟨Z315,(R (R Z1367 u31 31) u59 59),Z2357,Z3794⟩,⟨Z643,(R u127 (R u95 Z1588 95) 127),(R (R u117 Z2751 117) u125 125),(R Z3931 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z3013,(R Z4022 u103 103)⟩,⟨(R u55 Z1148 55),Z2170,Z3498,Z4116⟩⟩⟩,⟨⟨⟨⟨Z88,Z4146,Z88,Z88⟩,Z1212,Z2235,Z3613⟩,⟨(R u1 Z421 1),Z1413,Z2450,Z3859⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R u55 Z2860 55),Z3959⟩,⟨(R u115 Z962 115),Z2013,(R (R Z3200 u61 61) u64 64),Z4047⟩⟩,⟨⟨(R u65 Z130 65),Z1248,Z2276,Z3680⟩,⟨Z522,Z1478,(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨Z783,Z1753,(R (R Z2935 u59 59) u61 61),Z3979⟩,⟨(R u82 Z1012 82),Z2093,Z3337,(R Z4067 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2333,Z3741⟩,⟨Z589,Z1515,(R u115 Z2681 115),Z3916⟩,⟨Z813,(R u98 Z1829 98),Z2990,Z4000⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3456,Z4101⟩⟩,⟨⟨Z323,(R u95 Z1378 95),Z2362,Z3810⟩,⟨Z652,(R u127 (R u95 Z1595 95) 127),(R Z2776 u53 53),(R Z3938 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z3071,Z4026⟩,⟨(R u95 Z1160 95),(R (R Z2196 u47 47) u59 59),Z3536,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1222,Z2242,Z3617⟩,⟨(R u65 Z434 65),Z1429,(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1719 34),(R u55 Z2869 55),Z3963⟩,⟨(R u18 Z971 18),Z2029,(R (R Z3224 u125 125) u128 128),Z4051⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1260,(R (R Z2302 u47 47) u61 61),Z3703⟩,⟨Z530,Z1490,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨Z787,(R u115 Z1792 115),Z2948,Z3983⟩,⟨(R u117 Z1059 117),Z2102,Z3385,Z4071⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1329 82),Z2341,Z3759⟩,⟨Z622,Z1539,Z2692,(R Z3922 u76 76)⟩,⟨(R Z824 u76 76),(R Z1850 u104 104),Z2997,Z4013⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3464,(R Z4106 u103 103)⟩⟩,⟨⟨Z378,(R Z1391 u123 123),Z2367,Z3823⟩,⟨Z659,(R u95 Z1600 95),(R u117 Z2787 117),Z3943⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64),Z4032⟩,⟨(R Z1178 u119 119),(R (R Z2217 u111 111) u123 123),Z3561,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1191,Z2224,Z3579⟩,⟨(R Z405 u104 104),Z1400,Z2374,Z3837⟩,⟨Z671,(R (R Z1628 u31 31) u64 64),Z2795,(R Z3949 u103 103)⟩,⟨Z917,(R u55 Z1961 55),(R (R Z3119 u123 123) u128 128),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1227,Z2255,Z3633⟩,⟨(R u65 Z450 65),Z1464,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3875⟩,⟨(R Z772 u111 111),(R u98 Z1737 98),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3969 u103 103)⟩,⟨(R u18 Z985 18),Z2076,Z3318,Z4057⟩⟩,⟨⟨(R u1 Z207 1),Z1277,(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨Z554,Z1504,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3907⟩,⟨Z793,(R u34 Z1810 34),Z2965,(R Z3993 u103 103)⟩,⟨(R u18 Z1082 18),(R Z2114 u97 97),Z3424,(R Z4079 u103 103)⟩⟩,⟨⟨Z309,(R (R Z1363 u31 31) u59 59),Z2351,Z3765⟩,⟨Z632,Z1547,(R (R (R u117 Z2747 117) u119 119) u125 125),(R (R Z3928 u76 76) u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u97 97) u103 103),Z3007,Z4018⟩,⟨(R u55 Z1139 55),(R u98 Z2160 98),Z3491,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4139,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1202,Z2230,Z3594⟩,⟨(R u1 Z414 1),Z1406,Z2380,Z3849⟩,⟨Z701,(R u95 Z1635 95),(R u63 (R u55 Z2826 55) 63),Z3954⟩,⟨(R u115 Z952 115),(R u55 Z1974 55),Z3196,Z4042⟩⟩,⟨⟨(R u65 Z127 65),Z1239,(R Z2271 u76 76),Z3641⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z780,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z3974⟩,⟨(R u82 Z1007 82),Z2088,Z3327,Z4063⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1293 18),Z2330,Z3735⟩,⟨(R Z559 u76 76),Z1510,(R u115 Z2678 115),Z3911⟩,⟨Z797,(R u34 Z1815 34),Z2977,Z3997⟩,⟨(R u18 Z1095 18),(R u34 Z2122 34),Z3439,Z4087⟩⟩,⟨⟨Z317,(R u95 Z1368 95),Z2358,Z3795⟩,⟨Z648,(R u127 (R u95 Z1589 95) 127),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3933 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z3015,Z4023⟩,⟨(R Z1150 u31 31),(R (R Z2191 u47 47) u59 59),Z3505,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4148,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1215,Z2236,Z3614⟩,⟨(R u1 Z423 1),Z1414,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),(R u55 Z2863 55),Z3960⟩,⟨(R u115 Z963 115),Z2016,(R (R Z3201 u61 61) u64 64),Z4048⟩⟩,⟨⟨Z146,Z1251,(R (R Z2297 u47 47) u61 61),Z3683⟩,⟨Z524,Z1479,(R u98 (R u82 Z2577 82) 98),Z3898⟩,⟨Z784,(R Z1769 u51 51),(R (R Z2938 u59 59) u61 61),Z3980⟩,⟨Z1023,Z2096,Z3339,Z4068⟩⟩,⟨⟨Z249,(R u82 Z1319 82),Z2335,Z3745⟩,⟨Z590,Z1516,(R u115 Z2682 115),Z3917⟩,⟨Z818,(R u98 Z1839 98),Z2992,Z4009⟩,⟨(R u82 Z1113 82),(R u34 Z2135 34),Z3460,(R Z4103 u103 103)⟩⟩,⟨⟨Z353,(R u95 Z1379 95),Z2363,Z3813⟩,⟨Z653,(R u127 (R u95 Z1597 95) 127),(R u117 Z2781 117),(R Z3939 u76 76)⟩,⟨(R u82 Z902 82),(R u34 Z1923 34),(R (R Z3092 u59 59) u64 64),Z4027⟩,⟨Z1161,Z2198,Z3546,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1223,Z2243,Z3618⟩,⟨(R u65 Z443 65),Z1433,Z2474,Z3866⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1723 34),Z2898,Z3964⟩,⟨(R u18 Z972 18),Z2031,(R (R Z3225 u125 125) u128 128),(R Z4053 u103 103)⟩⟩,⟨⟨Z194,Z1265,Z2307,Z3704⟩,⟨Z531,Z1500,(R u115 Z2623 115),Z3902⟩,⟨Z788,(R (R Z1794 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z3984⟩,⟨(R u117 Z1065 117),Z2103,Z3395,Z4075⟩⟩,⟨⟨Z300,(R u82 Z1332 82),Z2342,Z3760⟩,⟨Z624,Z1541,Z2699,(R Z3923 u76 76)⟩,⟨(R Z826 u76 76),Z1852,Z2998,Z4014⟩,⟨Z1129,(R u98 Z2151 98),Z3465,(R Z4107 u103 103)⟩⟩,⟨⟨Z393,Z1394,Z2368,Z3824⟩,⟨Z660,Z1606,(R u117 Z2788 117),Z3944⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R Z3097 u64 64),Z4033⟩,⟨Z1182,(R (R Z2219 u111 111) u123 123),Z3572,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,Z2226,Z3589⟩,⟨Z406,Z1401,Z2375,Z3840⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),Z2805,Z3950⟩,⟨Z934,(R u55 Z1964 55),(R (R Z3120 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1228,Z2257,Z3635⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),Z2488,Z3876⟩,⟨Z777,(R u98 Z1739 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3970⟩,⟨(R u82 Z997 82),Z2080,Z3319,Z4058⟩⟩,⟨⟨(R u1 Z211 1),Z1280,(R Z2327 u125 125),Z3722⟩,⟨Z556,Z1506,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3908⟩,⟨Z794,(R u34 Z1811 34),Z2966,(R Z3994 u103 103)⟩,⟨(R u18 Z1083 18),(R Z2115 u97 97),Z3432,Z4081⟩⟩,⟨⟨Z310,(R (R Z1364 u31 31) u59 59),Z2354,Z3773⟩,⟨Z633,(R u127 (R u95 Z1583 95) 127),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3929 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z3010,Z4019⟩,⟨(R u55 Z1142 55),(R u98 Z2163 98),Z3495,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1204,Z2231,Z3595⟩,⟨(R u1 Z417 1),Z1407,Z2381,Z3854⟩,⟨Z703,(R u95 Z1640 95),(R u55 (R (R Z2829 u51 51) u53 53) 55),Z3957⟩,⟨(R u115 Z953 115),(R u55 Z1977 55),(R (R Z3198 u61 61) u64 64),Z4043⟩⟩,⟨⟨(R u65 Z128 65),Z1242,(R Z2273 u76 76),Z3642⟩,⟨Z518,(R u95 Z1474 95),(R u34 (R u18 Z2557 18) 34),(R Z3895 u76 76)⟩,⟨Z781,Z1746,(R (R Z2933 u59 59) u61 61),Z3977⟩,⟨(R u82 Z1009 82),Z2089,Z3328,Z4064⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2331,Z3737⟩,⟨Z571,Z1513,(R u115 Z2679 115),Z3914⟩,⟨Z807,(R u98 Z1827 98),Z2978,Z3998⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3445,Z4095⟩⟩,⟨⟨Z318,Z1369,Z2359,Z3799⟩,⟨Z650,(R u127 (R u95 Z1592 95) 127),Z2753,(R Z3936 u76 76)⟩,⟨(R u18 Z886 18),(R u34 Z1917 34),Z3016,Z4024⟩,⟨Z1156,(R (R Z2193 u47 47) u59 59),Z3521,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4149,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1217,Z2240,Z3615⟩,⟨(R u1 Z424 1),Z1424,(R (R Z2458 u47 47) u64 64),Z3861⟩,⟨Z729,(R u34 (R u1 Z1668 1) 34),(R u55 Z2865 55),Z3961⟩,⟨Z964,Z2019,Z3220,Z4049⟩⟩,⟨⟨Z158,Z1256,(R (R Z2299 u47 47) u61 61),Z3684⟩,⟨Z525,(R u95 Z1484 95),(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨Z785,(R u115 Z1780 115),Z2946,Z3981⟩,⟨(R Z1046 u53 53),Z2097,Z3341,Z4069⟩⟩,⟨⟨Z261,(R u82 Z1323 82),Z2337,Z3756⟩,⟨Z618,Z1535,Z2690,(R Z3918 u76 76)⟩,⟨Z819,(R u98 Z1840 98),Z2994,Z4010⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),Z3462,(R Z4104 u103 103)⟩⟩,⟨⟨Z372,Z1381,Z2364,Z3816⟩,⟨Z654,(R u127 (R u95 Z1598 95) 127),(R u117 Z2782 117),Z3940⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),Z4030⟩,⟨(R u95 Z1163 95),Z2205,Z3553,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1224,Z2250,Z3619⟩,⟨(R u65 Z446 65),Z1438,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3868⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3965⟩,⟨(R u18 Z974 18),Z2064,(R (R Z3226 u125 125) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z195 1),Z1268,(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z532,Z1501,(R u115 Z2624 115),Z3903⟩,⟨Z789,Z1799,(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨(R u117 Z1069 117),Z2106,Z3412,Z4076⟩⟩,⟨⟨Z305,Z1341,Z2343,Z3762⟩,⟨Z626,Z1542,(R u117 Z2732 117),(R Z3924 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 Z1886 117),Z3001,Z4015⟩,⟨Z1130,(R u98 Z2152 98),Z3467,(R Z4110 u103 103)⟩⟩,⟨⟨(R Z401 u104 104),Z1395,Z2369,Z3830⟩,⟨Z663,Z1617,(R u117 Z2789 117),Z3945⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z3111,Z4034⟩,⟨Z1184,(R (R Z2221 u111 111) u123 123),Z3574,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
