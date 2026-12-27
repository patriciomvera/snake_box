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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117658348077086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 14564270279) (lf 132506990739632)) (node (node (lf 87420906365063) (lf 131953878499386) (lf 87420906365063) (lf 87420906365063)) (lf 35737416572945) (lf 133605092909203) (lf 1139544861982818492)) (node (lf 48932092911641) (lf 1515577) (lf 1117015867454570708) (lf 3522881)) (node (lf 35736342749201) (lf 139101174472861) (lf 1990883) (lf 3506553))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 12550758539) (lf 1663115) (lf 2007157)) (node (node (lf 792721505079378056) (lf 15033172035) (lf 792721505079378056) (lf 792721505079378056)) (lf 7084346957107568115856) (lf 14832804051) (lf 3277077)) (node (lf 50031738740763) (lf 136901614297269) (lf 120960977551514) (lf 3162451)) (node (lf 106113677893777) (lf 1433759) (lf 15570878630) (lf 105562780467216))) (node (node (node (lf 2885787659) (lf 100067235512366) (lf 2885787659) (lf 2885787659)) (lf 11879686285) (lf 14832738445) (lf 136905641074869)) (node (node (lf 12013723795) (lf 131956025983066) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 119311441748119) (lf 3227941)) (node (lf 1286173) (lf 12685107355) (lf 123709890978005) (lf 3440993)) (node (lf 10773348927599370633250) (lf 614467) (lf 15906463915) (lf 12885426200))) (node (node (node (lf 13624500363) (lf 117659958689846) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 63228026200147) (lf 136905574121688)) (node (node (lf 47832447000599) (lf 16912449637) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3359031)) (node (lf 1288047087694594062) (lf 68723839311925) (lf 8265136760400524181660) (lf 3211631)) (node (lf 12282306727) (lf 1646791) (lf 139104396091597) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 15369224222) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 14564270217) (lf 1990771)) (node (node (lf 10671480971) (lf 12885450816) (lf 10671480971) (lf 10671480971)) (lf 97318524526737) (lf 1089990970819895442) (lf 3227907)) (node (lf 84628054252200188107194376) (lf 35737953558553) (lf 1794139) (lf 3227973)) (node (lf 35736342732825) (lf 9298023808194401697948) (lf 958565) (lf 3375485))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 6241755211) (lf 68727597867061)) (node (node (lf 1812111379) (lf 16912449603) (lf 1812111379) (lf 1812111379)) (lf 63225610002451) (lf 16443449557) (lf 3490073)) (node (lf 120407194837147) (lf 136902151184553) (lf 53332555817045) (lf 3490135)) (node (lf 864779649745649808) (lf 11806208974138999439392) (lf 13282160193960214593576) (lf 123154966773776))) (node (node (node (lf 2885902347) (lf 117659421818926) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 1654982) (lf 9150688575524852891828)) (node (node (lf 14161436819) (lf 15033213024) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 118761685926038) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 12550758555) (lf 139103053766869) (lf 3162467)) (node (lf 1417385) (lf 696393) (lf 15839346858) (lf 15033171992))) (node (node (node (lf 95118293082253) (lf 15369420854) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 63228026183699) (lf 2072701)) (node (node (lf 30238650327047) (lf 138554572243056) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828646) (lf 53332287234073) (lf 3522871)) (node (lf 10805829775) (lf 68723570745373) (lf 1585320401323098192) (lf 3391859)) (node (lf 12282290311) (lf 14430036103) (lf 925743) (lf 15369207836)))) (node (node (node (node (lf 1105927) (lf 138549069316126) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 1486237360156401730) (lf 1666395641519685682)) (node (node (lf 11745353871) (lf 12885729344) (lf 11745353871) (lf 11745353871)) (lf 132503030849681) (lf 7852433491) (lf 3350935)) (node (lf 32437539397651) (lf 66524279136281) (lf 1558296054712582170) (lf 3162439)) (node (lf 53330676293661) (lf 1581239) (lf 2007269) (lf 3539325))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 5436448781) (lf 139104933028083)) (node (node (lf 5570224147) (lf 15369683030) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 9003002018649834406036) (lf 3490077)) (node (lf 120407060603019) (lf 33539064487963) (lf 68725718605909) (lf 3440987)) (node (lf 417827) (lf 1441187618644951072) (lf 16712016073) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 15369355310) (lf 10403029131) (lf 10403029131)) (lf 3288719399) (lf 62128917192781) (lf 66528305946681)) (node (node (lf 10182981059645553156114) (lf 136354475212896) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852236853) (lf 53332287348821) (lf 3309867)) (node (lf 103914654638221) (lf 35738222026805) (lf 139103053766813) (lf 3342691)) (node (lf 1876141) (lf 1876169) (lf 68726792233005) (lf 16241279000))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 120410953392339) (lf 1711436585662906428)) (node (lf 118208171532435) (lf 12416639155) (lf 136903762043093) (lf 3440955)) (node (lf 1318945) (lf 139100906021045) (lf 123709890961569) (lf 3277173)) (node (lf 3825541159) (lf 5436416071) (lf 7584194641) (lf 138548935098396)))) (node (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 12550774955) (lf 14698520779) (lf 134156727894226)) (node (node (lf 88520417992841) (lf 136352327729216) (lf 88520417992841) (lf 88520417992841)) (lf 106114751733905) (lf 7852499029) (lf 3383707)) (node (lf 32437673615379) (lf 66524816023593) (lf 120410684874907) (lf 3162443)) (node (lf 53330676293649) (lf 1532079) (lf 15235342503) (lf 86871082516496))) (node (node (node (lf 92368641532038) (lf 16643981347) (lf 92368641532038) (lf 92368641532038)) (lf 12684992683) (lf 14832738507) (lf 139104664576181)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 1540279456911474710) (lf 3490079)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 68725987057749) (lf 3277149)) (node (lf 1466531) (lf 12953526433) (lf 132506789159081) (lf 1335320))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 3154436111) (lf 62128917192721) (lf 1693419987324829752)) (node (node (lf 1237015) (lf 16241279077) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 66526963769431) (lf 3162419)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 123709890863261) (lf 3178861)) (node (lf 30239724216359) (lf 125358554317000) (lf 16175177901) (lf 95667980976156))) (node (node (node (lf 25840603750411) (lf 119859250413626) (lf 25840603750411) (lf 25840603750411)) (lf 35737416622097) (lf 120410819158163) (lf 139104597410012)) (node (lf 819742003734659206) (lf 12282388631) (lf 136904298930389) (lf 3375425)) (node (lf 53328528793629) (lf 106115557138589) (lf 15101296800) (lf 3375481)) (node (lf 7046897705) (lf 5973352521) (lf 7583965233) (lf 100066161770526))))) (node (node (node (node (node (lf 1138823) (lf 119857371365406) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 15638012103) (lf 16175169712)) (node (node (lf 9731956871) (lf 133053390143546) (lf 9731956871) (lf 9731956871)) (lf 62126769446953) (lf 133605361344659) (lf 3162371)) (node (lf 84628054252200188107210772) (lf 35737953558581) (lf 1117012018962530504) (lf 3547567)) (node (lf 53328528793617) (lf 139100905971869) (lf 827491) (lf 3539321))) (node (node (node (lf 9597689991) (lf 1335363) (lf 9597689991) (lf 9597689991)) (lf 6862972516324592599178) (lf 14698504331) (lf 68727597867123)) (node (node (lf 792721505079361672) (lf 16107044931) (lf 792721505079361672) (lf 792721505079361672)) (lf 1466419) (lf 16443416787) (lf 3326229)) (node (lf 50031738707987) (lf 136902151184567) (lf 990912328639266970) (lf 3359063)) (node (lf 123705863938193) (lf 864793395251757214) (lf 15168225446) (lf 9664225296))) (node (node (node (lf 1812062219) (lf 102266258800686) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 15906480269) (lf 139104664330421)) (node (node (lf 14161207443) (lf 133055537627226) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 118211661586583) (lf 3260709)) (node (lf 51129237069845) (lf 103916399648939) (lf 123709890977997) (lf 3490145)) (node (lf 1384611) (lf 680003) (lf 15839543498) (lf 548888))) (node (node (node (lf 42333143965709) (lf 119858981978166) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 63228026216531) (lf 136905574121656)) (node (node (lf 30238650327059) (lf 16913309820) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 66526963769429) (lf 3408183)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 9298154428528259072156) (lf 3244399)) (node (lf 11342766215) (lf 13490512007) (lf 139104396091565) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 131951999451166) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 15638012041) (lf 64329148424243)) (node (node (lf 11745222795) (lf 117660629778496) (lf 11745222795) (lf 11745222795)) (lf 132503030849709) (lf 1744981) (lf 3260675)) (node (lf 1269787) (lf 66524816023607) (lf 51133398278171) (lf 3260741)) (node (lf 53328528777241) (lf 9298023808194401632412) (lf 1876195) (lf 3391869))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 3020251149) (lf 7315497035) (lf 112434528969722038816768052)) (node (node (lf 3422724115) (lf 119861129461846) (lf 3422724115) (lf 3422724115)) (lf 92484965266054652776169490) (lf 14564368533) (lf 3522841)) (node (lf 102814874558611) (lf 864792845495992488) (lf 53332555817037) (lf 3539287)) (node (lf 1008911880453079184) (lf 1441187618913452080) (lf 16712081641) (lf 131951059927056))) (node (node (node (lf 5033385995) (lf 119858445107246) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 1654926) (lf 9298262528114529304756)) (node (node (lf 1220629) (lf 15369764960) (lf 1220629) (lf 1220629)) (lf 3825639445) (lf 118761685827734) (lf 3309863)) (node (lf 121506840682651) (lf 102816351084699) (lf 121510733455517) (lf 3195235)) (node (lf 1482921) (lf 11953940565911115726914) (lf 129757540335786) (lf 827416))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 68727329235005)) (node (node (lf 47830836371463) (lf 136355683172466) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828630) (lf 66526963769369) (lf 3211577)) (node (lf 10671579279) (lf 106115557187741) (lf 1585320401323098144) (lf 3424627)) (node (lf 6715398561535624495238) (lf 1630343) (lf 24562761774) (lf 131951865233436)))) (node (node (node (node (lf 1006706695) (lf 11677319203) (lf 1006706695) (lf 1006706695)) (lf 32438747488267) (lf 1486229663507824650) (lf 1666395090623021106)) (node (node (lf 6420178585566483398790) (lf 15369502784) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751766673) (lf 6241853525) (lf 3449251)) (node (lf 50029725442067) (lf 35737953542169) (lf 1558295504352788506) (lf 3211591)) (node (lf 35736342700049) (lf 1581231) (lf 15638225095) (lf 3383707))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 7315628109) (lf 136905641320661)) (node (node (lf 3422773267) (lf 131955757547606) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 1761367) (lf 3359007)) (node (lf 120409073885339) (lf 33539064422427) (lf 68725718605901) (lf 3490139)) (node (lf 811043) (lf 12953559217) (lf 16712016041) (lf 10469212184))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (lf 3288719375) (lf 53331750395921) (lf 1693419988130267224)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 12416622771) (lf 66526426882133) (lf 3326251)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 139103322218709) (lf 3211625)) (node (lf 1876149) (lf 1745101) (lf 13429734148748914294828) (lf 16643981336))) (node (node (node (lf 17043571204107) (lf 105565599039546) (lf 17043571204107) (lf 17043571204107)) (lf 1450033) (lf 133605092925651) (lf 1711436585126035516)) (node (lf 118209782145171) (lf 101717107957911) (lf 123709622509769) (lf 3506491)) (node (lf 18144022470681) (lf 103916399599773) (lf 15101296856) (lf 3309941)) (node (lf 3825606697) (lf 5973286983) (lf 7584194609) (lf 10603487262)))) (node (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 11611234443) (lf 13758980235) (lf 134156727894194)) (node (node (lf 97317584773263) (lf 138551351017536) (lf 97317584773263) (lf 97317584773263)) (lf 132504104607913) (lf 6241820693) (lf 3244303)) (node (lf 50029859659795) (lf 66524816023577) (lf 120960977617098) (lf 3260747)) (node (lf 123705863954589) (lf 1532063) (lf 15571108038) (lf 95667175669776))) (node (node (node (lf 109962438189190) (lf 16644333688) (lf 109962438189190) (lf 109962438189190)) (lf 11611234445) (lf 15906480331) (lf 134706483601589)) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 1540279456911376406) (lf 3522847)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 68725987057741) (lf 3318163)) (node (lf 1859747) (lf 12953460897) (lf 9150666052578913616040) (lf 11677319192))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 11142049619144025096206) (lf 1728595) (lf 136905641238745)) (node (node (lf 17044108140563) (lf 16242221170) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 53332287348761) (lf 3277107)) (node (lf 8117414157133615890572) (lf 33539064438813) (lf 139103322218653) (lf 3244397)) (node (lf 30239724199943) (lf 1630279) (lf 16980484301) (lf 100066027552796))) (node (node (node (lf 25840603750407) (lf 123157785346106) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446959) (lf 133604958691475) (lf 139104597409980)) (node (lf 963857191810515078) (lf 100617327796375) (lf 136904298930377) (lf 3408193)) (node (lf 18144022437905) (lf 139101174472885) (lf 15101264032) (lf 3408249)) (node (lf 89464347826477860678582280) (lf 7047094345) (lf 132507057856689) (lf 102265185058846))))) (node (node (node (node (node (lf 1204359) (lf 123155906297886) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 13490512009) (lf 16175136944)) (node (node (lf 10671497359) (lf 136351925076026) (lf 10671497359) (lf 10671497359)) (lf 62126769446929) (lf 981902380739747986) (lf 3187075)) (node (lf 84628054252196339615170568) (lf 66524279136309) (lf 1117015867454570696) (lf 3178821)) (node (lf 53330676293663) (lf 139100905906333) (lf 860261) (lf 3187075))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 1679437) (lf 66528306159701)) (node (node (lf 1204243) (lf 16241279043) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 14295916693) (lf 3375385)) (node (lf 50031738707979) (lf 136901614297257) (lf 120410617757850) (lf 3408215)) (node (lf 123708011454621) (lf 1581121) (lf 1908841) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 105564793733166) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 1062970472097464460) (lf 9298276040563618513108)) (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 118761685926086) (lf 3309861)) (node (lf 33537319477261) (lf 12550824107) (lf 139103322218715) (lf 3514795)) (node (lf 1417379) (lf 811075) (lf 15839543466) (lf 14362001432))) (node (node (node (lf 86321394720907) (lf 123157516910646) (lf 86321394720907) (lf 86321394720907)) (lf 97318524477583) (lf 50033618214931) (lf 136905573990584)) (node (node (lf 47830836371475) (lf 133057014022256) (lf 47830836371475) (lf 47830836371475)) (lf 31339772698647) (lf 53332287332377) (lf 3424567)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 9298167940976408625308) (lf 3285391)) (node (lf 12282355879) (lf 14430052551) (lf 132507057627309) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 133051511095326) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 1044953874296258696) (lf 1666395641519816786)) (node (node (lf 10671480967) (lf 119859653066816) (lf 10671480967) (lf 10671480967)) (lf 132503030849705) (lf 5973385299) (lf 3293443)) (node (lf 32437673631771) (lf 31339772715033) (lf 1558296054712647754) (lf 3293509)) (node (lf 35736342732817) (lf 9298023808193998979228) (lf 1908965) (lf 3416479))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 6241787981) (lf 112434676543674628493180980)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3244315)) (node (lf 120407060603027) (lf 1531963) (lf 68725987057755) (lf 3359067)) (node (lf 319523) (lf 1441187618913452064) (lf 16175145161) (lf 133050571571216))) (node (node (node (lf 5033517067) (lf 123156980039726) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 1622158) (lf 9298276040562678857908)) (node (node (lf 15944596496403) (lf 131956428636256) (lf 15944596496403) (lf 15944596496403)) (lf 7852204085) (lf 118211594469526) (lf 3408169)) (node (lf 103914386186389) (lf 846779546229620890) (lf 139103053766861) (lf 3228003)) (node (lf 1876137) (lf 1679561) (lf 15168258218) (lf 1875992))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745452175) (lf 102158438002440724053245970) (lf 1711436585663037532)) (node (node (lf 47832447049751) (lf 138554706460786) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501730326) (lf 66526426767385) (lf 3359035)) (node (lf 10671546511) (lf 139101174472891) (lf 1585320401323032608) (lf 3506547)) (node (lf 1384489) (lf 14430036103) (lf 1974385) (lf 133051376877596)))) (node (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (lf 10994466657705893576714) (lf 14698520779) (lf 134706483585203)) (node (node (lf 44533509398543) (lf 131954281152576) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607917) (lf 7852466261) (lf 3514795)) (node (lf 32437539397643) (lf 66524816023605) (lf 121510733439179) (lf 3293511)) (node (lf 53328528744465) (lf 1581215) (lf 15638225063) (lf 9663873040))) (node (node (node (lf 22541666230281) (lf 16241279011) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 7315496973) (lf 136905641320629)) (node (node (lf 5570256915) (lf 133055269191766) (lf 5570256915) (lf 5570256915)) (lf 133602810945683) (lf 48934106587159) (lf 3408159)) (node (lf 120407194820755) (lf 1414163272303001642) (lf 51133398229021) (lf 3539291)) (node (lf 1368227) (lf 12953559201) (lf 136905372803273) (lf 10603446296))) (node (node (node (lf 13624254603) (lf 133052584837166) (lf 13624254603) (lf 13624254603)) (lf 3154468903) (lf 62128917192777) (lf 1693419988130267192)) (node (node (lf 117108525670547) (lf 16107044965) (lf 117108525670547) (lf 117108525670547)) (lf 12685058227) (lf 48934106603545) (lf 3440943)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 123709890928797) (lf 3309929)) (node (lf 1026919682631073954) (lf 1876173) (lf 16980517101) (lf 16912449560))) (node (node (node (lf 17043571204103) (lf 12482797626) (lf 17043571204103) (lf 17043571204103)) (lf 35737416622125) (lf 118211795902611) (lf 139104664527069)) (node (lf 118208171532423) (lf 12416639143) (lf 136904298930391) (lf 3522875)) (node (lf 18144022470673) (lf 139100906021037) (lf 123709823844512) (lf 3342709)) (node (lf 3288670217) (lf 7047028807) (lf 7584161873) (lf 10940039198)))) (node (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 12550791339) (lf 1794251) (lf 134156727763122)) (node (node (lf 720655664502898824) (lf 14362001475) (lf 720655664502898824) (lf 720655664502898824)) (lf 132503030800529) (lf 7852433429) (lf 3178773)) (node (lf 32437673615371) (lf 66524279021593) (lf 990912328639266970) (lf 3342667)) (node (lf 123705863954577) (lf 1499311) (lf 15571108006) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 16912449571) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 13758980237) (lf 139104933028053)) (node (node (lf 14161191059) (lf 14630559834) (lf 14161191059) (lf 14161191059)) (lf 6863008549520194945170) (lf 1540278906820018198) (lf 3178789)) (node (lf 6862900449933387776138) (lf 12685107379) (lf 68725987057693) (lf 3375457)) (node (lf 368681) (lf 869298094524989600) (lf 15906660555) (lf 12214255640))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 50033618231379) (lf 136905641238713)) (node (node (lf 30238650343447) (lf 16643981413) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 66526426882121) (lf 3309875)) (node (lf 1302559) (lf 68723570860077) (lf 139103053717661) (lf 3309933)) (node (lf 10846892702916925472774) (lf 1468213065706651654) (lf 16980484269) (lf 102265050841116))) (node (node (node (lf 9961448974183116652550) (lf 12483076154) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 62125695688721) (lf 133605361377491) (lf 139104597278908)) (node (lf 963870385950048390) (lf 12282290327) (lf 9150593986187843240136) (lf 3440961)) (node (lf 35736342749209) (lf 106115557073053) (lf 1859683) (lf 3424633)) (node (lf 11879653543) (lf 5436416009) (lf 16175169768) (lf 105563719991326))))) (node (node (node (node (node (lf 1335431) (lf 10604027934) (lf 1335431) (lf 1335431)) (lf 11879653513) (lf 15638143177) (lf 132506990739632)) (node (node (lf 11745239183) (lf 138550948364346) (lf 11745239183) (lf 11745239183)) (lf 106114751783085) (lf 1089988771796639890) (lf 3195139)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 1117015867454554312) (lf 3195205)) (node (lf 18143888220177) (lf 7084401006900703232156) (lf 893029) (lf 3219847))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 5436448843) (lf 68727329415221)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 63225878470707) (lf 14832836821) (lf 3424537)) (node (lf 85232590957988797898440714) (lf 136902151184565) (lf 1810525) (lf 3424599)) (node (lf 123708011454609) (lf 35738222010417) (lf 66528037642313) (lf 119856431841296))) (node (node (node (lf 5033287691) (lf 11677491246) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 13624729743) (lf 9298276040563618513076)) (node (node (lf 14161240211) (lf 138553095848026) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 972895731106496662) (lf 3326245)) (node (lf 85837127663781805736280084) (lf 12550824091) (lf 123709890977949) (lf 3539297)) (node (lf 1482915) (lf 630857) (lf 129757540335786) (lf 14630469656))) (node (node (node (lf 112710479093899) (lf 12214640694) (lf 112710479093899) (lf 112710479093899)) (lf 11879702671) (lf 63227757748243) (lf 136904768684216)) (node (node (lf 47832446984211) (lf 136355548954736) (lf 47832446984211) (lf 47832446984211)) (lf 11437233557518980268054) (lf 66526963769417) (lf 3506487)) (node (lf 10805829787) (lf 68723570810909) (lf 1843297) (lf 3359091)) (node (lf 11745419399) (lf 1761479) (lf 9298240007367613317292) (lf 123155772080156)))) (node (node (node (node (lf 89070240874630) (lf 136350046027806) (lf 89070240874630) (lf 89070240874630)) (lf 1400875) (lf 1663051) (lf 1666395641519816754)) (node (node (lf 11745222791) (lf 123158187999296) (lf 11745222791) (lf 11745222791)) (lf 106114751783057) (lf 6241820755) (lf 3326211)) (node (lf 50029859676187) (lf 66524279136297) (lf 1558296054712647706) (lf 3342661)) (node (lf 53328528777233) (lf 1581243) (lf 1941733) (lf 3441021))) (node (node (node (lf 11208417415) (lf 1876131) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 7315529805) (lf 112434676557187076642734132)) (node (node (lf 3422740499) (lf 14362124374) (lf 3422740499) (lf 3422740499)) (lf 92487031319405306755432466) (lf 16443416725) (lf 3391773)) (node (lf 102814874558603) (lf 33539064487979) (lf 53332555816989) (lf 3391835)) (node (lf 352291) (lf 1441187618913386528) (lf 16175145129) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 11677769774) (lf 9597722763) (lf 9597722763)) (lf 3288719403) (lf 13557612686) (lf 2039929)) (node (node (lf 46731190542357) (lf 133055940280416) (lf 46731190542357) (lf 46731190542357)) (lf 4094074901) (lf 1777753) (lf 3244331)) (node (lf 121506572230797) (lf 1548349) (lf 121510733389981) (lf 3309923)) (node (lf 1482925) (lf 1745097) (lf 1941613) (lf 16107044888))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745419407) (lf 102158438020455122562727954) (lf 1711436585663037500)) (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 1396146124410372118) (lf 123709622509781) (lf 3391803)) (node (lf 720663361889681550) (lf 103916399665309) (lf 1585320401054597152) (lf 3539315)) (node (lf 3288670247) (lf 1646665) (lf 7584194665) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 11745468587) (lf 1679563) (lf 133605898215603)) (node (node (lf 97316511015053) (lf 133053792796736) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833297) (lf 5973385237) (lf 3547567)) (node (lf 50031738724379) (lf 35737953443865) (lf 121510733439131) (lf 3342663)) (node (lf 53330676293657) (lf 1532087) (lf 15637995687) (lf 85771570872336))) (node (node (node (lf 40134926082057) (lf 16241680498) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 100344827939109294114947084) (lf 139104664576213)) (node (node (lf 5570453523) (lf 136353804124246) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 1540279456911474758) (lf 3440927)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 68725718605853) (lf 3244381)) (node (lf 1400995) (lf 12953526449) (lf 136905372803241) (lf 286744))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 3154468879) (lf 53331750363153) (lf 1693419988130136120)) (node (node (lf 117110136348821) (lf 16108003440) (lf 117110136348821) (lf 117110136348821)) (lf 16443154611) (lf 53332287348809) (lf 3522863)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 139103322218701) (lf 3342697)) (node (lf 1368103) (lf 1876181) (lf 16175177933) (lf 86871887822876))) (node (node (node (lf 25840603766799) (lf 117660227125306) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622121) (lf 133605361361107) (lf 139104664527037)) (node (lf 118209782145159) (lf 12282388647) (lf 136903762043081) (lf 3350935)) (node (lf 35736342749213) (lf 139100906021021) (lf 123709823844512) (lf 3252619)) (node (lf 7046832169) (lf 4899528713) (lf 7584161841) (lf 95668115193886)))) (node (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 11745452171) (lf 14698504331) (lf 133605831098546)) (node (node (lf 792721505079378060) (lf 14630469699) (lf 792721505079378060) (lf 792721505079378060)) (lf 132504104607889) (lf 14564368595) (lf 3227925)) (node (lf 50029859659787) (lf 94298575369917379513745432) (lf 120960977617050) (lf 3375437)) (node (lf 123708011454623) (lf 1499295) (lf 127558517047462) (lf 102264245534736))) (node (node (node (lf 1006739467) (lf 16912769148) (lf 1006739467) (lf 1006739467)) (lf 12685025453) (lf 15906611405) (lf 139104933028021)) (node (node (lf 10403111059) (lf 15369715802) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 119311441748167) (lf 3195173)) (node (lf 8043618172539877081226) (lf 12685107371) (lf 105181121531399715324264476) (lf 3408225)) (node (lf 434217) (lf 581699) (lf 15906660523) (lf 12482723864))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 11879702699) (lf 63227757764691) (lf 136904835801273)) (node (node (lf 47830836387863) (lf 16644874360) (lf 47830836387863) (lf 47830836387863)) (lf 16443154581) (lf 48934106505241) (lf 3326259)) (node (lf 1288047087694594070) (lf 68723570860061) (lf 139103053652125) (lf 3162479)) (node (lf 11745435815) (lf 14430052551) (lf 15906480301) (lf 105563585773596))) (node (node (node (lf 9731956875) (lf 15369453626) (lf 9731956875) (lf 9731956875)) (lf 62126769446957) (lf 120410953375891) (lf 139104060407996)) (node (lf 31338296188951) (lf 828762948696850582) (lf 1008925627905638600) (lf 3506497)) (node (lf 53328528793625) (lf 139101174472877) (lf 1594329250314862626) (lf 3449251)) (node (lf 12416524455) (lf 7047028745) (lf 132506990739632) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f613e82851089 0x9f43cd827b0f41 0x23c618d87ce84fb 0x1be4479c7930d65) (w 0x1b5247bc15f11eb 0x1e4c37c46d58efe 0x233427587ce91f3 0x4840af48fb91ce)) (q (w 0x23fe043844a91fb 0xec4380c6970e01 0xec434a86fe9203 0x1dfc3be49038d72) (w 0x1954483c6fd120b 0x48443d49098762 0x24362c0859a9217 0x1df4487c77f0e81))) (q (q (w 0x244e479873c9223 0x195a48ac7930ef1 0x1bb23bec6930efa 0x11643cc49178f26) (w 0xae400749199016 0x245648a86e09237 0x146a48ec4eb0f89 0x80c2dd491f883a)) (q (w 0x248e014844c9243 0x1f2235dc6970d75 0x14bc3f5492589c2 0xf6c22749279182) (w 0x24ae07688fc9253 0x1132496c3550fd5 0xf6c25b492f87b6 0x11640ca856e9263)))) (q (q (q (w 0x24d609081609267 0x6043d44937830a 0xaec0074939830a 0x1e1436c493b8372) (w 0x70415686bd0db3 0x24fe18582e8927b 0x19324a0c3570755 0x3740b1494385b6)) (q (w 0xb4c15e494582fe 0x252648b86f8928f 0x151444d494b866a 0x17f24a6c88d111e) (w 0x1ddc34f494f8baa 0x1cdc3bb87088d3f 0x7942ce47098796 0x2546318861c8e6f))) (q (q (w 0x254e1d788f502c5 0x25563c5878d0e7d 0xe544abc3930fed 0x256e413800e92b3) (w 0x1e224aec0911081 0x1d143a1495f8d32 0x15b44b0c6ff0e87 0x1a4e34986e492c7)) (q (w 0x257c359496585da 0x259e489856c8d67 0x25a63c5878d0df5 0x1cf44b5c7930e59) (w 0x25be34a86f292db 0x1ad4377c78d0ddd 0x25be4b7873292e3 0x1e22415c82b001d))))) (q (q (q (q (w 0x20fc007497392d6 0x2086410800e92eb 0x3a416c82d001d 0x1a44387481d903a) (w 0x11224bbc6c70796 0x154c1ec497987ce 0x1054290497b8aae 0x25841d7497d8a9a)) (q (w 0xf64417800e92ff 0x1b863c986e0905f 0x1be24c0c9070cad 0x261617689838dc2) (w 0xbb44c3c6950dcd 0x164433c49898d72 0x1dfc393498b8b1e 0x12ec4c7c6b7131b))) (q (q (w 0x264e3c987229323 0x1a4c35b49958ef2 0x1ae44c382ee932f 0x206640c800e9333) (w 0x22da36bc6970dad 0x266e44588610616 0x21ba4cec54d07b1 0x267e432886109b2)) (q (w 0x1e2a4d0c9930e79 0x1a5435c49a38f1a 0x1ae647c87228d2b 0x2194447830b11a1) (w 0x22c441381d48e47 0x23e638283ca904f 0x26962c785910cf5 0x20fe471883f03a9)))) (q (q (q (w 0x1b1a4d3c5e90b51 0x1c3c348c1c10d22 0x147a165c3cb0596 0x18c433246c78186) (w 0x162c2c8861a9353 0x26b610e85c89357 0x1b8a4d7c0c5001d 0xbbc19b89b18dde)) (q (w 0x26d6318861a9367 0x17124dbc05d001d 0x4d400749b98b02 0x26f63c6872e9377) (w 0x270628789bf8e4a 0x11324e1c5ab11d1 0x16ac45949c587ce 0x27262f08602938f))) (q (q (w 0x24a36ac6d50dc9 0x1b96226844900b6 0x15e4224843907b1 0x27364c881629397) (w 0x1fc24e7c7f71092 0x220a4e8c35706aa 0x21624e9c7ed06aa 0x58a4eac7d906ca)) (q (w 0x205400749d79206 0x162c2c8861893b3 0x85c2ef85c693b7 0x80c30245c7882e) (w 0x164433149dd83fa 0x101c30249df8b1a 0x212426c885693c3 0x234c29b88ba93c7)))))) (q (q (q (q (q (w 0x9142e449e58fce 0xfac22649e78472 0x27ae13c83b093d3 0x1bc43b5c77f0ed5) (w 0x27be3c9876693db 0x81415049f18df2 0x27d64b483ac93e7 0x1e3437149f78ce2)) (q (w 0x1d9a4fdc76913f3 0x245c3bc476792be 0x19b44d1877a92bf 0x65c3e249fd8caa) (w 0x1b5636a82e893ff 0x1af4500c7850d05 0x1952501c1c10002 0x189432b4a058b4a))) (q (q (w 0x28262758656940f 0x1da2505c623101d 0x27bc3bc47698f1a 0x283e1398602941b) (w 0x1f12505ca0b1021 0x1a0c0004a118612 0x1df43c746838d0a 0x1df6018844c8d0b)) (q (w 0x1962509c6230c21 0x1f1250ac2ed122a 0x12842b24a178636 0xc2418587d29433) (w 0x28764a483389437 0x287e420830b1089 0x282234bc6970de9 0x245c3c446f58622)))) (q (q (q (w 0x17402f85cc9413 0x288e20e844e9443 0x289602c805b0b99 0x1712513c30b0761) (w 0x18843074a298baa 0x28b631086789457 0x28be310834f0cf9 0x1f12518c5d50cf1)) (q (w 0xc2c3fe4a338622 0x28de1538612946b 0x146c2a4c5491339 0x28e64c182ea933b) (w 0x19e24d8c9b10669 0xcda51dc67f05ba 0x1a5c19a4a3d854e 0x29062d685fc947f))) (q (q (w 0x19fa521c5cf0bf9 0x1e143904a45895a 0x1c62523c7050e43 0x26ec46247198f0a) (w 0x292620e85249377 0x1eaa525c5a50b3d 0x293613e885304f2 0x1132527c3111131)) (q (w 0x13bc1ec4a5187c2 0x294e26684c907be 0x13cc52ac3df0995 0x296623e852494af) (w 0x148252dc3e7089d 0x15c2254a5d8a86 0x29862a183d894bf 0x1f7a531c5430a35))))) (q (q (q (q (w 0x129c1ec4a6586be 0x29a6048844a94cf 0xf62535c3df0891 0x13cc1ec4a6d882a) (w 0xfa42664a6f89de 0x29ce0cd857894e3 0xf6253ac4fb07b1 0x27e43974a778802)) (q (w 0x29e625083d893f3 0x198433382db0c95 0x29f62a08a6094f7 0x3a53fc4e10cad) (w 0x1e2433947b98f72 0x280438246998d32 0x3a500c3cb0002 0x164453d41c38386))) (q (q (w 0x25dc0e04a818cc2 0x2a0e1a7867e92ef 0x1f8a542c4a90cf1 0x1eea543c8ab022e) (w 0x3f2544c8410612 0x25fc2b54a8b8186 0x2a3622c856e92ff 0x147c547c4ad0c31)) (q (w 0x10742244a9188ee 0x198410586649527 0x2a5e4c784b8952b 0x57c54cc9130ad5) (w 0x2a7606f815e9537 0x15e254fc78d0d69 0x27e41754aa1834e 0x2a8e23182a70a1e)))) (q (q (q (w 0x58a552c5810c31 0x752553c2eb132e 0x2a5433c82d9048a 0xd941d64aa98cca) (w 0x26064c083ac9557 0x1a6628686990e59 0xea556c29b0bfd 0x1812013c027080a)) (q (w 0x26842b744058b56 0x2a7c3974aaf8976 0x48428888fd153f 0x2ace2d286049563) (w 0xec432c8ab584e6 0x13e453a4ab78636 0x2ae6489856e94eb 0x264255dc10d02bd))) (q (q (w 0x2af654e80df09b6 0x2afe3ca81750f65 0x28c04f80230075 0x2b0e1f384cc9583) (w 0x1b92562c52d0a21 0x297a563c44d0056 0x25b42b54a5f80be 0x1d143b64ac98a1e)) (q (w 0x1c72565c7330c1a 0x4209868f0dee 0x2b3e2ed85c2959b 0x2142264ad1882e) (w 0x7542ec85ba95a7 0x1ca256ac63b0c66 0x2b5e1758987930e 0x57c4cbc99705d5))))))) (q (q (q (q (q (q (w 0x2b6e2ea885895b3 0x1c9e393890f0ad5 0x243e25c898f02c5 0x57a55ccab902bd) (w 0x2b7607689919322 0x78456fc5af0b39 0x2b8e0ca87ba95c3 0x5e43ec4ae58f36)) (q (w 0xd3c0ac87d895cf 0x2ba6336866f0a6e 0x2164575c3770fb1 0x1eea576c52d0a5e) (w 0x13ac3dd4aef81be 0x1c3e38783ca95e3 0x15ac25d80ff0f75 0x1dec39f87250cae))) (q (q (w 0x14b4336878b0f1a 0x3fe310863710b2 0x7542f381e315bd 0x2bce019859c95bf) (w 0x2b7c0e48ad50b36 0x160430c863b0c6e 0x25a43394adf87a6 0x2bd64ac884492d3)) (q (w 0x211457bc3571085 0x2bee26d87ba95f3 0x24ea394c7450e51 0x241114afd8442) (w 0xe6c3fb4aff857a 0x1d1c3808aaa9603 0x1ba638186e89607 0x2c1626280310991)))) (q (q (q (w 0x2c1e225802d0891 0x113a584cafb1091 0x2c2e53883e90052 0x1fdc4ac839b15f1) (w 0xe5c1c88af8961b 0x2c3e1af833695f3 0x15e21a5c34b0445 0x2b8415e4b1182e2)) (q (w 0x8f457e85e703aa 0xbec0f54b138b02 0xbee2c08ad50b3a 0xbe40eb82ef1081) (w 0x7242f385af0b3a 0x1e2c3c686e305f6 0x173402a805f15d2 0x364060800f1626))) (q (q (w 0x2b7c1e985cf0992 0x18ec310881510a2 0xa8c25684af0952 0x186431b88590c3e) (w 0x108448d40558b02 0x2b542e6859d03d6 0xbe62c081c9047a 0x15cc42689e301fd)) (q (w 0x7542d7859b07b6 0x15442482f90bce 0x2b7c1e985cf1096 0x12a431d881510a2) (w 0x18cc42b861f095a 0x1562c086190c6e 0x2a4428d805f135d 0x186430f84ad00aa))))) (q (q (q (q (w 0x214440a858115be 0x3fe04287f680ab 0x244c0b042f98f36 0x246e1c8884485f7) (w 0x88a4d7c3250ccd 0x15ca56ac05915fa 0x1741a54adf899e 0x78457e8afe8697)) (q (w 0x16cc2cd859d0066 0x173416b81d50c9a 0x177c2c086190c3e 0x1541ec843b0bb6) (w 0x57a02ac851102a 0x10fc2b94aff81da 0x13d458ac3d91627 0x1e143824b1788e6))) (q (q (w 0x1a62382c3cb0e92 0x27542e68537081e 0x12842b94b198fb2 0x2c761ec8b1b893e) (w 0x5c40bc81530fb1 0x2c8639d8772963f 0x2c8e1e5862d0e1a 0x1d04592c98d0971)) (q (w 0x16740ff8666964f 0x10ec4bc4b298b66 0xf642ef81d49657 0x1994596c4a30c6a) (w 0x1732597c5811652 0x10ec2ef80090446 0x1672598c3d9090a 0x186a599c5b303c2)))) (q (q (q (w 0x19f259ac6350562 0xf6424f84a11552 0x1e6a554c5db0c62 0x15ac22c81710146) (w 0x1e2c3c6873f0ad2 0x148259bc52d0cda 0x2cdc4258483136e 0x17340f1820103fa)) (q (w 0x10ec21f84430b3a 0x2cb41ec88590b66 0x205431084a30c62 0x160402a85cf10a2) (w 0xf645958484936f 0x186c06488511657 0x2cde02a8581136e 0xf743158b210e29))) (q (q (w 0x12e422a82d1003e 0x1c942b4866d096e 0x1e4c3c6873d0f12 0x143434c872d0e5e) (w 0x212411e85cd081e 0xf4c24584730bce 0x211c284852d166e 0x173c3048851109e)) (q (w 0x214c2c0805508b6 0x148238ac6690c9e 0x10fc2ef85cd0696 0x160423b83d90876) (w 0x1c5430d884b0697 0x21644298581136e 0x205442880551552 0x3b403889ce8e2b)))))) (q (q (q (q (q (w 0x1fdc1ed81710896 0xe6c2cd88410af2 0x16cc599843b087e 0x128c59683d91662) (w 0x21242848581102a 0x1cbe4288055162e 0x73c1dc82f10655 0x179c2bb8b29165e)) (q (w 0x12141e9849f0942 0x1424397861b0192 0x2c5c40a8aa90b02 0x214402a8715109a) (w 0x1741a482228773 0x10fc2ef85cd0a42 0x212c23b83d90876 0x15442888150772))) (q (q (w 0x2ca459643498b02 0x214402a84cf0b02 0x142459543b9902a 0x1c5602a80c910a2) (w 0x5140b8815b0fb1 0xf2c22884370ada 0x18ac3b887650e16 0x1cf43c4866d05a2)) (q (w 0x1a6439687930e3e 0x135c2e6840f0a1a 0x212411e8245048e 0x11cc25284a10bce) (w 0x186c38a83d30916 0x213c423852d0772 0x160422d85cf0c12 0x21641a4864f10a6)))) (q (q (q (w 0x205442880551552 0x21140ac8b18828b 0xd1c1a2833d048e 0x75425284a1071e) (w 0xbc41698485057a 0x2cbc596861b0192 0x5144268b171652 0x160422d85cf0a12)) (q (w 0x214402a8aa910b2 0x5161a484cf102a 0x1742ce81e3001d 0x2cb42e685210b66) (w 0xf6430d843b087e 0x212c23b84830696 0x1544288815028a 0x3fc22541458b02))) (q (q (w 0x1164085879b163e 0x1cb42b4856b0a1e 0x1e243c687930e7e 0x193416f866d0f16) (w 0x216429688510c42 0x3244bc848485e3 0x142422d82f10c36 0x2bf415e42f18b02)) (q (w 0x2bc4178434783c2 0x10ec2ed843f0886 0x1542e7885107b2 0xbc60a2885710a6) (w 0x16740198421001d 0x8f42dd85cd0b36 0xfac0f543498392 0x7542cd859d0562))))) (q (q (q (q (w 0xfac1a343b98b76 0x72c2c0859b0b3a 0x10de1f585a2868f 0x1c56210800f03c6) (w 0xfac38fcad50895 0x17341a382030b46 0x16041dc87150b02 0x11ec251861b0692)) (q (w 0x154428881505e2 0x168a178c1450b02 0x2ba21a3c59b1242 0x2f442c861b0c42) (w 0x10fc22180c70192 0x21441ec84850bb6 0x14242c080550b9e 0x174583800e8693))) (q (q (w 0x173421f84830a42 0x160423b83d90876 0x15440a82f11096 0x12fc58a42f190a2) (w 0xee602a885108e6 0x1e343928adf096d 0xf641a4843f0f16 0x21241ed805508b6)) (q (w 0xd1c178884d0772 0x2c6c0a288510b02 0xbc6178884d00aa 0x72c00785bb15e5) (w 0x1734290864d00ba 0x10ec2ed843f0c36 0x11dc24183d90696 0x5141a382f11096)))) (q (q (q (w 0x160402a8851102a 0xbc62d58660828b 0x3c210871f0b99 0xac22643498b02) (w 0xd241a5c3eb0b46 0x186c2ec88150b02 0x175c1ec847b0946 0x160402a8851028a)) (q (w 0x5160908b0c80ab 0x19e21a4c3350676 0x103c2e443b98c62 0x10645314715841e) (w 0x1cb609085108e3f 0x1932386c70d0795 0x1cbe30c861f05ae 0xeb23c5c9110ca5))) (q (q (w 0x65c57a4921943e 0x66417c49b782fe 0x2bac42142f9830a 0xf2a531c121021e) (w 0xe5c4204a47948e 0xebc4224aa99086 0x211414f879a95ab 0x210a574c1850306)) (q (w 0xa8c10783450692 0x2bae3a287328693 0x210a579c13b0a49 0x3b41754b019602) (w 0x43c08b8b00962b 0x2c5e02c844a9603 0x26dc3dd4b198b92 0x2c0e581856a9637)))))))) (q (q (q (q (q (q (q (w 0x2c7e31b85530cf1 0x14b4590c67910b1 0x3b44204b2b8a4e 0x15e4253857a965b) (w 0x2cc64bd8678965f 0x2cde1a182390445 0x186425484ad0ae5 0x2cee20b83d89673)) (q (w 0x16042e188511672 0x16943294b3980aa 0x19c40a28ac4967b 0x1e4c3a287890e66) (w 0xd2442186ed0de6 0x13120a2c52d068a 0x514425434987ce 0x26e431b8859083a))) (q (q (w 0x103c30c861f0c42 0x213402a85810b86 0x51442c46ed9672 0x1cce5048670828b) (w 0x10e4425867f0289 0x213437683d90832 0x186431088511672 0x170c0308b37081e)) (q (w 0x1544dc85810c3e 0x16ac2fe4145902a 0x1e4e0b98a9c8ddb 0x7aa15fc1b9057d) (w 0x164432241eb836a 0x19262c886488c8b 0x88a325c5910c95 0x16443234223836e)))) (q (q (q (w 0xaf60dc82bc8c8f 0x193240ac5911285 0x16342dd464d8b22 0x179e2c785e68b77) (w 0x29324a1c1b9128d 0x6e459b4947874a 0x8560d78214949b 0x18b22d4c5850b51)) (q (w 0xf04208462d8b12 0x104e1e084128823 0x18aa317c5890c5d 0x6c4157462b8b12) (w 0xab60d882ac855f 0x174a155c1b10555 0xf0c23745d38b0e 0x11ae1e1846a88df))) (q (q (w 0x772236c3c308d9 0xefc1ee41dd835a 0x15fe0d9857e87bb 0x26ea4d3c585134d) (w 0x6c449e49bb9076 0x2b361e08acc927b 0x24e5c3cd1395 0x1a3c000468d8d1a)) (q (w 0x1a1e34380008d1f 0x2344c6890001 0x1af40e040018d16 0x1af635f81c08d17) (w 0x70235fc6c10381 0x1b140e046c18d86 0x7ee36681fa8383 0xf2a361c7070795))))) (q (q (q (q (w 0x1d8c2f543cb8e16 0x1b363b085ea8d8b 0x1aba2f5c75f0bd5 0x1dfc35346af8f1a) (w 0x1aa63a286a88d4f 0x1aaa358c7450d61 0x1e143a446ab8e06 0x1c1e3c287108e07)) (q (w 0x1d2a2f5c7850bd5 0x1e1c343470b8f0e 0x1af63c386bc8d0f 0x1d32361c7870d85) (w 0x1ddc34447118eee 0x1afe3bb86be8d13 0x238dc7650e35 0x1d9436040018eca))) (q (q (w 0xf2e3b283ca8d83 0x1c32346c73b0d19 0x1bdc351470d8e76 0x1b4e37b86d28d47) (w 0x1a3a36fc6f70dbd 0x6d4007468f8dee 0x71e0e3800e836b 0x3a0ddc1bb001d)) (q (w 0x6e400741b7836e 0x7160e2800e8373 0x3a37bc823001d 0x20dc007473b8fea) (w 0x1d26419800e8e8b 0x752007c83b001d 0x2c0ea4007800e 0x3600681d48017)))) (q (q (q (w 0x7562c183c50afd 0x272a2bfc17f1579 0x1644ec474b87aa 0xf6c22440598896) (w 0x1d7e0f482bc8e9b 0x21440a284171639 0x1d8602a85810b86 0x2c3a3b1c6ef066d)) (q (w 0xbcc4a14765822e 0x2c00381b885e7 0x1dfe1aa83ac8eef 0x186a3c2c31b1555) (w 0x180a3c3c4850192 0x1784598478d887e 0x208e18d83b08feb 0x1fda419c701075d))) (q (q (w 0xe7c4204837873e 0x37c41dc0e10fee 0x2a7c0b049cb8972 0x2c3e34686dc957b) (w 0x12e258ec357066d 0x1ad2598c657132a 0x1ba417547638ec6 0x2ce60878afe966f)) (q (w 0x187a547c4a1151d 0x210259fc61b0946 0x5843fb4b418722 0x2d161b186909687) (w 0x45c33989730a21 0xd1a5a3c35f0a6e 0x1acc3394b4987b6 0xd5c18d83ac8d67)))))) (q (q (q (q (q (w 0x2d3622d8ac29697 0x12125a7c969075d 0x1a3c3a84b518186 0x2d560d1857896a7) (w 0xe5c57b4b578ab2 0x24c622d893095ef 0x2d661d889070cb1 0x180c2fe82730b4a)) (q (w 0x3400389d896b7 0x43c54e4b5d8016 0x5c40d287bb0fb2 0x173c1398b4e96bf) (w 0x2d862d585fd0c0a 0x2c9635b84e11649 0x2cb21b6c36d0cfd 0x2762596c9590722))) (q (q (w 0xeb25b1c0f301ee 0x25cc2874b658e02 0x143c4df84b892e7 0x2d9e23184e101be) (w 0x19c25b4cb010a1d 0x210c4b5835f0f12 0x2dae580838f0a1e 0x118c5b6c3491091)) (q (w 0x2da25b5cb6b16df 0x19c43c4896b16de 0x149c5b5884513aa 0x155425387d910b2) (w 0x188c2a0884b0942 0x21643b0885510ae 0x2dae42883d90aa6 0x210a598c0e11661)))) (q (q (q (w 0x384580838f1546 0x149c19187bb1082 0x17cc3394b6f8602 0x25ac38087890756) (w 0x2754580850f0e6a 0x149c2318b6f108a 0x2db418087d910b2 0x12842a984a70cca)) (q (w 0x15044258555095a 0x1d8442a885107b2 0x129c178885316d6 0x2dac42883d9095a) (w 0x2dae54f850e8aa7 0x1fdc3dd810f153a 0x19c25b6c171033e 0x25ce1af811712e6))) (q (q (w 0x19c43b2860b0a1d 0x2dc647a83ac96df 0xec25b9c5d90c05 0xc6c06f84b90d72) (w 0x21143dd87f709c2 0x68c0d2819b04fa 0x154c2b9427d82e2 0x1f64257815496eb)) (q (w 0x42c531810f0cfa 0x2dde1538ad894c7 0x179a5bcc3770cf9 0x2df62e68b7b847a) (w 0x1e143dd4b7f8b86 0xd9433887910e02 0x5c431188450a6e 0x2c9606f8b248f0b))))) (q (q (q (q (w 0x67c3fb846316be 0x38425c4b5f8f76 0x2e0e1538ad69703 0x272e37c89931395) (w 0x2cc25c2c5530af1 0x272c1d64b318622 0x216418d867d069e 0x5c45af8785108a)) (q (w 0x214c231827d0fb2 0x12a442487bb170a 0xf645ba84cf09de 0x215442b855310a2) (w 0x1884306427d8ec2 0x1c343aa49cb8afa 0x260457b8840970f 0x2bde18d86231662))) (q (q (w 0x1de41d68a2f0cad 0x2e2639589930e02 0x2e2e2e9870d0eb9 0x1d4e35e87530b51) (w 0x2b6a5a9cb5303a9 0x211418d8b5b15ee 0x21243dd846316be 0x5c45ba84cf09de)) (q (w 0x21441ec827d170a 0x9f63b0885510ae 0x24ba277c05b13b1 0x276256dc4bb00e2) (w 0x146628c8a5f160e 0x2bde175860b0cad 0x23cc48286f9156d 0x127c48f4ab78d6e)))) (q (q (q (w 0x9f44258b7516bf 0x9f62a9885107b2 0x2dd22a9c53712e5 0x9f442883d909f2) (w 0x177416c8b5c84fb 0x2a5433286790cfa 0x147a4b9c8510c7a 0x18f433c4b758216)) (q (w 0x2dfe20e8b7e970b 0x19925c6c10b15fd 0x2dba5c7c3010c42 0x143a5b7c537022e) (w 0x2c825c8c10f0a6e 0x19fa590c6210c46 0xb743244b9385ba 0x2e5e3b58730972b))) (q (q (w 0x19fa565cacb0a19 0x2d725cac679172a 0x6444bf4b5d90a2 0x11b6523846c9733) (w 0x2bb62938aed0cfd 0xf625cdc1f90b51 0x19fc5cec55d0abe 0x2e862be8612973f)) (q (w 0x14325d1c45b0a19 0x160422d85c3081e 0xf4c2834ba5828a 0x2a162538a84974f) (w 0x2e525d4c9b70ad5 0x65c1d64bab950a 0x13140618488975b 0x8d42e94baf8996))))))) (q (q (q (q (q (q (w 0x174a5d8c66d0ce2 0x16b42cd45d38eb6 0x2ed657888569767 0x194c33685a51485) (w 0xf3c1f28bae976f 0x2eee0ea860e9773 0x17f25dec3e50b35 0xa7c3024bbf8806)) (q (w 0x2f0e2c0872e9783 0x18b25e2c5810b85 0x18625e3c659059a 0x194a5e4c63708e6) (w 0xf942d04bc7978e 0x2f3631c861a9797 0x24c44864bcf8562 0x24c61e785ad1786))) (q (q (w 0x12dc25d80b108dd 0x11be21185208163 0x21441ec84770289 0x194c5cd865697a3) (w 0x2d065a088449737 0x2d725e9c39b0445 0x4b44ec4bd58706 0x183405b846a97af)) (q (w 0x10642e140b78c1e 0x1004283446b8bae 0x2e6e1e38b9a8a0f 0x2efa5ecc29f0779) (w 0x20dc50f4bdb8baa 0x2ba65748602906f 0x4c652c81310ac9 0x19c452cc9550ad5)))) (q (q (q (w 0xeb44b0856a97bb 0x2f0c1e7814497bf 0x101c2624be190a2 0x2f8e0a283e5121a) (w 0x1d76386875d1761 0x4c205bca47016d 0x51421183cd079e 0x8e4111413188fa)) (q (w 0x2f9636581dc948f 0x15411e83cd0bcd 0x2f9e2c08bc50b9a 0x2fa62d184030b39) (w 0x15aa1a0c3410cfd 0xd545cc4b27964e 0x2fae58d856a9733 0x2e9a5f6c3ed0995))) (q (q (w 0x259c0af4ba7879a 0x2fbe203894e92cf 0x2fc631c82b30c35 0x2fce29080c7090d) (w 0xf4c2a184190e3e 0x2f842078ba28e3f 0xc6c5a04ba397ce 0x24145db4b418622)) (q (w 0x7543064bb79346 0x2da64de8b6897eb 0x2e525fbc5db1729 0x2bbc25c4bf98bc2) (w 0x17545ad4aef899e 0x2ff6107833497f7 0x152e2a7854b07b1 0x170c2e6843f16f5))))) (q (q (q (q (w 0x1afc36782148a9f 0x2dee07a8bec8d9f 0xcda5ffc5d50dd9 0x210c42082a706aa) (w 0xe541cd839f108a 0x15b44aa86729803 0x166c01981ea92ab 0x13dc26540338b3a)) (q (w 0x3c44ec4c0387ca 0x301e2de85fc980b 0x2ca433382f50065 0x175c2fe42f58b3a) (w 0x302e2eb85c29813 0xf62606c5b507b1 0x166a607c4f709e2 0x16c45de4c118b62))) (q (q (w 0x304e07b8bec977b 0xbc460ac4ad14f5 0x16d453d4c178b56 0x2e3c1d64c19879e) (w 0x146a5c7c3570ce2 0x279c33f4bf397e6 0xd5c1d649e78bba 0x3076096851e9837)) (q (w 0xbd260fc357075d 0xe0433f4c218b56 0x2b3e20c8ace9847 0x309631f83710cf9) (w 0x2abe0bf80df155d 0xd064be85db0681 0x2d74613c2050c09 0x19fa614c5fd0bb2)))) (q (q (q (w 0x30b62ee8c2b870a 0x2f5633e8a9517a9 0x199a617c5b3135d 0x17542db85ff040a) (w 0x30ce2d2894e9863 0x30d61e783d304f9 0x2d7261bc5930b85 0x302261cc383070a)) (q (w 0xd5c4bf4c3b8b56 0x1f6461c867c987b 0x1f6261fc5270a5e 0x3106293852f185a) (w 0x15aa621c3530d15 0x2ca40194ae995d2 0xbd62c082f4988b 0x214402a85490771))) (q (q (w 0x31261ab8b60988f 0x57a625c2450cf9 0x290c3364c4d81ba 0x19ea521c52d0f12) (w 0x1e1c30c4c4f8bc6 0x31462c08bbc8f0f 0x25e2629c40f0e99 0xd7c5b74c55882e)) (q (w 0x214462a8c0e96df 0x12dc629850c98af 0x2faa62cc99312d6 0x118c2678c590e7a) (w 0x316e42a8c571092 0x2dfc2a783d317e5 0x107422485ab0b26 0x247c24f8bf298bb)))))) (q (q (q (q (q (w 0x31862eb83d898bf 0x1494085816b1685 0x1aec4c984b708b6 0x1c42b587470e7a) (w 0x112c1ed8b1b02d7 0x315c42484cf0892 0x2d0e62d884b083a 0x213262bc3e70b35)) (q (w 0xf1c1ee4b439686 0x2b43478acd0e2e 0x1434287801f0096 0x88a056c4b9096e) (w 0x30143fb43c7847a 0x7be0f78976980b 0xa40b68b6301f1 0xf64265844d08ea))) (q (q (w 0x21441a48bb907ce 0xfa449184ca92ef 0x25e421089769247 0x25ca4bbc50918aa) (w 0x1fc4ec4b638aba 0x2d0c4bb4c5b8106 0x23e438c841292ef 0x184c163862e8e33)) (q (w 0x2bec62c4c638c1a 0x2ea2632c4630e7a 0x2ea663287bb09b6 0x1dc43a781d518c5) (w 0x2152632c3cb0e1a 0x21344bb88491752 0x2ea61f38a9292ef 0x25cc5f94c679092)))) (q (q (q (w 0x247a4b9c8510a92 0x198453d84ad0946 0x11241f0897318ba 0x2e024b9c41d10a2) (w 0x1c44944b8189b6 0x12cc4b94929897a 0x2d0c4bb884b18ce 0x146c23c8c5a92e7)) (q (w 0xf624bbc44b17e6 0x11325a1c549170a 0x13be4bc892309de 0x12c38c4b8587ce) (w 0x31760b187f68097 0x14825a7c9d5169d 0x1dc46314c678a96 0xa40b18c0498d3))) (q (q (w 0x143422d84cd01b2 0x1cf435d896b180b 0x1eec4db856b0e8e 0x1134207842100e2) (w 0x31ae26783e712f2 0x2cb435d8a6302c9 0x21143fb872b094e 0xbe404284b709fa)) (q (w 0x112c1ed840100e2 0x2124267884d0892 0x7c1ee4a6382e2 0x2634636c4b9096e) (w 0x31be207850d0e62 0x2164361871314c6 0x1e6c32986230c4a 0x116422a84510bea))))) (q (q (q (q (w 0x1cf43bc856b0ad2 0x31ac424846318b2 0x2134423884f099e 0x298e42a897310ae) (w 0xf9c5c280c30995 0x4840b24b858692 0x2cb41c786bb1086 0x12dc42287f70e56)) (q (w 0xf6c03882f9010a 0x1c4c63784490896 0x1e6c32986250d86 0x116422a84510bea) (w 0x1cf43bc856b0ad2 0x21244f1846318b2 0x211c4278a63170a 0x21544b98857109a))) (q (q (w 0x194c2f7866c8c4b 0x5b462e45ef8c46 0xf62361c07101b2 0x118c0564a6397ee) (w 0x214c312884a815b 0x19b42158bb08c4b 0x1834565876b0f1e 0x1b343ac870b03aa)) (q (w 0x28c442c86230bd6 0x2ebc22d84a10946 0x212c1f38c6b0692 0x290a215c5ed10aa) (w 0x2edc3a045eb967a 0x1732521c56b0e7e 0x2ede2108acb962e 0x17aa215c42b10ad)))) (q (q (q (w 0x1c2c5fa45eb8ef2 0x188c2f586cd13de 0x287a2f5c4630bda 0x19643fb8959073e) (w 0x1cf43bc85a515d2 0x21642ea8c59129e 0x21244f184630bd6 0x213442586250856)) (q (w 0x10ae42a897310ae 0x11222f5c4a716bd 0x152c573462587c2 0x1e6c422897712b2) (w 0xf840b58ae305f2 0x2144224844b07b6 0x25cc20e89e31092 0x5ae2158ba9109a))) (q (q (w 0xec2215cc6b1709 0x302a4b9c6590bee 0x248c4ec4977882e 0x31c28c4a1f976e) (w 0x146620e891f0a42 0xac17c891b03d5 0x168c2cd844d0406 0x2b8e31186709237)) (q (w 0x1a42488c9110ad5 0x58a573c27f0506 0x118c62c4ae981da 0x2e9602a8ba496bf) (w 0x243249ec2c31279 0x116c0a285b107c2 0x103c20e884b0a1a 0x1cf44b5816b17ce))))))))) (q (q (q (q (q (q (q (q (w 0x2fde1ef814497eb 0x2fd64268bf517d5 0x514605c47b07b1 0x21441f583e113b2) (w 0x2fd65fa885698bb 0x1541ec84171789 0x16044288c511792 0x1e1c54783b898a3)) (q (w 0x16c4623cc4700aa 0x212425b83db121a 0x1604552845b18a2 0x2fac39e89930c62) (w 0x21340b5885717ea 0x2fd621c8a6697d7 0x2f82215c42b1099 0x5ac215884b08fa))) (q (q (w 0x1e1a215cbeb0c9e 0x17c41e7866d0c42 0x1e2462e8569068e 0x25ac20b84210e7e) (w 0x2e8c2c08be7137a 0x2164284885310a2 0x2e8e20e8be68be3 0x193c21585f11096)) (q (w 0x10ae426816b17d6 0xf3c0988bd70ac9 0x247c5858525079a 0x4c623e841d028a) (w 0xd1c2408407143d 0x21442c08be3121a 0x2fac327847d87ce 0x2d2425b45f182d6)))) (q (q (q (w 0x18643c3845b079e 0x24341f08ba4943f 0x287c31086530b4a 0x1d044c9896b120a) (w 0x193c42488510e7a 0x170a50fc5810a12 0xf8462e8055082e 0x287c2b58bb71236)) (q (w 0x18945e8491b8b02 0x212c2c0841d159e 0x2fac42685f11236 0x2c22215c16b0856) (w 0x112a2f8c4cf170a 0x3cc264491b8842 0x18cc30c4a1f8902 0x2c2e5fb84c49613))) (q (q (w 0x2d2624181390a49 0x10ae21585f11099 0x16c42c08c51188d 0x105c22545f18c62) (w 0x25e421d85fc974b 0x127c0a24bd18b56 0x25dc1f083d917af 0x5ac4288581121a)) (q (w 0x11225f1c42b0b56 0x248c02c4be7882e 0x2c2c24080550b92 0xbd62d582f480b3) (w 0x198433386351851 0x5ac5f182f497d7 0xf625f1c8570856 0x2fde2ea8bef150a))))) (q (q (q (q (w 0x168a480c9010e8d 0x2e9a614c9d90056 0x5125d3cbe30c9e 0x311e42883d908e6) (w 0x1c402d840f1809 0x311c200844d0892 0x1eec4db81311096 0x1cf435d896b109a)) (q (w 0x1eec4db856b0e8e 0x133c0b5884d174e 0xf341e984fc8263 0x193c24f8be0936f) (w 0x2e9c49884fc974f 0x2124215816b10a2 0x264c5f1864f0262 0x133c426856b0e7a))) (q (q (w 0x13f65eb84fc9263 0xbe44228bc115c9 0x13f42008407089a 0x10ac0b5884d1262) (w 0x4c60988be30c9e 0x16602c8417188d 0x120402c83df09dd 0x30a422640599616)) (q (w 0x2edc1ec8c5d08f6 0x514428858112ee 0x13be2d78aac85f3 0x1fdc586839f1241) (w 0x2b6c0b144fd908a 0x2aa2490c959165a 0x58c425812101da 0x1124038841d02c2)))) (q (q (q (w 0x2be41d74931889a 0x181407682731082 0x24c41ed84030976 0x2164490884509fa) (w 0x264c3a386bb0e02 0x278c424856b0e7a 0x2c6c02c82f90c9e 0x10ac0b5884d0262)) (q (w 0x2fdc265405997c6 0x15ac3a386bb0d86 0x21441ef844d15e2 0x20da098c2f9079a) (w 0x24844228bfb1262 0x1d1c35d873d1326 0x212432789e30ad6 0x2c6c17c8bdb0262))) (q (q (w 0x21342158be300b2 0x10e453c405982d6 0x264c4b580ac8263 0x1dca056c56b0e7a) (w 0x149c28c416b8e1a 0x164296884b05f3 0x113a215c859109a 0xbe402c44fd87d6)) (q (w 0x4a420e852085f3 0x20de0f484368d87 0x1682490c4831839 0x12224f1c1e907d6) (w 0xa45618a79893e 0x2e14226805b13b2 0x2aa24ecc3e712f2 0x2e52554c935128a)))))) (q (q (q (q (q (w 0xf642038c570b7a 0x1fdc0788ac3093e 0x1c460787bb1552 0x25e45c2844d082e) (w 0x164293884d10a2 0xd22556c3e70856 0xd261f384cb0186 0x1d1c35d8aad13b1)) (q (w 0x19624ecc84b1092 0x1adc48285f51682 0x303c42b87bb1552 0x21420b80710fee) (w 0x1e6c4bc8b85089a 0x21444ec856f151a 0x212c42483e710a6 0x7f42d049d9909a))) (q (q (w 0x19fc61c85af0bfe 0x10ac29389d90baa 0x164425852f0fb2 0x276642483e7109a) (w 0x88a554c4f116c5 0x2ab62e185c50842 0x2b6e2ea8c4115da 0xf9c5d78aa91769)) (q (w 0x14bc3ec84cf109a 0x276402c884d1096 0x30fa4ecc42b1092 0x1dba554c5b30cb6) (w 0x21143068a8916ca 0x30e41c0862103c2 0x16f433f8b2b069e 0x2aa42cd85a10afa)))) (q (q (q (w 0x2aa629787d90a4e 0x10345ae82010b41 0x2f541ec863f0b62 0x21446208aa916c6) (w 0x80629787d90a4e 0x2aa62cd8407068d 0x264c31087790ca5 0x16941018c6d187e)) (q (w 0x23e42d1859b0e0e 0x298c5ca83ef0b7a 0x149c423884f10a2 0x215423185290a56) (w 0x17dc3294ae590ae 0x1da4380877b075e 0xe0430688450ede 0x16f433f8b21069e))) (q (q (w 0x2b941e783470afa 0x14bc3ec852710a2 0x2764231884d00b2 0x214c215884b10aa) (w 0x112420b820110ae 0x215442589d908c6 0x80642680590856 0x11542d3878b0add)) (q (w 0x23e43838c6c8b4f 0xd3c1c08ad48bef 0x194c310867d0e0f 0x11542fa85f918ca) (w 0x1da43a087790ade 0x1c944c689930e02 0x8041ed84b70e56 0x19a42938847109e))))) (q (q (q (q (w 0x14bc3ec85290a56 0x2764231884d00b2 0x214c215884b10aa 0x1156394876c8403) (w 0x17fc38082730e0d 0x30e430685af0ede 0x28c42be867f0c42 0x149c1008adb0baa)) (q (w 0x213402c852f0fb2 0x212c42a89d908c6 0xf4c5fc42018856 0x276457d82008e0f) (w 0x3042100c2f9109a 0x27742ce478b87c2 0x7aa56ac5af13b3 0x314423e4ae583fa))) (q (q (w 0x166c1018b5c95db 0x18641f08be905ae 0x5162c081450c3e 0x16041dc878b00a9) (w 0x2f1c2fa856e95e3 0x264c3b987410ef2 0x17de2fb870d131a 0xfbc2d380551459)) (q (w 0x116c57888570bee 0x214c5768849028a 0x211c427858115b6 0x14ac30486690a4e) (w 0x212c02c8c410a52 0x1562158201109a 0x2ed43188a95187d 0x16442582010856)))) (q (q (q (w 0xbe402a84cf109a 0x1661f1844c80ab 0x1564268b1b00a9 0x12da0a2c4630971) (w 0x2f0c42a420188c6 0x26f4286845b08c6 0x30d442881630d6a 0x21243fb80df00aa)) (q (w 0x1de43c485ee85f3 0x21521f1c85316be 0x2f041f1842b921a 0x1fdc17c817d108a) (w 0x11240388085081e 0x1eec424884b089a 0x151c203840110ae 0x9f453a8a6f0a4e))) (q (q (w 0x15ec5ab8579099e 0x1540d1885910a2 0x169e311898087c7 0x1134200841704f9) (w 0x243a2f7c0550896 0x29ba2fbc0df08c6 0x17dc424884d98aa 0x213e267885100aa)) (q (w 0x214e20384011219 0x213c42a8a2d8ec2 0x15442585ef00e2 0x1fdc28c85ef8f76) (w 0x15cc2bc81710336 0x118c598484f80aa 0xe7c420842b0c46 0x2164425852705f2))))))) (q (q (q (q (q (q (w 0x1eec42b8407099e 0x151c53a8a6f1092 0x1124207844d00e2 0x156413e857b0802) (w 0x10ae4288055109e 0x10ac0c9817b15e9 0x10ae1f1879b0f76 0x1e6e28689bf0979)) (q (w 0x2b6e02a8a5104f9 0x140148489098d 0x12f2263c3df0dca 0x26f44c6850d18a6) (w 0x118c0b186b50d6e 0x1824263884901be 0x1fdc4258055186a 0x248c37244c780e2))) (q (q (w 0xd841574aed87be 0x2a2436d8aa7075a 0x47c1cb80011082 0x1434288884308ca) (w 0x1b9420780111562 0x26f440988470892 0x58c47986f90d6a 0xf843fb87bb01be)) (q (w 0x1c42638aed1092 0x66c42287bb15b6 0x10ac0b88571034a 0x15642a3827d1096) (w 0x216402a884f0a4e 0x2da4392400187c6 0xf9c42484630402 0x133c2b1874b07b6)))) (q (q (q (w 0x15461a857b0af2 0x1f6442c884b0a6e 0x213402a40118002 0x17bc07f43e390a2) (w 0x180c53a8947174a 0x188c13985cf10ae 0x275433883af0ce6 0x316442286f90f12)) (q (w 0xf8c424846316da 0x14dc4288055099e 0x43ec88591096 0x25e207fc01102e2) (w 0x42b183e38872 0x15461a80ff0ae6 0x11964b783388857 0x1e1442b8c3714f5))) (q (q (w 0x10e42248b130c12 0x30d407f85730ac6 0x442318b6d10a2 0x1f6442c884b0a6e) (w 0x402a842b1092 0x3fe20a89788023 0x1056428805514de 0x9f4215c4011525)) (q (w 0x15438f8a74898f 0x140a2f7c60910a2 0x131c02a8c35079a 0x4420a80550bde) (w 0x112428a84c4882b 0x1542a1827d07be 0x17be1f08a92898f 0x10542b9854304fa))))) (q (q (q (q (w 0x2112008c0550022 0x5a417c427d969e 0x11342248071081e 0x13cc20081710f76) (w 0x14dc2b9857909f6 0x216461a884b0ac6 0x1d841e680010fb2 0xbe602a801110aa)) (q (w 0x4442a842b0ec1 0xbe220ac2f900aa 0x15420a8573098e 0x21545d182f8898f) (w 0x16d45f545438022 0x138406f89ce8db7 0x5c40cf87bb0fee 0x173c139827d1092))) (q (q (w 0x100c5df80710c0a 0x2164224844b07b6 0x1b6c42b841d02e2 0x1d8400084c70a86) (w 0x15ec008885505f2 0x15420a85730a4e 0x17dc0b487f68003 0x1eec5d280710023)) (q (w 0x25ec2bc81711092 0x13d402a88510002 0x15442884fb14ea 0x25ec531427d899e) (w 0x15e40b8801085f3 0x13cc42487bb099e 0x154200844d00e2 0x12e4577883a8023)))) (q (q (q (w 0x149c2868731131a 0x1124231840f0022 0x13cc20088490f76 0x44288c3505f2) (w 0x215413e84cf00aa 0x24c43fb40119096 0x1aec34b83e11802 0x5c4580850f0e6a)) (q (w 0x212c5dc884908c6 0x21544bd85270af6 0x442b9855b0fb2 0x46000805510a2) (w 0x198213ec055145a 0x9f400886310be2 0x2a7c49844158002 0x5a420787f70a22))) (q (q (w 0x212422684491602 0x1d84425847d07c2 0x149c2bd81710022 0x9f42b9855b0fb2) (w 0x9f620a800100aa 0x1fda20ac3cd17ed 0x2c040b48511157a 0x1134207807102e2)) (q (w 0x212c4a784030892 0x156c3ec85270af6 0x1d8413e84150ae6 0x402a88510022) (w 0x442a285188023 0x1992000c0550002 0x12a433140118c7e 0x9f625683d880ab)))))) (q (q (q (q (q (w 0x15ec2bc84fb12f5 0x11f606e8aa6882b 0x17f2263c6390cf9 0x2a8a28cc3d9087e) (w 0xca4333454381c2 0x1b6e254864a8be3 0x1a14338474b8cc6 0x1d8621e806c8d0b)) (q (w 0xd1a3c2c1170a1d 0x30c0da43478b02 0xddc3ed402f805e 0x1f66296852f10e2) (w 0x1ef2409c52d1879 0x125c165483b89d6 0x51c0f982310862 0x64c3de42318292))) (q (q (w 0x125e29e8b028597 0x210e43784e10f79 0x21ba425c5e912b9 0x258c60f484f8636) (w 0x16042e648518a5a 0x21664b48c1e90af 0x24c6275831b17bd 0x257608c811d0d1d)) (q (w 0x258e18a83610759 0xd841d682cd0ce1 0x9d413b868a939f 0xd5c50e8c1e93ab) (w 0x15642aa83d8945b 0x2e6253dc5730aab 0xc4c1d64a898a5e 0x9dc0e0431386a2)))) (q (q (q (w 0x105c47f4aa384ea 0x34005881895b7 0x212c2264aed90d2 0x2bbe311860c9097) (w 0x2bc62f4826f1081 0x996015826515c9 0x9943028af110d5 0x1004203844d0b42)) (q (w 0x188c2968a4295cb 0x2bc62978ac89487 0x1ef2576c00715d9 0x2143ce4af582fe) (w 0x15ac0bf81950ff2 0x14b42268b5f0e7a 0x303c43287bd10c2 0x21c437685d714ea))) (q (q (w 0x21b4267886917fe 0x1e745e0885c95f3 0x16943de8195032e 0x19b43c789050ca6) (w 0x188c267852d1486 0x19b45af87889487 0x2c06038844c95f7 0x1f6c0cd87f90bee)) (q (w 0x21840b88afb0a6e 0x219453785790f7a 0x21c425386231486 0x173c2eb85d507b2) (w 0x21b457284cf10d2 0x1f6c53987f895f7 0x14b429b811f10ca 0x1a3428685130a4e))))) (q (q (q (q (w 0x2bc2e1874f081e 0x184400f857d03aa 0x118c10084b90c1a 0x217200fc81710be) (w 0x6940b887bd1046 0x14dc43287db0af2 0x412411c5270a5a 0x2dbc18e803701a2)) (q (w 0x1d7415586bf01b2 0x11a423082c5099a 0x754306860f08b6 0x1d6c38186d90d3e) (w 0x10943de8bb10eb2 0x205c42f886914de 0x19b411a84cf10ce 0x217201bc6230ce2))) (q (q (w 0x115c1ab879d053e 0x1184162875d0556 0x754306860f08d2 0x2ec43ac87030db2) (w 0xdc4328569085e 0x2184411866d0ce2 0x27bc4d18743003e 0x1aac34b899312d6)) (q (w 0x1de43bd87810e02 0x217c31186530f06 0x21b42f684cf10ce 0x180c13985fd0b4a) (w 0x7e57c886f15f6 0x2fdc38384390891 0x21a457c801f10e2 0x216c0c08c1e803f)))) (q (q (q (w 0xde1d083990ff2 0x7e00f8a9310c5 0x416254849f0c31 0x1604082897707b1) (w 0x7e5728869003e 0x2a1437c803710e1 0x60449a85bd11e6 0x217442d85a3050a)) (q (w 0x218c1c9839904de 0x21c3ce80710bd6 0x212c3fc85e91082 0x2f9c1ec8449089a) (w 0x21a4572801f10d6 0xde2fb87bc803f 0x2cf2162c3a10ff1 0x37c3de44618c46))) (q (q (w 0xc6c1c9885c88d3 0x160408245698cae 0x1d662f488408d3f 0x1d6e2318a9711f9) (w 0x22c227475d90b6 0x208e045844a8ef7 0x208a425c57f0f79 0x5c401b48238842)) (q (w 0x26f45c887db02a6 0x218c10084630e4a 0x21c425384ab0bd6 0x175c2ea886d07b2) (w 0x21a45db85c90b02 0x1c421083db15ca 0x2243fc804f00ae 0x7c1f388611236)))))))) (q (q (q (q (q (q (q (w 0x208c42085e910d6 0x2ffc3834037899e 0x149c296887117ee 0x217c434886d015a) (w 0xda027c4cf102e 0x217201bc421162e 0x217202bc7f9072a 0x208e43787bd1696)) (q (w 0x15e427c81a502e2 0x164c2fe4af9894e 0x2c0e4bb85d715f7 0x1724585c26d0895) (w 0xa1435c8c1e961b 0x217442d82010302 0x1e741c9839910c6 0x105c1e98adb17e6))) (q (q (w 0xf6c2c0886d10c2 0x10fc581886b07ce 0x2702589c5db10e2 0x173258dc20108c6) (w 0x1fe45868b131616 0x17a4420841714d2 0x7c2678b0310d6 0x14342078b0c9607)) (q (w 0x188c2b44b0b8a5a 0x219453a886f0f7a 0x1c944de84631616 0x218c10089930ef2) (w 0x7c1ed84cf0bd6 0x2c0c1ec8a8510e2 0x17f22b4c86915ca 0x21a453a886f08c2)))) (q (q (q (w 0x103c61b4461899e 0x2194296850d0bfa 0x21042f4886b08c2 0x1c944de84630ad2) (w 0x218c10089930ef2 0x7c1ed84cf0bd6 0x2c0c1ec8a8510e2 0x21b4230c86915ca)) (q (w 0x1ef40bf804e8ad3 0xaaa027c4f910ca 0xb0c3a88af90dbe 0x183432b886503aa) (w 0x21bc3118a430c22 0xfac40c80a5009e 0x1da43958701006e 0x15a42e789930ef2))) (q (q (w 0x26f42318b910fb6 0x133c43082010e4a 0x218c00f83db10da 0x2b9458183d90bd6) (w 0x11c566404f90d2 0x584052853301d6 0x206458d851302be 0x56c1f5810b02e2)) (q (w 0x179c123824502b2 0x19a45c887db009e 0x12ac2538037102e 0x26f439586bb08c6) (w 0x17ac43182010e4a 0x21a45728b0307b2 0x7c1ed886d099e 0x14fa023c8610ad2))))) (q (q (q (q (w 0x3ac39c88fd030a 0x1342098acd0e36 0x2c6c28983390852 0xe0442d885d0242) (w 0x118c40b814106ee 0x26f439586970d76 0xd3c43882010e4a 0x43c3c987bc809f)) (q (w 0x2064052804f0fb6 0x11c438867d07d6 0x2184100872b0d76 0xdc00f83db099e) (w 0x218c25484a70916 0x2b9458183d90bd6 0x7c1f3886d10d2 0x11e1f3801e806f))) (q (q (w 0x21ba027c0370589 0x14b4311886514ea 0x11842e786730cde 0xe5442d885d06ae) (w 0x21ac5fb88710736 0x268c02788410bd2 0x11c43082010e4a 0x133c43680370ff2)) (q (w 0x17ac431801f07b6 0x21a45728b0307b2 0x21a458183d90d3e 0x107462f401f95ca) (w 0x11e2538a60806f 0x13e29080c70a35 0x1fe2155c3830cf9 0x37c4e642c3872a)))) (q (q (q (w 0x29d2255c07108c3 0xd5c2d344f99812 0x1c6e2e786028ad3 0x143239cc49f16a1) (w 0x12da3c9c56b12da 0x14124e6c513137e 0x2f1a280c501079e 0x21a4576416b82d6)) (q (w 0x34c09581548a0b 0x55c05c815a81a7 0x8342058ac08173 0x90c33f40a38146) (w 0x1fc40c420d847e 0x16045be440b8106 0x101c1ec4819978a 0xacc31a861a9487))) (q (q (w 0x2b0611f860294c3 0x58207ec00901f9 0xf841ec4ae5821e 0x1f5a57cc97d15db) (w 0x24c225418f831e 0xfa4041844c9607 0x2c362a4851e9617 0x1982589c41f0891)) (q (w 0xa9c3074b1b982a 0x18344fd82ec9643 0x198433386210602 0x131401784ca9657) (w 0x16940eb8a14965b 0xeba50ac59b0b46 0x26141d84a1d943a 0x2d2e06081b89683)))))) (q (q (q (q (q (w 0x187c30c82d70579 0x2d061848b40969f 0x166c2d1820303d5 0xd540c683ae96a3) (w 0x29c424f84ca96c7 0x2344f44b6587d2 0x17341e385c296d3 0x2db620385a0878f)) (q (w 0x2d425b7c3e70b45 0x27b43084b7d87ce 0x2e561538610970b 0xba24efc9df11bd) (w 0x163462b4ba3854e 0x12fc2264ba78b16 0xf142c18a029763 0x101c20184ca976b))) (q (q (w 0x1be437082e8978f 0x936126833497ab 0x2f5e015802d0b45 0x307a223c447078d) (w 0xc07e4bdb84f2 0x121c250852081fb 0x12842434af395e6 0x2f7e2d5859c890f)) (q (w 0xcc62281ff00a9 0x13843e34be18b3a 0x2fae5fa857897c7 0x51a5b6c3e116d9) (w 0x17f2066c113019a 0x17743bb41138b6a 0xb4c2c683450b8a 0x199454a86611286)))) (q (q (q (w 0x1454607878697f3 0x17142e6867d0b1e 0x186430d8345067a 0x290c331433d8c62) (w 0x290e15e894303a6 0x18640648bf9067a 0xaf219ec6310c36 0x10e416a85cb0686)) (q (w 0xb562ed86790cf6 0x1ddc2ee83750cf5 0x19844a182d30b1a 0xcf21a1c665152a) (w 0x32416a8343020a 0xb56318861b0c32 0x72410286050bcd 0xf6420386630656))) (q (q (w 0x29841c785c50b1e 0x32416a8a43068a 0xcf6082861b0c32 0xd0e2e2843b0b99) (w 0x2edc0648b07036d 0x168a2e5c3430876 0x1e1c11184bf04d2 0x172c2e184190836)) (q (w 0xd0c1a282bd039e 0x186c30c80c9067a 0x3b425c433d820a 0x1ff40c187a0868b) (w 0x106452e45cb911e 0x202c08687ea9487 0x14f42b54a5d9102 0x2fee06e89d697f3))))) (q (q (q (q (w 0xcaa600c5d90b89 0x19941698943071e 0x1864064833d152a 0x3b4553433d8c36) (w 0x179c1e98786980b 0x1742a785c30a42 0x136c3da4c1180c2 0x2c0038744982b)) (q (w 0x1c40e4c1d91b6 0x30a6006887f0016 0x145e28b84a10911 0x2024003800b0e75) (w 0x208261ac809001a 0x224c003800b001a 0x186c59f8814986f 0x24464888656902b))) (q (q (w 0x167261cc5810b45 0x12842424c3d8b02 0x19265228648987f 0x1712522cc4b0cf1) (w 0x311e10b8c418bba 0x1fc2323c6490c8d 0x1f1a324c52d0a5e 0x1f72625c8c509d6)) (q (w 0x17fa628c87b0a5e 0x11d41ec4c598baa 0x1f9429e88c688eb 0x188c46146498c92) (w 0x1c9e393814498bb 0x317e1e683cf0ac5 0x15e2324c64913c9 0x2f541d549e598be)))) (q (q (q (w 0xa341458c3497ab 0x319610b8c0098bf 0x1ed2635c5e90fed 0x2a3c2b94c6f89d6) (w 0x16e44ec4c71820a 0x69e0d3857a8b73 0x27662ea8b931461 0x2b025c9c5ab0bfd)) (q (w 0xdc433d4ac18bc6 0x31d62ea8c738c7e 0x1ed263bc5b7184d 0x16dc4a74c79832e) (w 0x309e613866698f7 0x31d663a8c7b1869 0x19f263ec63f0cc1 0x136c2364c7f92f6))) (q (q (w 0xa9c21880cf07f2 0x5240a3856d0ad6 0x1d0c19b8785019a 0x1bfc48b896b0d5e) (w 0x45c1d686f90df6 0x2e7440187d706aa 0x65c33e85270a92 0x1ed43fc8c7f100a)) (q (w 0xb6419383210ffa 0x201c3ff88090602 0x19ea066c5b50c7e 0x33433240cf8baa) (w 0x30c461a863f18fa 0x29d2066cc750ff6 0x28c23fac8090fea 0x283c5444c7d8cb6))))))) (q (q (q (q (q (q (w 0x178433d837b0ffa 0x129c40187d707b2 0x201463e8549173a 0x16d432d8c350fea) (w 0x31d43fd88090b6e 0x198a066c0cd099e 0x3344a747f58652 0x283e099851e819b)) (q (w 0x197c10584070b75 0x101e29688028417 0x1f5c3a18a0f0ad6 0xd5c1b287810ff6) (w 0x65c18d89810cae 0x1f5c0c587b48cbf 0x1fdc135844a941f 0xd0c40585e9082e))) (q (q (w 0x1604404869f07b2 0x31d600483c69513 0x31f60f081df057a 0x187c31a8afd186a) (w 0x1cea63fc5810c32 0x186c06486151822 0x2a242ce46158c32 0x2f142ed86150cb6)) (q (w 0x1a7c1ec8977082e 0xfac1f385811012 0x2ca461a461587c2 0x2eda544c5810c6a) (w 0x186c064873b0b02 0xfac2c086151512 0x1cec20b8c0a8c2b 0x185411e821b178a)))) (q (q (q (w 0x18561f083eb1012 0x10841ec847b0e75 0x202430a85cd0686 0x18561f083eb0b02) (w 0x30d4544c5b30b39 0x105c5e285df18fe 0x18cc31a83d90686 0x160440486150c32)) (q (w 0x12a30ac3e107d6 0x143428784d309ba 0x1e244c9896b096e 0x5643eb85370cda) (w 0x1ffc24180c71006 0x12e22d8801100e 0x12a269cbb70e75 0x1e1c310864d05ba))) (q (q (w 0x1cbc2698483017a 0x10fc22185db1022 0x109420b8bc50b9e 0x203c2c0880907a6) (w 0x1f5c0b881528097 0x1a5c39e87650ad6 0x136425b872b1326 0x20442b988050a5a)) (q (w 0x54e2f4880a817b 0x1fec3fb80bd0baa 0x2bf410f805d00a6 0x1cec2108bc50b9a) (w 0x11dc252847b1006 0x1a7c547880108b6 0x2f62c08b3f0546 0x30d42d78c7d0b39))))) (q (q (q (q (w 0x173440c823d15fa 0x194a221c581178a 0x1f5c2d2876512be 0x72411d81590066) (w 0x1fec1518223149a 0x30d42d7860089a7 0x17042698c6518be 0x300456a8c3489a7)) (q (w 0x15cc40284d909a6 0x5643eb44d38842 0x179c5a38247048a 0xca300c8110b9e) (w 0x257e0e482170b76 0x20143fe84eb0cbd 0x88c63883930f6a 0x134c30089b912be))) (q (q (w 0x24ec15c80c50ff6 0x110c20784210e76 0x12bc31b88031022 0x186448f86210c76) (w 0x2a3c34f8b3f017a 0x1854407804b07b2 0xf9c1f583e11002 0x12e1ed85811012)) (q (w 0x1ed405ec4e11661 0x186c158833c8887 0x134e2d683d8895f 0xf3440c46158bae) (w 0x197e31c86150b76 0xac430d8b3f0c6a 0x86c5e28b51186a 0x20240018061043e)))) (q (q (q (w 0x24342c085a30406 0x79c39d495f8096 0x186430d82230192 0x88a526c63514c2) (w 0x324159873b03ce 0x197a530c6190c36 0x30d45268a610c76 0x80c404823d0b82)) (q (w 0x12c48685810b46 0xe5c111465f92be 0xd2c5a84ad583ca 0x168c4af81cf15aa) (w 0x200257ec5810096 0x79c39d84810886 0x116c56a87f915fa 0x188431d86390e5e))) (q (q (w 0x73c5268a61101e 0x12c2c085a31012 0x1d7c39d444392be 0x1415c8b508ebf) (w 0x54a3afc5a30ebe 0x8dc10b87f70c06 0x80c32f8443186a 0x12c48685810b46)) (q (w 0x79c210873a8887 0x175440585e90fee 0x17142e6804b0b46 0xaf232fc5810886) (w 0x1fde0e781e50732 0xf3c326861b18d6 0x24342d182030b76 0x179c0e7880b0096)))))) (q (q (q (w 0x110c2e2865f0686 0x18cc19e495f8b02 0x12c48685b107b2 0x20242c084430686) (w 0x1d7c02f8600867b 0x200c19e82b70ff6 0x18643fb8477094a 0xf643198a8f167e)) (q (w 0x179c0e7895f0b62 0x12c2d1890d1012 0x173420783430b8a 0xade32f85810886) (w 0x136418880e11429 0x1fe42b988050f6a 0xac430c84731002 0x2a3c34f8b3f0c76))) (w 0x300430a880f186a 0x80c40482b70b56 0x1714025890d0b46 0x15bc5810886))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(8,1139547609419415733),(15,14564114486),(19,13356040329),(23,116009685147786),(25,1044959370579132584),(27,1089992070801334486),(35,8412728729038447386824),(37,133604018733086),(39,120960977551507),(42,1121523865128444088),(43,100059853537310),(44,13490045063),(81,1049435480939176076),(86,2332717292596215017449750878502944),(88,846853145309220565352855535686),(91,503637179181652529255754080857739783372866),(92,8117414157133615882380),(94,4464634531228745654297),(102,9335174030106943537182),(103,139104597450940),(105,66497856896848966259548307),(126,117659959222411),(127,14698602701),(130,133605831155925),(137,136905372827849),(152,1026942225236975816),(162,12618090910408166268950),(169,131951998918686),(181,511805285337479959051515661745160391819330),(199,5829873742162616893457),(211,123709555220625),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(234,2900067),(238,1324083581899038726),(245,819750800968704134),(247,16617053857906804222948496783695994914),(253,125732122414916735919767560),(256,12618090910408166268998),(261,131957033476281),(262,139102986313901),(266,1342097980676988938),(273,837765199746654346),(280,212523165492200682788326650029407069528578917757329434),(294,94902890714777104454901799),(306,100067437764751),(318,1103507267864068296),(341,1139544860908757149),(342,11289920813158069854226),(343,11289920815357093109778),(347,133601267171358),(350,837769598330101906),(351,1089973376486105234),(353,106115086336030),(354,100067302621214),(357,819690869933482001),(362,1139547611231699126),(376,136905574195416),(377,837771247530205330),(378,1121529914053034158),(380,76473708765682324488224968),(381,1589788262728417294),(393,11806208973589042167833),(416,1139531666702311611),(417,15168282794),(418,12617969311018801094687),(419,9150679567226086424774),(420,14497276051),(421,1851527),(438,1139540462862344379),(476,1139547611231781084),(483,1017924578943811722),(485,14794739153262386675778),(494,179225227747334),(497,14832820429),(514,16712081584),(515,8043492053604476100638),(517,819735406262214710),(520,181425459003467),(521,181424519471114),(522,1139547610225057952),(533,14698619081),(539,15167963271),(545,133602139684894),(547,8338824639908823556234),(554,3039575),(560,26599578080260235488075790),(562,1562782060006162458),(564,819702964561371159),(565,132506319544525),(566,2312442308819152052944432278290450),(567,120960977158283),(570,8412683687543608770707),(574,16926990841650492131713038),(579,1089992620221554834),(587,37782510927659966457446429),(597,43222345070031618512773145),(599,1121530463943147701),(611,1139544311153000629),(617,1085495618603483340),(631,132506990420137),(636,9187564043776204480729),(638,13557153927),(640,136354476007638),(642,819754099772031030),(643,1117015867454554311),(651,1089992620019769490),(652,8892375604000712196296),(673,2332704912893443004169322554933273),(676,1139536064883155144),(677,1026942225773822109),(679,1135039062661112010),(681,4612208486017445355549),(682,1026944424931295389),(692,309521584070535900715809177632),(703,3579060201952221806617),(723,309521584070535900715876286496),(724,1621357445551554600),(732,132506319397033),(733,1117024664621220008),(739,124258572689581),(741,8265006123021417054241),(745,1783487032405360684),(755,1135039063399170220),(757,14698619093),(759,1794249),(760,1121523865061171369),(763,284753715345052483775252078606),(778,1085497817962414292),(786,1654985),(789,13724918087124272185396),(790,13724936101522781667380),(791,13724936103172250435636),(802,1135043461982863572),(803,9150688575525389566132),(804,1135030266030686301),(805,1135041812513849524),(806,1135043461982617780),(833,14351864145614343323654),(834,37783396497491139636985912),(835,14499438098204019736582),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3449143),(842,3514655),(843,3547451),(844,37782916774058281973399612),(847,16309231829),(849,3350805),(851,3449113),(852,3514649),(853,3547417),(855,3416349),(856,3514653),(857,1292601819780579388),(860,2810177),(861,3547423),(862,14499591230488700059682),(863,14647165183078376472610),(864,14794739135668052885538),(865,120960977199261),(866,26576027694),(867,990912324880752787),(870,26307592238),(871,247603725590029681966163705866),(873,3350827),(874,1364621477110235174),(875,3547439),(876,3186995),(877,1135041812513890484),(879,3350835),(880,3383607),(882,891808394335355014),(884,3547447),(886,16712081644),(887,3416379),(890,13872496542762679066649),(891,80273610948675),(896,3547457),(897,3187043),(898,13097638698481107927106),(899,9335169527061703000269),(900,12876277769596593307714),(901,3219811),(902,14942313105852063088706),(903,15052993570294320398402),(904,3252579),(906,15838306347),(908,30226244885684920770904074),(909,16174678125),(911,1089994819580379341),(912,3187027),(913,9150593972441799458873),(915,284755528881373903497283764246),(916,3514711),(918,12765561280205473407007),(919,76171477315282266889027794),(921,1418702609883824188),(923,127558516924591),(924,981904030141407383),(925,711649014735487006),(929,3514721),(930,1089951383434608754),(932,1080944184179867760),(933,76171514204269013099806900),(934,1654855),(937,277330306792363168098576302114),(940,100067235995702),(941,284753715345052498618726211606),(942,30908242585300873994083168421199208470),(944,914325292021031050),(945,1292566082363998234),(946,11585118278274758623261),(947,3121523),(948,3416435),(949,3449203),(955,8412526043962317013138),(957,111063963394187),(958,10134601863),(959,11806208973589243494429),(962,12765561280206010277917),(963,9003105606939157643476),(965,16711958729),(966,132505983885488),(969,29319845736440270149992480),(973,27808651550416138681237526),(988,80273610948632),(1004,57128644878783260614418486),(1018,1121530463204679849),(1033,309514329630174497402702397472),(1034,9298276039463032791218),(1036,1135040712867938506),(1038,837749804301860922),(1040,864771402066083904),(1041,792356585627828931104357138464),(1043,963869287847886934),(1045,981864992377716826),(1046,1008886590141939808),(1047,7822338331537795268742),(1049,1950094376806252576),(1051,15168102535),(1053,819721659145199670),(1055,1135006073687965820),(1057,1116992769119412278),(1061,55009703852667581214482458),(1062,125359426838743),(1063,9150404751430072582169),(1064,309514329630138468605683433504),(1065,16309231817),(1067,16309108906),(1068,309517654212968340240143351840),(1144,1080930438539124793),(1145,3383583),(1146,2629919),(1147,1445673074652561430),(1148,14315123807345938333762),(1149,1117024664016519257),(1150,10551947470165694996502),(1151,13557424273),(1152,1589806406348177440),(1153,1292568830941724704),(1154,3449209),(1155,3088705),(1156,36574286156377732283760672),(1157,8264979067335235330075),(1158,16309354694),(1159,26599578134303431016497166),(1160,36574286124867380446691360),(1161,2892063),(1162,3088695),(1163,3383611),(1164,8855148803293056737310),(1165,1163403),(1166,963836847221055574),(1167,14765744338),(1168,1094495670428213395),(1169,14497276039),(1170,1008872843427651671),(1171,8855419025868775497821),(1172,12618482721376321060879),(1173,86441553801713007995387935),(1174,8855139778499468304443),(1175,1163335),(1176,36573585126059736060657689),(1177,12987016787981636935697),(1178,10551947470165694996494),(1179,86441775180659589822799886),(1180,1008885485730537503),(1181,1094477525801844870),(1182,282280554205729115229634494482),(1183,11437526296992653131814),(1184,11806479192865622130736),(1185,837771247731761298),(1186,10551974489564368805902),(1187,1080959577744744497),(1188,2629947),(1189,1445688469694595114),(1190,8154325639884241059904),(1191,16980517096),(1192,1139547611231568050),(1193,19647258394216945615552526),(1194,37782916796576829731733536),(1195,106113475657758),(1196,12952387614),(1197,963850593868234838),(1198,123615100291544634567647238),(1200,2892097),(1201,11806479223652350337056),(1202,1896046233139855382),(1203,29319845686869884500394006),(1204,1445724207111176252),(1205,3383643),(1206,2892123),(1207,2842939),(1208,2580767),(1209,931027628072796158036596424736),(1210,1134987379708313724),(1211,16175087821),(1212,1761482),(1213,1139536065151606984),(1214,139102919434394),(1215,29319845722916825407553568),(1216,36574286084320138514333728),(1217,2629943),(1218,1445686270402805782),(1219,2810167),(1220,1292563883072208918),(1221,16980418780),(1222,3449175),(1223,2810143),(1224,26599578080260235488083990),(1225,3383639),(1226,3088727),(1227,1292563883072307222),(1228,1292563332980850710),(1229,9150548936445525671993),(1230,9335079442422691348680),(1231,9150593984536427307062),(1232,2892119),(1233,3416445),(1234,16980418748),(1235,1621353595046060072),(1236,1139547611231617208),(1237,16309330098),(1238,129755929600175),(1239,1121523865061089449),(1240,1400652473420890154),(1241,18136064257745605194104854),(1242,1139547611231699122),(1243,1117015867454570701),(1244,16309387434),(1245,74959267578856266007511130),(1246,3416411),(1247,2842967),(1248,1544785255830536218),(1249,1135044010932404336),(1250,1761422),(1251,1121524414682103894),(1252,139104395829424),(1253,1666466567536140370),(1254,27506309415048039130251290),(1255,114859759342597481028821024),(1256,1134992872366907451),(1257,8929061886975671803965),(1258,117269494144196338226946082),(1259,19647110820264355939139598),(1260,139104395952309),(1261,16309330130),(1262,16174620839),(1263,15369437304),(1264,132505715417264),(1265,15570755719),(1266,9298172442926029996188),(1267,139102986518701),(1268,1163399),(1269,11806208971939372072977),(1270,3039547),(1271,3383667),(1272,3039553),(1273,7084382987553988771984),(1274,1715907196183052320),(1275,37783211921949166198521888),(1276,2842935),(1277,3039543),(1278,37783396497499936804012088),(1279,963823652343128097),(1280,2028448957264014187361744988487686),(1281,2028404384168011861222355525255174),(1282,1693481561117065272),(1283,13872496542212319518776),(1284,3121467),(1285,9298275992726473170974),(1286,3088755),(1287,711654509541335070),(1288,963817603619823671),(1289,13651153631026661179442),(1290,68311614263863674535338006),(1291,963836846482661433),(1292,9298167940976341516444),(1293,136343804387383),(1294,19647258443765338347929626),(1295,1094493471136735379),(1296,15167873163),(1297,14698463374),(1298,15167774859),(1299,11806461178466844147744),(1300,139104396001450),(1301,1666466560019808306),(1302,37781330205425513064038426),(1303,139102985822269),(1304,139104597450972),(1305,963836846482595895),(1306,7084261359569871495198),(1307,13651108582383788974135),(1308,1445686270402904086),(1309,139104060407989),(1310,11585073225236054728730),(1311,1950091627960090666),(1312,16175169737),(1313,123709756645530),(1314,139104597278893),(1315,851282595832750218),(1316,14698561690),(1317,124258102853737),(1319,9150449786876590481433),(1320,1646734),(1321,8412728725739308417174),(1322,118761685852310),(1323,123709488177302),(1324,1715924790516842528),(1325,14430060686),(1326,8855274911783164182555),(1327,1269899),(1329,76473708765682324152680648),(1330,7084252354570109820987),(1331,1026942225639637192),(1332,13557424287),(1333,14430060745),(1334,1026941125792456904),(1335,1026944424662982860),(1336,118211594076295),(1337,123709823377565),(1338,1121521666642092236),(1339,1026940026280837319),(1340,1089990971155439762),(1341,1026944424595751069),(1342,1026944424931451080),(1343,13872496542762007986201),(1344,9298280542513307254996),(1345,139104060407869),(1346,139104060383445),(1347,8043744272225300602907),(1348,136904365645990),(1349,963886330949066886),(1350,12987016787981636993041),(1351,133605831188693),(1352,1094498968963555482),(1353,1794246),(1354,136905573990569),(1355,1292581477406097430),(1356,1292586425544015904),(1357,29319845722898681519357974),(1358,10551929440923711389721),(1359,2842911),(1360,123709823656081),(1361,122105197422654854925770786),(1362,16376553682),(1363,16926990841650492131688462),(1364,9150666049830000468166),(1365,11806479192865420607517),(1366,1062973769357050028),(1367,29319698144468883111927833),(1368,27808651491856696322809878),(1369,16174678121),(1370,16174096433),(1371,86749319432977109074837529),(1372,29319698112917294823981078),(1373,10551803340134145040406),(1374,1562766664964194318),(1375,702640708921843736),(1376,139104395698349),(1377,14430126230),(1378,12765709902292852490266),(1379,891808394939449488),(1380,29319845736440270149648410),(1381,15168258187),(1382,2804242887868810346502),(1383,139103389311181),(1384,16980394189),(1385,13288857745),(1386,824253301285773450),(1387,1544765462205054998),(1388,16926990841650492131721238),(1389,13758750865),(1390,26599578080272879938953242),(1391,15101296729),(1392,132506319249577),(1393,14020088512500852293692),(1394,10551947455322220896270),(1395,123616834470152191827386402),(1396,10551929453568162258958),(1397,3514715),(1398,125358554316999),(1399,13651153631026661310546),(1400,29319808829438021958082586),(1401,599229175598864247485581377675),(1402,819708462119526431),(1403,7626953570371634206016490371997718),(1404,9335079442422825541786),(1405,132506990698695),(1407,10551929453568162258970),(1408,1622031),(1409,7453268318984904720518),(1410,118761685926023),(1411,1654919),(1412,1121529913046376658),(1413,14429593735),(1414,9335079442422691332250),(1415,11326598117525976858630),(1416,15101296673),(1417,14698463371),(1418,11437373169657520209951),(1419,13557391499),(1420,15839346827),(1421,76171514204269013838307544),(1422,11585118263981107462170),(1423,1139544312227045589),(1424,13651113095330338922551),(1425,2515308503280075497729613917339700),(1426,10588976081698453446681),(1427,29319845722928921511723030),(1428,136904366031017),(1429,5050894460773731803735194545209366),(1430,972895730300936330),(1431,15101239456),(1433,136904365760681),(1434,1121529913046130869),(1435,1950089428668399638),(1436,86441553801710807428620317),(1437,125358554308808),(1438,1693481561117065304),(1439,133605831123122),(1440,19647073926779507122053142),(1441,76473745632148873740386504),(1442,1012672734756945604285477224482),(1444,1094495119531794579),(1445,98416425255046),(1446,14429634643),(1447,8966135548799832473746),(1448,1017922379652120710),(1449,3652752582862803386374),(1450,123709823361169),(1451,123708816728209),(1452,36573843362462369216593952),(1453,72846488039968136470396960),(1454,810743601982406702),(1455,15237528569424879747159),(1456,75264524164654729448095776),(1457,11806208973588706598929),(1458,118211795402887),(1459,299616249518986732073845473305),(1460,1302663),(1461,1292583676697788442),(1462,14564270246),(1463,15168364710),(1464,1292568831210225696),(1465,16174678189),(1466,120960977616923),(1467,284744042757759830836367278102),(1468,1139544860908806301),(1469,118761685508231),(1470,1017931725500956806),(1471,1135039062661095628),(1472,12618009843415447429145),(1473,12654984380961251581974),(1474,1418697662014308402),(1475,13318999627365622546498),(1476,849303339624973870246088081440),(1477,277331515718236839119298248748),(1478,10552235715936553009183),(1479,7708108006276379231926934898696224),(1480,12765709898993713274909),(1481,136905372827824),(1482,13651113095329265180727),(1483,3039579),(1484,29319845722916825340444701),(1485,113652309244507547402698829),(1486,1139536064882999453),(1487,9335115476166841434269),(1488,1666456664415027250),(1489,11437499272096421175334),(1490,1679502),(1491,1876183),(1492,1794263),(1493,9335169527061367455961),(1494,11806353092076122865689),(1495,8929206035155875692742),(1496,119311441748110),(1497,132506319397062),(1498,245127845437653925773738852358),(1499,1851531),(1500,1089990971088363721),(1501,1666526483470770226),(1502,136904366022857),(1503,132506990485703),(1504,132506721984657),(1505,9298276039463167230162),(1506,16309387466),(1507,128107534688406),(1508,1139544311555875029),(1509,127557778874534),(1510,1139544311555596466),(1511,1139544311555612853),(1512,136905372655821),(1513,783720904639373450),(1514,19647258430258388293517350),(1515,15167774855),(1516,8892199941622528737425),(1517,96718677547955175890878481),(1518,37783211944482009621430304),(1519,136905372745894),(1520,9187523508080016277678),(1521,981851245260775511),(1522,1819479540909793286),(1523,1679558),(1524,15168250022),(1525,8412728726838350250144),(1526,118761685434503),(1527,139104395927753),(1528,1139544311555645621),(1529,8929215044004330766538),(1530,1026942225639629000),(1531,1139543212178481356),(1532,12987070831177165439005),(1533,160949132097932079029763121166),(1534,1414224295265525810),(1535,16980582641),(1536,132506319167658),(1537,136903627710614),(1538,26296202859679909463449614),(1539,132506722263243),(1540,16175136973),(1542,9187564044325960188108),(1543,1121521666105204940),(1545,118761685704839),(1546,711622073411887134),(1547,76171514204273961640632536),(1548,76171514204273961640591561),(1549,11806479192865622130720),(1550,8929034874177625145458),(1551,11806479192865622065184),(1552,1121528813534773422),(1553,1139540462862344349),(1554,1139547609687875765),(1555,1121528813937426601),(1556,8412553066109837049914),(1557,1139540462862180509),(1558,139102986281117),(1559,136903694672041),(1560,1139547611097399465),(1561,16980516969),(1562,810742502202261534),(1563,864790096045736000),(1564,16309076134),(1565,16712081613),(1566,16309354662),(1567,995415378779332754),(1568,139103388934314),(1569,960671696029296940649682370594),(1570,9187523508080217604270),(1571,139103388950701),(1572,75264524164654729448087584),(1573,1117012560865607769),(1574,10551785325735635533849),(1575,1139544862318100653),(1576,8264979100320718872634),(1577,614471),(1578,1761485),(1579,15571108055),(1580,139104396050608),(1581,783706609243250734),(1582,8929205985121787617370),(1584,1085497817626738888),(1585,921139219441970303187357958226),(1586,132506319184045),(1587,8412701696994047139994),(1588,990463861641951598581708914770),(1590,12619041168280206852168),(1591,711635268088307742),(1592,133605831221461),(1593,1139547610761617589),(1594,1017924578943811731),(1595,136905372410025),(1596,711622071800832030),(1597,139104932995241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185461a82b5167d 0x168c10188091802 0x110c2e2804b121a 0xd1a19ec2b70b02) (w 0xf621a3c3cf0c66 0x17741a3872f0b62 0x32415a8619186a 0x24342d182031012)) (q (w 0x110c1a185c50096 0xade19e82b70b02 0xd1e61a85dd0c99 0xd1c0e786390bcd) (w 0x186c59f83d90b62 0x17141a1833d056e 0x24342d182030886 0x12e40485810096))) (q (q (w 0x132a02fc05f027d 0x1074225413f85fa 0xe240e7838a856f 0x221427087be867b) (w 0xe2626c8924868f 0xe243e984db11a1 0x110e48e88ac8717 0x22da252c4e11131)) (q (w 0x19ba300c38b0886 0x136c467465f8ece 0xde461a472f8fa2 0x12c406437d86fa) (w 0x1d7e07087b48097 0x118c0a284550c25 0x24762db86048fef 0x15aa492c1731899)))) (q (q (q (w 0x1b4c38e495f933e 0x1e640cc88048da7 0xa5428249399272 0x176c33f4a4d8536) (w 0x2bf62ac857894c3 0x21aa3acc75910d5 0x199c2d58b318bd2 0xe4c42083b7003e)) (q (w 0x302e2a38578968f 0x1d661c98a4d0eb1 0x15ea526c17b0f79 0x7c2bd4c1194de) (w 0xa7c5984c4d8776 0x1c4207844a98bf 0x1aec4b581610a22 0x112a635c7470e7a))) (q (q (w 0x36403884c90262 0x31f6434815f02c2 0x15aa63fc0710895 0x21bc635883b9076) (w 0x219429383950ff2 0xb82635cb47189a 0x19c406582a30c42 0x1bbc4d18147066e)) (q (w 0x257a065c35f0d5e 0x32c35a873f18fa 0x152c2a487db10e2 0xedc4348c6b10c6) (w 0x1d641c7885b0766 0x219429383950ff2 0xbea170cb47189a 0x133c5fa856b18fe))))) (q (q (q (q (w 0xe543fc886905c2 0xb8662688650a4e 0x132c37280c30815 0xf7c491844d098a) (w 0xe4c2b584cf133e 0x31344328527072a 0x11a443042fb968e 0x1c422683df0817)) (q (w 0x1d1c35d815f02c2 0xe543fc82e105f6 0x1f6c2f7854a85c3 0xb84090810d10c6) (w 0x1fe41c7885b10d2 0x31344328af5072a 0x2c0a170c3950ff2 0xbee1ca8393160e))) (q (q (w 0x2e406b8a6d00bd 0x297c17d876102b6 0x73c1ca838f10d2 0xecc3ac82e118be) (w 0x17e1c988410776 0x10f4035806705f5 0x5540ab80d707b2 0x1d641d9886900be)) (q (w 0x20ea02fc3bb05c2 0x43429e80cb0e7e 0x190c531406782f2 0x19c438867d0c72) (w 0xedc434805f0fb6 0x21bc1c7885b0766 0x21941ca87f90eb2 0x2d1c1dd82e10af2)))) (q (q (q (w 0x17a44ec886a80bf 0xecc1db806710e2 0xe3c42d83931082 0xe543fc875910de) (w 0xeec170857910ca 0x15fc4304067968e 0x1ae22683db07be 0x14403680970f7a)) (q (w 0x1f6c0aa815b0216 0x1d640e783b300ce 0x15e443283950ff2 0x17c1e683bb05c2) (w 0x1b62f7886280cf 0x23cc39e856b0a5a 0x17c035807102c2 0xecc16f867d10e2))) (q (q (w 0x5fc5a3886f09d6 0x219403387590f7a 0x1fe41dd82e10af2 0x4840364067872a) (w 0xe3c42d805f00ce 0xf6202fc3950ff2 0x29343fc40678c86 0x11e279804680d7)) (q (w 0x1ce2036c19d0af1 0x31c28b40978982 0x17e1c8805e8173 0x172a0adc08718b5) (w 0xe2422142df9272 0x34e1b780d285c3 0x306217dc00d0eed 0x6cc5da436f87a2)))))) (q (q (q (q (q (w 0xe262c786148367 0x2aba221c3c308d9 0xf0438c446989b6 0x145e56a82fe88db) (w 0xd022e5c1971261 0x1a6c03e43418a9a 0x21fc614407d8d12 0x2cfc326861a8c2b)) (q (w 0x1c6620e88fe8d37 0x1ce62c6858f0bfd 0x112c1ed840f1399 0x1d860c587de8eb3) (w 0x1dde2ce8be90b75 0xc7e35e86eb063d 0x2f1403082370445 0xb7433146eb9372))) (q (q (w 0x23c045873a85bb 0x24c60ca87b49077 0x24e62e283430bcd 0x1c005800d001d) (w 0x514456400f91be 0x188c45c495f9176 0x16fc2ff4a4d916a 0x29b6231860c94c7)) (q (w 0x313a557c4e10f69 0x29ba323c5e30c8e 0x14dc5b34ad58ab2 0xc407d4af5821e) (w 0x2c00681ba9607 0x6d25a3c58b000e 0x128c3254bb5801a 0x23a431188e48947)))) (q (q (q (w 0x3066311886e8c97 0x13f2614c84310c1 0x4cc29044fd811e 0x316e27a80fa989b) (w 0x1324266840114cd 0x317e270814494cf 0x1992525c3db1495 0x183a635c63d094e)) (q (w 0x1d9c5714c7d8ed2 0x320615382ea8ecf 0x2d1a32fc65f0c1d 0x1fd633187f5064e) (w 0x320e1908325168d 0x16ac6228be114ed 0x2c00687b897c3 0x1ee63e680070f9a))) (q (q (w 0x42c22d8b850675 0x6da5c2c5210a36 0x17fa622c00d000e 0x247233bc6630cee) (w 0x27241ec4c858536 0x31ac1ec49c98c7a 0x272433d867d0bc2 0x193c4ef86050b6a)) (q (w 0x19ec2fd86628b6b 0x31ae08687e49393 0x16d2643c161126a 0x16ac01949c99392) (w 0x1c0db8a289913 0x322e5a3800d0016 0x32144e485910c7e 0x2d722dac5b5052a))))) (q (q (q (q (w 0x277c64549c98726 0x16d41bd837f0c9e 0x2d763b586b693bf 0x31aa642c6310cc5) (w 0x16dc33b4c6b8242 0x16d62da89df0536 0x2d1c191824b1911 0x27242da83270652)) (q (w 0xc8e2da8329064e 0x16d42ff865d189d 0x1754191837f052a 0x1f1423e88608647) (w 0x3b406e87c48b6b 0x34003882c8bff 0x4843eb465d8016 0x37c43b4677822e))) (q (q (w 0x102a4e4c7bf0ff6 0x5fc3d4440b8bfe 0x232c32e49df82f6 0x30760068c1c8cbb) (w 0x2492627c0ed05d9 0x2d2c2644c8b821a 0x310610c8c40991b 0xeb2647c17d0f91)) (q (w 0x852648c30902fa 0x324e19a83370092 0xbb264acc8f111d 0x1bbc349833904aa) (w 0x134a64bc6b50d6e 0x275a269c03312ee 0x2e5264cc27900ee 0x29dc2244b9588c6)))) (q (q (q (w 0x199c2fe85bd0bae 0x72c32085ab1912 0x253c3224c9b85b6 0x25dc2c98be6993b) (w 0x32742ea8a4107b2 0xe4464d46458c8a 0xe442694c9f8726 0x72c64f86450b02)) (q (w 0x142c33844d38726 0x1da44d183370c22 0x1b7c3ba450b8dde 0x18ae16382ad0c56) (w 0x1b7e2c8858d0cc1 0xaf24b4c9691281 0x11942884c9f8012 0x21842058b7688cb))) (q (q (w 0x91c121809e9943 0x48403b8160848f 0x69460f888a9947 0x18142bd827302e2) (w 0x329622484030802 0x1be440088f31269 0x151c652819b1156 0x15ec0b8844b00e2)) (q (w 0x222a652c4490802 0x1e443808c1f0776 0x32943f1835f0ce6 0x149c1398bbf0b9e) (w 0x10042bd81710ae6 0x11241ec84030c0a 0x1dc4004ca59162 0x32a63808bac994f))))))) (q (q (q (q (q (q (w 0x2d12655c41d1155 0x14e43874b4586c2 0x79c21b45398a76 0x10de50b83b083cf) (w 0x7464981bd03b9 0x1b8464082a71746 0x740ee4cad922e 0x32c62058800995f)) (q (w 0x32ce18783050d21 0x1cb2095c12b12b5 0x5f43e24cb5881e 0x32e60e582bc996f) (w 0x32ee1ba8371104d 0x2c8645a8a4d1641 0x26e24f4c08313d1 0x24843f14cbd842e))) (q (q (w 0x149c296853d1156 0x330620e804e997f 0xca661c1cf0d35 0x27b419a4cc583fa) (w 0x107458349ed8c1e 0x14ec4f780b6998f 0x1be427184e70a5a 0x2de1d685a713ee)) (q (w 0x332603f841f0895 0x332e37c8c910f89 0x4743414ccd922e 0x33462d58662999f) (w 0x22d41538ccd0669 0x334e2c0861a999b 0x1604544c1df1511 0x174e35f85d299ab)))) (q (q (q (w 0x16743bb83890c05 0x18ec2c0826904be 0x1a6a12fc1cb0c6a 0x97c413858119aa) (w 0x333466982170cd2 0x2004445835710c2 0x271c302425f841e 0x97c43b46bf9166)) (q (w 0x22ac0908ac484bf 0x2502666c40f083a 0x1e44380860504e6 0x2cfc31083890cde) (w 0x26e42c085cf0c36 0x330c49c4cd386ae 0x19a44cd8cd30b02 0x105c2e44cc39116))) (q (q (w 0x209a66cc5d719af 0x149c4fb4cdb8bb2 0x2cfc3c583d899bb 0x22c466185810686) (w 0x1b2c3688cac9987 0x7407180490d1a 0xba46408335066e 0x332c15386e1122e)) (q (w 0x22d41ab8825113a 0x175c20c85c8995b 0x222c5088cac9997 0x92c661880110c2) (w 0x330e2e786ec995b 0x337e26785270ae5 0x19a452685a713ee 0x97c6564ce1916a))))) (q (q (q (q (w 0x2cfc242425f90ee 0xe8412f4cad8c3e 0x338e4b8816484bf 0xe4c12f4ce58672) (w 0xc2451c8c9084bf 0xa8c43087c50816 0x21dc445835704be 0x3a4341425f9002)) (q (w 0x33a6107827099cf 0xb9c19a807103ae 0x23cc370891702c6 0xe8412f4ceb8df2) (w 0x5c1fc8a0084bf 0x10c401f849d014e 0x57c2b5856d0ce2 0x1e240a4814702c2))) (q (q (w 0x245c35886950e86 0x43429e83370de6 0xe4c12f401786be 0x51e0fe8c3c807f) (w 0xe14413425f8412 0x16bc62c44318706 0x31662f186028d63 0x2fa265ec5dd1979)) (q (w 0x10c2676c1df0b02 0x22da677c8b904be 0x19f431086310dea 0x23f4455855119de) (w 0x1be437e88f3120a 0xc2445c88ad0762 0x1c46744cef84e6 0x245c47981610672)))) (q (q (q (w 0x33b453083d899d3 0x19f431b8639104e 0x7dc32a46379162 0x131c4134ced8ef2) (w 0x1644ad44c78862 0x25f420f847707b2 0x16645885210a3e 0x156c106825f098d)) (q (w 0x218440088b919de 0x97e65e8636841b 0x22ac038892100b1 0x33a447e81630216) (w 0x32440ef86f911e6 0x21dc12f834f0862 0x1f1401f88b910c2 0x2004205820d0816))) (q (q (w 0x16643b803f0f8a 0x15ac22d89510c01 0x23cc4de873d0a1e 0x22b409088fd0d6a) (w 0x149c2a8855b1156 0x222c43b840b00b2 0x16601f88b91002 0x2492106c52f0f09)) (q (w 0x3242218c10d11e6 0x1f141aa84310df2 0x16444588010fc6 0x18ba02cc86110ee) (w 0x1d440ea44318922 0xa9c02c88b4898f 0x16643088770546 0x102c1398a390751)))))) (q (q (q (q (q (w 0x21843e283091002 0xc246758c908753 0xea43e288610816 0x1d8c64543a99002) (w 0x97c45c462f821a 0x16444583a9069e 0x328212fc877007e 0x1884308845b16ea)) (q (w 0x1da447e88ab0cfa 0x320437386e30d2a 0xea41a7825f116a 0x21dc3e2840b0612) (w 0x222c01f88b910c2 0x280212fc0591002 0x3a4022848d084e 0x143c2b5856d01c6))) (q (q (w 0x57c0b0833b0e5a 0x23cc48b896b0e86 0x11609086f90dfe 0x15ac1a9848d03dd) (w 0xec4213850f05ce 0x1a4c39e8c910626 0x23cc0228967137a 0x23f455886b50d6e)) (q (w 0x22ac1f788ad0242 0x22742a88b9d0ab6 0x149c41288b1115e 0xd5431740458612) (w 0x1f1420580450fc6 0x218443b805904be 0x2004445803f1172 0xfe4458801196e)))) (q (q (q (w 0xfa022c6310cf9 0x245c51e403f8742 0xdfc41340598df2 0xfe1c9803e83df) (w 0x33443108cc30cdd 0xfc1d1425f9166 0x75429d870485cf 0x2dc4fb84e709c6)) (q (w 0x32fc4ad40b78b4e 0x173c4b48b69176e 0x21dc1ab85810dd6 0x293405b43a984e6) (w 0x22e4457889d116a 0x14b438d8672816f 0x2b2c1e3448d86ae 0x22aa317c41d09c7))) (q (q (w 0x16041d4862f091a 0xeb437d89a3016e 0x22b442485e91166 0x27fc43b88b906ae) (w 0xb9c45b899b115a 0x2f8205bc03f1116 0xea62c0890d12ee 0x14f445586c30fc5)) (q (w 0x2d82246c5270a5a 0x17a4459848d13fe 0x22b405b83571092 0x222c45c803f10ee) (w 0x31c457640b785ce 0x12362c0897716a2 0x15e426785270d09 0x293467081710af6))))) (q (q (q (q (w 0x22e444588b71336 0x1a1660b85728c6f 0x18dc4e3870589f2 0x17a44598b69091a) (w 0xf6231bc8491162 0x1c6e30189e1087e 0xd5c1738637016d 0x21dc45c803f1116)) (q (w 0x186c269869a816f 0xba2173c581167e 0xb9c45a44d39362 0x134c31bc2a3054e) (w 0x17a445988611162 0x18de31b8aa68ec7 0x218445881710816 0x1a3c29c86729243))) (q (q (w 0x139c07185cf007a 0x19641758bc5078e 0x24143498789199a 0x1bcc378891715d6) (w 0x167415185a5066a 0x22bc44e858105ce 0x21dc43088251162 0x17a445988b9016e)) (q (w 0x1a3e45b803f1092 0x1bc42ce89051409 0xa9c4f683350afa 0x218434788b5149a) (w 0x1a3e45b88ad10ee 0x1a3a273c4e7134d 0x21843b181d703b6 0xfc42480b710ee)))) (q (q (q (w 0x22ac35d89348d1f 0x1d8e666841d0e6a 0xa8c66689f905d1 0x22e445882e710ae) (w 0x42c22d8a48924b 0x28f430888ab12b7 0x1b8c37787690a16 0x22d452682a71746)) (q (w 0x95445b88b9124a 0x21dc430868f041e 0x17a445988ad016e 0x2184519803f1092) (w 0x18da285c8b71002 0x102c3d2831100ee 0x22c40b881a10f8a 0x22dc2f488b310c2))) (q (q (w 0x18de36a825a8343 0x1f14205817f154d 0xa8c456880110c2 0x91c02982228d1f) (w 0x249414f809f0c06 0x1c403b82590f4a 0x218445882e70d1e 0x6842f488b3115a)) (q (w 0x22e4285835f0fc6 0xfc42480b71002 0x139c32a405390ee 0x2c844f787790cae) (w 0x1a443a8875703aa 0xd641ae8825115e 0x2aca123ca4d1172 0x1de43d28655053e)))))))) (q (q (q (q (q (q (q (w 0xba431b86e100ee 0x2934153824703b2 0x218443b8053116a 0x22cc4568801016e) (w 0x22dc01f88490bd2 0x17ec01940538a16 0x58a273c5810dd6 0x1b5c35d825b05ca)) (q (w 0x60c2738b210ede 0xa6c0ea87a500ee 0x32cc1de8751053e 0x209445780530602) (w 0x17a445988ad10c2 0x6841ae834f116e 0x22e4285835f0fc6 0xfc42480b71002))) (q (q (w 0xa7c3d2405390ee 0x1d8c1808183077a 0x96e45c8857124a 0x2c8407180e916a5) (w 0x1b8c34a876902ca 0xb96412889d0dce 0x38c074830f1405 0x22d417282ef1746)) (q (w 0x84c199832f04b6 0x14c107825704aa 0xd741ac87e30342 0x2274285834f06be) (w 0x218443b8825115e 0x22b440080b71172 0xfc42485e91166 0x24844594053916e)))) (q (q (q (w 0x333463a41a18bd2 0x1b9c1de8aeb1286 0xa8c26982e9069e 0x218445881a105ce) (w 0x22b405b88771172 0x21242c085e91166 0x22dc4308a33007e 0x1b8467682468343)) (q (w 0x9441278ba309a6 0x28cc45a82a7149a 0x93c12982510342 0x218445b805304e6) (w 0x2124456880110ee 0x25143e24053807e 0xcd412c86f30d2a 0x1b6a0d0c2a709a6))) (q (q (w 0xc0466886671936 0x22c41d488b50342 0x17a445989c710c2 0x18845dd41a19092) (w 0x1a4466887690ea2 0x251418683010d6a 0xd741ac87c50b6a 0x1e940c1884900ee)) (q (w 0x22d415388ad1782 0x22e443088b10752 0x1fd2123c8af104a 0x17642be865f0c42) (w 0x83c2e485cd0b9e 0x60c3b182470342 0xa9c5e087a500ee 0x14c4e383a9116a))))) (q (q (q (q (w 0x21dc45885e91166 0x2dc01f884910c2 0x14e45c88ad1002 0x68618781d905d1) (w 0x1232123c119199d 0x2cf212dc5810696 0x173c2b985fd099e 0x1e24571866f0a4e)) (q (w 0xcd43788917120a 0x301c563859e85cf 0x329414f85ad07c2 0x15e42ac871b0a06) (w 0x1f8c0d28b2f0af6 0x17a445988b91162 0xc3c0d9430d9092 0x38c0748b21060a))) (q (q (w 0xb944d9876b1746 0x95410982110de2 0x4341738a3d04ae 0x22dc526830d06be) (w 0x17a445988011172 0x3a645a82a71092 0x10141db84f90ccd 0x22cc12d80e9138e)) (q (w 0x212443088b10bd2 0x38e0718ce681d3 0xfc43b80e900a5 0x29d42bd4053816e) (w 0x6ce2bc80e98ab2 0x1a2c109c70303a9 0x2dc1ca805284b7 0x1754375860280a7)))) (q (q (q (w 0x21242f488b3016f 0x134a172c053007e 0x22d41538bd5049e 0x2124430887705ca) (w 0x252c1d542e7807e 0x22d4153825104aa 0x218443b82e705ca 0x222c4cd803f1092)) (q (w 0x17a45ff88b285cf 0x183c2188612860b 0x1a44381877503aa 0xc14424430d8d16) (w 0xcbe029803f061f 0xb9a199c58105a9 0x16b464e42e7865e 0x19fc33d855d173a))) (q (q (w 0x22c42f488b30baa 0x14c01f884905ca 0xb9c1aa87e3069e 0x2124182888b10ee) (w 0x7ba173c053007e 0x12b432241ef86f6 0x13bc0f7867f0cf6 0x17a417288b30baa)) (q (w 0x14c01f88491162 0x1c415b41ef85ce 0xcbe2a4867c85cb 0xfc218c5e91091) (w 0x14c0f783231166 0x1e4346403f85ce 0x32415e405380f6 0xb9e2ea860283df)))))) (q (q (q (q (q (w 0x1236139827b1166 0x1c6a269c5e91165 0xe7401f44e7894e 0x160466684e28a17) (w 0x6141d686f912d6 0x142c456887706ae 0xe7c01f44e39172 0x138c31bc8010b6b)) (q (w 0x18040cb85a689c7 0x22d445b88ad0f8a 0x21dc45c835709c6 0x209a271c8b7142e) (w 0x1722322c321064a 0x303232fc2370486 0x179630186050bca 0x1a3e14e8297104d))) (q (q (w 0xce419a80b31279 0x1b5e034809e8dab 0x1bae01f839d1091 0x1f8c0ab85271891) (w 0x1dc0b0810b021a 0x8fc12087a50356 0x138c01f8645052e 0x1be447988010dd6)) (q (w 0x22e41ab8273075e 0x268c12f888b10ee 0xd5c13983af0df6 0x222c27188771172) (w 0x222c27186bf1166 0x112a0abc6eb0bd2 0x16d40ab41ab810a 0x55e456888b13fe)))) (q (q (q (w 0x97e413823f0c8d 0x1442271c581179d 0x245c4b583390e2a 0x1f8c1aa83af0df2) (w 0x15245ce88ab150e 0x9cc52085271162 0x276417385d51116 0x253a2dac15710ee)) (q (w 0x2dc12f86458b5e 0x1bac2da82e70496 0x2de37584d302ae 0x200212fc5ad0c09) (w 0x10042d045b5873e 0x1bac18280b68e2b 0x29045cf40b782ae 0x22b44ff80b682af))) (q (q (w 0x285c67040b79116 0x334c18a82ac860b 0x14c10782a30dba 0x24d419c8337015e) (w 0x18241ab812111fa 0x15ca029c91711e6 0x1f8c1ec854710a6 0x584085810d1522)) (q (w 0x14c455846b05ca 0x2094458889d11e6 0x2dc44582e310ee 0xfc1cf88010b02) (w 0x31c4630860280a7 0x1be460f827304be 0x222c43b88b100a6 0x22dc2698581016e))))) (q (q (q (q (w 0xc12029c8b90dd6 0x22e405b805306ae 0x14e45b888b10ee 0x16ac27c82f50d09) (w 0x142c02980b71162 0x14e285884909a6 0x134a057c27b0d7d 0x1cb4293857317ee)) (q (w 0x1c45d2844b081e 0x25ac47988b1126a 0x123421b86f90b6a 0x22dc02980b7007e) (w 0x21dc28588491116 0x15cc5e28baa855b 0x17a445985d5083a 0xab445580b70a8a))) (q (q (w 0x2de029850b1092 0x2dc029839d061d 0x29d42bb4053807e 0x14c65b8636816f) (w 0x2a6465140539116 0xe4402942ad8a5a 0x188c3f84053807e 0xc2c3ed43058fda)) (q (w 0xc5658782ae861f 0x10de477852d1189 0x1de41d6866b0cad 0x134e13c8a26891b) (w 0x1812285c4630c21 0x1ab409345b58b5e 0x10bc33941278d12 0x10be1818aa30e1a)))) (q (q (q (w 0x12f231bc8f502c1 0xc52344c3bf0786 0xec218ac1b10166 0x2bfa140c3070502) (w 0x19c2356c0ed132e 0x1dc4a946718a5a 0x177e2ef85c88d7f 0x1b76122823f1725)) (q (w 0x2e4235fc2790d7d 0x43c54d46eb88c6 0x1d8e2d985a08e37 0x1dd62db829d0c09) (w 0x213e50d884f0f79 0x248650d8a4f0f81 0x1d7e259840b0ebd 0xea2492c2191801))) (q (q (w 0x2c62243a98b56 0x250e2ed8cd6927b 0x252e59c852f1531 0xf724cbcb3b0b85) (w 0xf6c10043dd8e26 0x1c6e297871a8e27 0x30724d8c9db11b5 0xc2c3ce49db91b6)) (q (w 0xeb413c89ed8f5e 0x149c54149f9875e 0x281621185c893ff 0x23a2203c4071021) (w 0x230250bc7eb06ca 0xcea513c7eb021e 0xeba519c2ef04aa 0x1bbc37c8339049e))))))) (q (q (q (q (q (q (w 0x28b251cc6b511e6 0x28e449a825304ae 0x194a516c3570242 0x2252527c5890b0a) (w 0x16ac3334a839866 0x22ac0768862950f 0x2a6e4c18c4e9533 0xec236bc2970dad)) (q (w 0x2a8e0c28a9b9536 0x259635b825112c9 0xbea095c12f0255 0x48442d412f85ae) (w 0x2ace14e85b485af 0x1a410c85d90491 0xc2c26c865880d3 0xc3e18787ee8493))) (q (q (w 0x2c003800d0e91 0xa9c2318612958f 0x48c092868c9597 0xf642ed89968247) (w 0x265e0bc87de824b 0x824576c2371279 0xbec0068cac8413 0xdfc1bd8b46961f)) (q (w 0x5e40c1879686ff 0x2cee17d8cac9643 0x2cf644389351021 0x63e590818f0f31) (w 0x2ab2590c1791575 0x5d43f34b758b1e 0x1bbc3498a3282eb 0x252a5c8c6b50d6e)))) (q (q (q (w 0x60c156494b82f2 0x1f3c0cb8894855b 0x6140bf87c0973f 0x2f860c28c7897ab) (w 0x2cee0068b471675 0x3400580071055 0x5fc0bc87b29057 0x17542774a0f941e)) (q (w 0x2b1e46b8ac689df 0x300646281211109 0x2212415c8bf1055 0x8f45e24c0789d6) (w 0x301c3df4c0d90ae 0x23bc29e87ee980f 0x24c60c18930983b 0x24c43cc817f0f29))) (q (q (w 0x1f3c0c587ea9263 0x30ce32084fe8317 0x26d2622c41d078d 0x17545564c6185f6) (w 0x2cf659e88c698eb 0x31e64438121118d 0x1dc3d381210f3d 0x6ea64dc16302be)) (q (w 0x166a64ec0f301ee 0xf9c2654ca18b1a 0x2c0038bb49947 0x132428384cc976b) (w 0x314662888788a0f 0x21e2652c29b0b69 0xc7a65ec7dd021e 0x6dc2e64cbf83f2))))) (q (q (q (q (w 0x1f3c26d88b29987 0x1efc26d8876999b 0x20ee048883a999f 0x1a23afc2e30ebd) (w 0x73c3234069852e 0x2e2e2c38b8a8c8f 0x1afa2c3c5870ba5 0x60464c45d38302)) (q (w 0x5e0bc80168d7f 0x5aa2f2c1d10bc9 0xdcc034416b949e 0xdce1ab896880d3) (w 0x1792273c73909cd 0x5e438d45e5852e 0x125e0c884968e37 0x2bc239cc23d1279))) (q (q (w 0x8b419a4969822e 0x15ec597850295e3 0x1e9c0bd87c68a07 0x5ec3cb4c999006) (w 0x2afe55f87b499a7 0x335e40581730fd5 0x334e55f817319a5 0x21ea670c6891139)) (q (w 0x1f4243bc87709b2 0x14dc1824ce789c2 0x19bc62e86730cde 0x31760278744860b) (w 0x63c3d481751009 0x234c26c88b882eb 0x335e66b87ce831f 0x112a674c1730fcd)))) (q (q (q (w 0x1ad2130c5c904c2 0x43419b4ceb8196 0x139a677c35f19db 0x15ec678c579053e) (w 0x1f5c0c3879899e7 0x288a55fccd3157e 0x149c48f4cd380e2 0x13644664cf588b6)) (q (w 0x221267bc8e71166 0x31ac4014cf990ee 0x60c5464cfb8cee 0x33fe06f87ce99fb) (w 0x1ff2680c1b71271 0x1e82681cbd517c2 0x65c3df4195832a 0x29643384d0590e6))) (q (q (w 0x1fc48d4a598a5a 0x116c2938b269a0f 0x1f02593c5250a42 0x265c3fe4d09832a) (w 0x1c044828972932f 0x2d624b9c7470e82 0x25cc2b785f90bea 0x6440c287d692e7)) (q (w 0x154428f4997932e 0x2c5e0308b1696b3 0x2c62685c31b0f8d 0x8e43234b198842) (w 0x1a6a686cc751452 0x6dc0e381b91452 0x103c2244d0f8376 0x344e18d8a7e9a23)))))) (q (q (q (q (q (w 0x2f7268ac39d0001 0x345e1ab8bdd8c46 0x2f7268ccbbf0891 0xe840004d1b86be) (w 0x347e16c83869a3b 0x31e06280c70c3d 0x34860cc81970f29 0x88a691c3eb1445)) (q (w 0x349630185c90cbe 0x145b2848914e1 0x162c0e88b748913 0x168410582fe94e3) (w 0x6a2105cb6f0c2e 0x120430f41a994f6 0x4ec57946178572 0x11d45294af38012))) (q (q (w 0x10ec5f9447594ae 0x163c2fe443b87a6 0x32845544a538b1a 0x246e044891a94af) (w 0xd2459681bb16dd 0x108c28d434987ce 0x27d64fa866e9553 0x29ba579c41f15e5)) (q (w 0x21342b94b65882e 0x1d7e3af8cb096eb 0x248c4bc84210691 0x98c01281ea9943) (w 0x18142d0840d13ba 0x245464040258b5a 0x349e0c687949963 0x1e5a694c1890f99)))) (q (q (q (w 0x1eca3cbc1890326 0x7146804d279a4e 0x6d40e187769a03 0x70e5b481bb16d2) (w 0x11ba680c1bb1a01 0x904037446f826e 0xada037c09d0142 0x16f4224424182d2)) (q (w 0x34b604487489a57 0x1f3a697c3a10065 0xe6c4404d318622 0x2d4e1e28b529a67) (w 0x21723cbc7971a4d 0x48428749219242 0x34d647e8a9f1a4f 0x24c43e489df1009))) (q (q (w 0x200c0c2888c93bf 0x34e60bf87ce9a6f 0x34ee401817f0f8d 0x1f7c3e081730ff9) (w 0x34fe0be87b29a7b 0x119608b835f08c9 0x15ea6a0c3111429 0x37447b4d438336)) (q (w 0x18d417848f79922 0x1f240c987a89a8b 0x34dc45d4d219a42 0xa7414b882a9a6f) (w 0x35261c980009a8f 0x10e621c865f0f19 0x1e523c6c5b7135d 0x352e0c089af82fa))))) (q (q (q (q (w 0x15ea6a6c3ef0aa9 0x3041794d4f834a 0x110622080a285e7 0x34fa6a8c1a50365) (w 0x16340194d3f82ee 0x20126a9c58b039a 0x265c44787e702ee 0x2d3c060861e932f)) (q (w 0x323c4024d558992 0x57a647cd03111e 0xa4412f49899312 0xd545b88aba9a07) (w 0x3484684888e9aaf 0x24b649688949a13 0x1f5a6acc84f0761 0x34f469f87b50312))) (q (q (w 0x3416682887a9a7b 0x1f3a0efc1df0ec5 0x5fc3df476381ba 0x32a61848ca89ab7) (w 0x1fa26aec19d0af5 0x2d1c6304d299a52 0xcdc5048ae298c3 0x1c40eb82709413)) (q (w 0xec40b182ed04e6 0x357e38086bb0dd2 0x17c26b0c3951019 0x16dc194874b0b6e) (w 0x1fe2194c3230396 0x12e2205c40b0ebe 0x14dc23245f195ae 0x1e1c31a8b0e88cb)))) (q (q (q (w 0x176432f86028e97 0x263e4c784bc8ebf 0x1e12587c3bb0af5 0x329c3d24d6392de) (w 0x35961388000994f 0x128a6b3c3a11019 0x128e1788a8705b6 0x225a195c2db0655)) (q (w 0x25842b74d69872a 0x24d447a8c1a9ad7 0x43431b8b629adb 0x35be03f844c8c6f) (w 0x1f426b8c72f1169 0x4340b04d7389d6 0xc00480fa9aeb 0x35e60cb87d09aef))) (q (q (w 0x2d624780b51401 0x123e24d80a91401 0xbc2500c47f1585 0x90c2024d7b8c7a) (w 0x35ac4f542438dda 0x40c054815e9ad7 0x35e46b440a981b6 0x35a62f4885481b7)) (q (w 0x36c406817f0fa1 0x35e61ed84ba81b7 0x15e20a7c14f0139 0xe4c6b44d7d89ce) (w 0x33c46c0c8e51aff 0x36c4678171034e 0x1eb40bd8d6099e3 0x15e2678c7d119e2))))))))) (q (q (q (q (q (q (q (q (w 0x10045694d618ab6 0x236c2aa8d839aba 0x5f440680db119e 0x6243f681930f5a) (w 0x361667888970fa2 0x1b26c3c5e911c9 0x233c0be880d1b0a 0x1f440c987ad01b6)) (q (w 0x361a06dccf1112e 0x33c646d83d317ee 0x133c2b38ca11ae1 0x361665088b49ae3) (w 0x1e2c0ff805507b1 0x2eb202ac5b30b3a 0xf6c07084bb0d72 0xc9444b85a110da))) (q (q (w 0x198c3fa830103fe 0x233c26785b300aa 0x303c45a87d114ea 0x32a443646b991b6) (w 0x21542b5839d0e8e 0x1fb467881970a5e 0x276c1bd8383112e 0x279c461834f0d72)) (q (w 0x12a425385eb0cfa 0x29d41ec88cf0fa2 0x13fa35cc8db099e 0x19e44bd87f592f2) (w 0x2f4a654c8db0c7e 0x252c406891b14d2 0x230c4bc87ed116a 0x236c2678549173a)))) (q (q (q (w 0x25fa534c943079a 0x21540c8852f04f6 0xddc4d688970fda 0xe1a1b6c34f06da) (w 0x6144c843779afe 0x22d46b3812101da 0x35a40ef83db07ce 0x18fc1c089db112e)) (q (w 0x11224bfc6790cfe 0xdda4d6c6b90802 0x176c33f897f1952 0x220c4d683cd07a6) (w 0xdde46189e7099e 0x26b21b6c36d0cfd 0x172410c836d14d2 0x26b21b6c86d099e))) (q (q (w 0x31ec472497f8bb6 0x31cc1b6821913b6 0x1fd21b6c97f0b92 0xddc4d684a7079a) (w 0x23942b3850906da 0x1d121b6c86d17fe 0x2ec41118377811e 0x1744f3804f17e6)) (q (w 0x25f41a0854d133a 0x17ac46d83cd1286 0x17421586b880bb 0x11341378d6880bb) (w 0x2ffc472840116da 0x15ac4b685108683 0x220c3f6852f022e 0x1544ed8c250706))))) (q (q (q (q (w 0x2a1433e85dd0b7a 0xd045fa83d90952 0x36c26789ad081e 0xd0646d8a75119e) (w 0x35a202ec41d00b9 0xdb45ff88e5073a 0x1744618341082e 0xed40a8838686db)) (q (w 0x15e422289e7067e 0xdb4467897b14c2 0x105c2ed89431952 0x230c1a083cd07a6) (w 0x1f4202ec8db00ba 0x14b4286415181ba 0xd060a2888c867f 0x1f021b6c0df0f81))) (q (q (w 0x12943e043b582f6 0x188c4ca8a7e888b 0x268425d44a598be 0x1fd63118a7e8d73) (w 0x1ab24b6c98f02c9 0x1ab24bec2a7021a 0x261c25d497f854e 0x26862318512932b)) (q (w 0x18fc33282d90cf9 0x115622a84bc935b 0x144a534c0cd101d 0x13e41784a85953e) (w 0xf6c2554a9f8b56 0x2ec60e586da8957 0x1ab25e9c2a71101 0x14fa612c2a70242)))) (q (q (q (w 0x2ce229fc4df0e12 0x1132384c10f150a 0x38442e4c738136 0x8b419c4c7b8f82) (w 0x213c490422d846a 0x2486293850c846b 0x1c92383c5570e0d 0xa9c2f84c7d98fa)) (q (w 0x32a61ce886a8be3 0x33c62ad81a30aed 0x15da6b3c2a705dd 0x25ea6bfc55b0336) (w 0x36262b986751482 0x30aa089c5e30225 0x2a1449a4c2b8bc6 0x1e2c4174d8b8242))) (q (q (w 0x3400580070bc2 0x18fc12186ed168e 0xbc46bd8c310b22 0x20be231850e800f) (w 0x2d0606e817d1681 0x85247bc17d11ed 0x10a410ac4130da6 0x349c2898229009a)) (q (w 0x1a5c575833b066e 0x484309876f0eda 0x8a60be8a9c809b 0x27ac209c3990001) (w 0x1a3c66d86028da7 0x329c0b04c319566 0xe6c4004ca79002 0xe3c0294cb7996e)))))) (q (q (q (q (q (w 0x336c65b888a99b7 0x14b42b54cb780a6 0xb7616c82dc99b7 0xec26bdc5930cc1) (w 0x2ba508ccb71422 0xcac33340af84e6 0xe3c01f432b8cc2 0x363e22c856c9b1b)) (q (w 0x10c26c8c52f0a21 0x1d4a218c03f0732 0xe6401f41f783ee 0xdd432288268ea7) (w 0xdd62ea867b06e2 0x242613985a51211 0x180c2fe88b71336 0x222c1ba86210dda))) (q (q (w 0x175401f8cb7071e 0x17f21bac4311166 0x329a484c6031212 0x29344fa4ca78216) (w 0x364e45c8cb70616 0x1e4438080af075d 0x4cc2914d95996e 0x14b427f88ab093e)) (q (w 0xbc4456820513c2 0x149c3108a9f19a2 0x22dc6ca86730cde 0x1764413838d1b26) (w 0x22e445885cf0b7a 0x2a1a099c34f1116 0x27cc102ccd10db6 0x22dc5c986dd0d1e)))) (q (q (q (w 0xc2c5268908871b 0x212465b8133071a 0xf404941339116 0x1afc071844b160e) (w 0x2004345868f0f4a 0xd841cd81ed0b6a 0x17646c9882706c6 0x293448485cf0b7a)) (q (w 0x227441288af0616 0x222c45c8849196e 0x22cc3a983751b1a 0xf601f88610862) (w 0xfc1a6839b194d 0xd863a98849196e 0x8642df89f31725 0x27bc30782a306c2))) (q (q (w 0x1e9436986f911e6 0x222c2be88b5196e 0x21843a98d8d0266 0xf445b8205007e) (w 0x30c421888b306ea 0xda099c4311166 0x336c2b588ab0a4e 0x1e9436986ff0e86)) (q (w 0xbc445684cf1862 0xc040998621153e 0x32dc01e88b7040a 0xfc21888b31162) (w 0x363444583751172 0xf62c98448806f 0x149c267857305c1 0x268c482866d0cae))))) (q (q (q (q (w 0x9cc1d886fb0dfa 0x173c2de803d0c0a 0x22dc4cd8a4d1212 0x22e421888b3196e) (w 0xf66c6888b06ea 0xd343f18b070255 0x183c33782a306ca 0x1be437d89ef1346)) (q (w 0x4ce50888608257 0x42c400866b11ed 0x1f141a6839b0ad6 0xbc445682d3099e) (w 0x1d0c3108a9f19a2 0x16f409986ff0256 0x32dc37685cf0b7e 0x15f445a88b110c2))) (q (q (w 0x222c1ba88b9007e 0xf42d582dd1b1a 0x2bc01b84311166 0x21246c6888b007a) (w 0x31343f140378ea6 0x149c296853d1156 0xf42968caa807b 0x149c2678573115a)) (q (w 0x268c482866d0cae 0x266c1d886fb0dfa 0x32dc01f88b7149a 0x2ca201ec88b1172) (w 0x363401e8c8900aa 0x173c1398977129e 0x22cc45885fd0c0a 0xde01b87530862)))) (q (q (q (w 0x18845268cbb0cf5 0x102a02accb71212 0xf412882ed0736 0x293432a87830dd2) (w 0x266c02a85cf0baa 0x2124430803f1116 0x22dc2d785a50ea6 0x10c445980370b56)) (q (w 0x2cc15740379b1a 0x944129898908fa 0x258c6ac89d50db2 0x643148314807b) (w 0xbac17686550086 0x1b84482815f02c6 0xf437c86fd11e6 0x200442487c50816))) (q (q (w 0x2094457839b0732 0xcb44308cb7113a 0xdd445c80370c12 0x222c45b85a5007e) (w 0x10c44e38d8d1336 0xdc2c08032807b 0xdc0a38753007a 0x22cc01e8605007a)) (q (w 0x19445ca40378862 0x1ba407683451902 0x1cc43b5898d0e6a 0x135c387403d88c6) (w 0x45c288403f89a2 0x2be08b8d9080ab 0x154a059c9d910e1 0xb3c501412b8c46))))))) (q (q (q (q (q (q (w 0x40c0fa8013045e 0x58c08383b10152 0x51e2008bf48267 0x202a0fac44b089a) (w 0xd3c6724205872a 0x26401180388433 0x10342d0844d03fe 0x16c41f0857b0cce)) (q (w 0x5dc3bf402389f6 0x26609983ac8073 0x1d22099c17d0f9d 0x200a117c0f301ee) (w 0xb3e10084bb1532 0xb4e442830b10e5 0xb764068add10d9 0x21b440680db15d1))) (q (q (w 0x2304090888085c3 0xd865ea888e869b 0x12ea1b1c97119dd 0xdd627080e11706) (w 0x306a1c6cbf7000d 0x2712206cc811306 0x17041384431810e 0x13fe2f4800089f7)) (q (w 0x15cc39745238726 0xadc461872d0a4e 0x103c26786b5137a 0x32443e845538896) (w 0x1c2dfc8ed06ae 0x133c44b8ce711d6 0xc8c342872e8c53 0x23aa342c4cf11b6)))) (q (q (q (w 0x1f42342c68519ce 0x139c539468f8612 0xec43bf82730fda 0x225c1cd888301b6) (w 0x90418246d3872a 0xdcc29385790336 0x9cc2ea88ed06ae 0x241432c85a50c0a)) (q (w 0x1b4c37d86fd1346 0x133c06d8b5b0b9e 0x21b4185839b1106 0x361c1ca8897073e) (w 0x2369c3a10002 0x260236dc3a11b0e 0x19fc310834f1ae6 0x21b418580db1462))) (q (q (w 0x17541ca8897073e 0x172c3e846dd8db6 0xe6c2ae85cb93a6 0x1cbe2938395112e) (w 0x225c5d785510b95 0x1cbc57d8527072a 0x193c1d08d0d0dba 0x172e36d85d50736)) (q (w 0x22d436ec4d916b5 0xc2c06d85d50b96 0xe5444b839f10da 0x107463345cb8db6) (w 0x14b43f688c30252 0x15aa397c8db0a7a 0x230a3a9c0db1ae6 0x1d4c296872f0bde))))) (q (q (q (q (w 0x23b460d86ff0e86 0xe6c44180db0b96 0x225c1cf886d0616 0x15446145cb872a) (w 0x5a42258241081e 0x1dfc37c896b0af6 0x15cc2938d430fda 0xc2c1cd888301b6)) (q (w 0xe5444b839f10da 0x230a02ac5cb119e 0x19cc66d85270d86 0x1bfc3f689a30e86) (w 0xd5c60d84970df6 0x2d6c2e785d511da 0xc2c1cd888301b6 0xe5444b839f10da))) (q (q (w 0x90602a84cf0db6 0x90446786d300a9 0x17602e800680ab 0x1c12120c05511d6) (w 0x15447588db0b56 0x10ac1b742418482 0x2d84296872f1186 0x220c06d88ed06ae)) (q (w 0x23ac1ca88970736 0x17412088cf00aa 0x46c3805511d6 0x8e42e240558742) (w 0x3444558405d8cfe 0xf841ce886d02a2 0x154446185e910aa 0x274c1ab88ed173a)))) (q (q (q (w 0x15440680db11b6 0x22d2120c5271106 0x24d44958071138a 0xdbe02a880d01b6) (w 0x25e445a8c7f05c1 0x21b41b788c3083a 0x1be442a88f3073a 0x36c12083af0bd2)) (q (w 0x57a120c88300aa 0x42c22d83db131e 0x1074290851b089e 0x36c1ce886d01da) (w 0x90427f8055101a 0x23c660874485c3 0xb842f488550116 0x1dec1bb408b8482))) (q (q (w 0x10741f3804f14b6 0x22c45a85e910aa 0x1a3c1d8408b8482 0xdbc47986f9011f) (w 0x17a442a839d10da 0x22c461888301b6 0x48415b88c28117 0x35e2120c055101a)) (q (w 0x1adc4c6844d0aa6 0x22d4076824115fe 0xe744368431010e 0x9ec14288550f5a) (w 0x15440680db0116 0x165c27d408b9106 0x1814301844b089a 0x343213dc291010e)))))) (q (q (q (q (q (w 0x2e944a7838d0b26 0x28b447688db089a 0x22c472827b0002 0x36c02a880d1106) (w 0xdbe2ea815685c3 0x28e41bbc34f13a6 0x23b41708071126a 0x36c46d8121145a)) (q (w 0x44418055101a 0xb8604588e504f6 0x1bec180810d0195 0x307c1b987ed067a) (w 0x173c47685270a96 0x253c4ed804f04e6 0x2acc3a286050bfa 0x20c1f085930ebe))) (q (q (w 0x311415b8a93083a 0x15440680db11b6 0x332413d83a51106 0x22c47282e11186) (w 0x23e06d808e8197 0x23b42e783570ce5 0x149c2a88449177e 0x10743f6852118ce)) (q (w 0x584461810b021a 0x203406d88db126a 0x268c37c88f300aa 0x544436427b8df6) (w 0x90442a815f073a 0x23cc13d807100ee 0x15440680db0df2 0x108410f85cc84f7)))) (q (q (q (w 0x36c0a8815e85c3 0xe744368055101a 0x23dc1898c4282a3 0x1d1405286830fa2) (w 0x20d446c88a507d2 0xcf602a880d01b6 0xdce07686290975 0x2034170833d116a)) (q (w 0xe7443683a500aa 0x9040a886b7131a 0x298c138415187b6 0x16642c9808f04e6) (w 0x11340a8839d10da 0x21541ce886d0502 0x36c03a807700e6 0x23e13d8055101a))) (q (q (w 0x1adc4c683a506e5 0x11341ed839d10da 0x154406824102c2 0xf9c45a415181b6) (w 0x23c13d844d02a2 0x22c47280cb0f5a 0xddc47641519106 0x5440008bdb1472)) (q (w 0x236c120808f02c2 0x9ec02a880d01b6 0x22c47280cb0f5a 0xd3c1b7408f9106) (w 0x18dc1d788ed0fda 0x236c000827917b6 0x220c02a880d01b6 0x21b417385be82a3))))) (q (q (q (q (w 0x1c40a8839d04ce 0x32c3d6827b011e 0x23944418055101a 0x9945b6408b8116) (w 0x15e4273855503ea 0x23e1c881a50af6 0x1c44ed8ceb02c1 0xedc14d82950766)) (q (w 0x15e4273852703ea 0x43406d88db0af6 0x325a065c055101a 0x23ac64580dd0622) (w 0x32c1dd84050fa2 0x23c3f6835f021a 0x203446d85e911ca 0x41c8886d00aa))) (q (q (w 0x220c04588970726 0x180c5fb8b0e811f 0x239419185d50e0e 0x236c04788ed0bd2) (w 0x22c44b83930002 0x22c6c08896811f 0x1a1412082dc8197 0x271422688b507b6)) (q (w 0xe4402a80db00e2 0x32c04588971106 0x10743128c6682a3 0x43446187ed11b6) (w 0x154406810b0242 0x22d43428adc8483 0x11244bc83db04cf 0x21b402a880d01b6)))) (q (q (q (w 0xf9c13342718722 0x15440680db07b6 0x308a133c39110da 0x23b429387ed0baa) (w 0x103c562872d015e 0x58435a89bd04e2 0x36c02a880d0482 0x2bc54988c2815f)) (q (w 0x32c0a8824104ce 0x22c44b808f119e 0x2fc363408b9106 0x2be1c7808a811f) (w 0x2fea02ac0551019 0x9cc35840cb8612 0x52e0a5814e82a3 0x198c31e8a770ccd))) (q (q (w 0x3b44c78ae8829f 0x148450c85248483 0x9c614582fa84cf 0x2da13cc17d06c1) (w 0x2de2aa8b570346 0x233213dc3411115 0x285c1d74281999a 0x101c4024295912a)) (q (w 0xb762f488cc8537 0x12ea10ec21d0b89 0xd0626d833d81c2 0x25ea1b1c3631575) (w 0x294c2bd857917de 0x349c305867086df 0xdde5ea8c9486e7 0xcbe1e7863d065d)))))))) (q (q (q (q (q (q (q (w 0x2c321d9c4d90ad5 0x1ce21dbc3cf08e2 0xf5c19743bb8b1e 0xfa621f843a865f) (w 0xeda065c17d0195 0x1b7c58d43b787ae 0x6be0d786ce8863 0x7da21dc1770c6d)) (q (w 0xc441ba41f78b0a 0x2d61e180b486eb 0x2b0a167c4b3059d 0x16446c4420b8416) (w 0x10be1d3842e89f7 0x1f52105c3e70415 0x2e2425c45538622 0x165e26c89108b0b))) (q (q (w 0xeca2ccca350ff1 0xc4448845bf92c2 0x18a65eb89c48b97 0x6942bb463796fa) (w 0x1a1608b87e68ce3 0x284a347c4631a69 0x1b0e401880f08c6 0x1f22179c2f30c39)) (q (w 0x143a363ca0f19d2 0x8242fe46cf957a 0x8261a185d70c06 0x1b4e3e380dd10c5) (w 0x1b6e3df831b1109 0x1fec40888510ff9 0x327c11147059006 0x321c65e81608e5b)))) (q (q (q (w 0x120415d861e8e5f 0x1ce62cc880e8577 0x239a169c2d310b5 0x1d1643588950616) (w 0x91602282450771 0x1e621dcc30b1835 0x1c143fe880b050a 0x1d4e06e87c08e0b)) (q (w 0x27443ee8365110d 0x1e9631c82aa8ef7 0x1492138c28d04e1 0x2162243c521090e) (w 0xeec2e647c586ae 0x2fac2bd43bb8b86 0xcea3f1c9e50356 0x118c153851312de))) (q (q (w 0xbbc4c384bc904b 0x8c13e85729093 0x16ac6048a9f09f2 0x13e652385c884fb) (w 0xeea28cc4a70a31 0x12ba428c5811652 0x18d61dd84af8c6a 0xcd40248227035d)) (q (w 0xc6c40741af866e 0xfe411842278f6a 0xfe65ab8c108463 0x21662d58519182d) (w 0x13fa430c5e91a29 0x173c4fe48838732 0x22b630286030b4a 0x1f3245bc4630179))))) (q (q (q (q (w 0xda45cc7e902e6 0xec2484c053072e 0x19dc3ee496382ee 0x224c4bd4677821e) (w 0x156c3f4897a9303 0x31ac33b88788fd3 0x261e5b5815e8cef 0x2a524cdc5e31481)) (q (w 0x28bc5ca49c78c62 0x274e3b486ef147a 0x27863e383091119 0x1ac216bc2d710c5) (w 0x344c3e349e5851a 0x22ae455888d118a 0x27f640581770fd5 0xd22501caaf101d))) (q (q (w 0x248c4bc844d00b6 0x15b4118856a9423 0x1be439e83af075a 0xd5435a88f30d5e) (w 0x5144df87848463 0x177402e478588c6 0x1b7c16c8c6080bb 0xb6602289a9138e)) (q (w 0x3232063c581018d 0x4162398b3f020a 0x1ecc3e481910f81 0x1ece0c487e68323) (w 0x26a643286ad1009 0x10ae2f5842b07b1 0x23f42f5c39910e5 0x17d432c49c78d76)))) (q (q (q (w 0x271c3a387830ade 0x17a40008899046a 0x2864541889a9433 0x1d1c3c18cdb0cb2) (w 0x8d444c84eb138e 0x217406e856704f2 0x10c09349c78f82 0x2a41768c810032)) (q (w 0x1aac374894502be 0x2fe432b87830d76 0x22244a7889b0c46 0x159c13c84eb103e) (w 0x32042f54a1981ba 0x56a2f5c0dd0dd2 0x107415b87a1009e 0x169450c88951266))) (q (q (w 0x1e0c2b586590a4e 0x271c44685eb0e8e 0x217444c84eb0496 0x1f042b38279046a) (w 0x253c2fa889482b7 0x196431185a51136 0x17ae27587830dea 0x1e4499c3fd091d)) (q (w 0x41c08182ed0032 0x1aac374894502be 0x15ac21685eb0d76 0x207c44488910ade) (w 0x3742b3827909d6 0x251412c82ec8bd7 0x17ac3a386bb0dd2 0x1f0406e815b0002)))))) (q (q (q (q (q (w 0x56e11a885d1132 0xa822f5c7330671 0x30e2399c2e70c8a 0x2922015c02b005a) (w 0x28944108483018e 0xb62015c02b0b02 0x7f4644402d848a 0x1e8216ccbdf1726)) (q (w 0x349a1dacd4b076a 0x22324e3c463007a 0x2ba447e8071056e 0x188c5ca4a1981da) (w 0x1a7c42983d8945f 0x28d651f874690a7 0x208250cca1910e5 0x144a51fc39113d2))) (q (q (w 0x2c1c4104a478242 0xed46c54a4d8722 0x103c20e888d08c6 0x222c2c08897149a) (w 0x403b839710e6 0xe7c3fe87a1073a 0x28fc1f581e90b46 0x1f421dac3911042)) (q (w 0x222e40688b50452 0x22f446c8a6d115d 0x12da2c1c5890b06 0x1dc405458989b2) (w 0x5f440748af8f56 0x105c1e34a3f8fa6 0xd3411487ce949b 0x16ac4f14a639016)))) (q (q (q (w 0x29ce2c0883694db 0x32745f6820b0911 0x7a641b81e90006 0x298c23180df152d) (w 0x2394460880b0f9e 0x141da88610502 0x14c539839f0006 0x29b466381e9072e)) (q (w 0x29d40d48b2e8007 0xc5f389e907b2 0x278c2d8858d073e 0x23f2001c39107d6) (w 0x1df20d4cc1b11ea 0x2a3444a40298052 0x181a0f4c88f0f42 0x34fc3eb420b887e))) (q (q (w 0xf6c0388240876b 0x264c380848c8c0f 0x27bc509448d8e56 0x1df620686f9096a) (w 0x23d62f985f912a9 0x27122f8c4630be1 0x130c5a74955810a 0x258460d4a6d96a2)) (q (w 0x2ed45a38bde92c3 0x29de662859c94e7 0x1992541c20f0675 0x11cc31984c905e6) (w 0x180c130822285e7 0x336420b85d70ebe 0x16de2db8c2684c3 0x1312319c0dd11f9))))) (q (q (q (q (w 0x164c6aa475f9af6 0x3042664a8d898a 0x186630c861d0b26 0x131454685930575) (w 0x143230cc6190cb6 0xac4656461d95d6 0x149c4ec8436951b 0xfe60d183f8952b)) (q (w 0x22a51fca3f1131 0x13645fc4a978732 0xfd405888b4953f 0x10744bc87210792) (w 0x9dc168868b03ee 0x2eb432b865904ea 0x1c044c989050762 0x20d43a3873d0e82))) (q (q (w 0x14240cb885511b2 0x13ac05788970636 0x331c62e40b19ad2 0x15ac29381f7883a) (w 0x225c0cb8cc90162 0x2c63e884eb015e 0xe5c2db85ab0655 0x236c61d842b015e)) (q (w 0x2c46b488e511d6 0xe5c04540b18116 0xb9c472408b90da 0x276a13bc8550bd2) (w 0x9dc14e829713b2 0x2394293852d11da 0x15213bc8550bd2 0x1aec1d88253128a)))) (q (q (q (w 0x35c42b587470e02 0x65c42a830904ee 0x230c05788970fa2 0xa82058c08b0162) (w 0x3344543894f1762 0x23ac20285ab0486 0x2bc44b83010636 0x33445d88a8684ef)) (q (w 0x90c4a789f30542 0x269a14bc4050b56 0x195c32c8499170e 0x1d0c2b5829711d6) (w 0x27ac37e86ff120a 0x114c22b8d7104ee 0x1f440cb88d9114a 0x2c43d680af112e))) (q (q (w 0x9de42a8d6911ca 0x65c18d84eb1ad5 0x230c251891e853b 0x15b42b7852d099e) (w 0xa5c47542d191da 0x1f4442a8277053a 0x2c43d680af112e 0x18b213bcd6911ca)) (q (w 0x1a8c3b980d1092e 0x29c32b870f0e1a 0x41c08488eb0936 0x115c6b882970ad6) (w 0x6fc46c88a508a6 0x1bf43538905006a 0x1eb44f586ff0e86 0x239413b8317032e))))))) (q (q (q (q (q (w 0x21543e880b11ad2 0xb4201ac0af112e 0x23ac29384cf000e 0xd414e856d0ade) (w 0xc5c4f586ff0e86 0x1eb46b488e504ee 0x225c42a81970162 0xa5a01ac7d1015e)) (q (w 0x29ac53e40a7815e 0x13846c240b1883a 0x269a084c7d1099e 0xd943ab87ed1a9a) (w 0x20d42938673168a 0x225c42a88db11b2 0xf6c19e41bf815e 0x9de570859f10da))) (q (q (w 0xf6c038846100a9 0x9dc2de84490896 0x236c0df8b75116a 0x1bec4d186f91326) (w 0x2d6c2ea88ed0b9e 0x169430281fd03da 0x27ac37e89050cb2 0x2bc44b87d10326)) (q (w 0x233c475810910aa 0x176430282a1006a 0x42432c8b5b0b4a 0x1bf448280a711d6) (w 0x1eb40c9885513d6 0x15605788970fa2 0x154045c3090115 0x361c05788970fa2)))) (q (q (q (w 0x51c2bd405590aa 0x6740d58ad300da 0x2c41cb872e80db 0x21b406f88b507f2) (w 0x7d403880cb13ae 0x1be4479857b0af2 0x203444b80db0762 0x222a053c8db00da)) (q (w 0x225c461810f1942 0x2c640688f3015e 0x29f404d84030c09 0x15c405882b71526) (w 0x68c3f688db00da 0x26e02a8035119e 0x230c0878b751115 0x68c3f6809b03ee))) (q (q (w 0x341c036880d014e 0x236c1d886f911e6 0x2bc44b87d101b6 0x1b601a88cf00aa) (w 0x7dc53a830511d5 0x1bec04d89a30ae6 0x1fb455583650df2 0x225c06d88db0346)) (q (w 0x173c17388ed015e 0x1b413986030bae 0x15401a88cf1a0e 0x26e6be857a80ab) (w 0x9cc01a88cf00aa 0x22c42a8d8700da 0xd605788970fa2 0x1563998ac10c8d))))) (q (w 0xd2036c3db0d71 0x18c10a4035952e 0xce4288822b0082 0x1abc37789bd0292) (w 0x83 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,16711606407),(3,139104932995288),(5,1026919682631073931),(6,1026919682631073939),(7,1116991675178483832),(8,1139547609419415733),(11,2535548817783202240660741470543901),(15,14564114486),(17,16711950537),(18,1085486270942593206),(19,13356040329),(20,1237127),(21,1094495118860345408),(22,1139547611231650008),(23,116009685147786),(25,1044959370579132584),(26,1982578),(27,14362787926),(28,11806208973589243486237),(30,859166961513258265664530341919),(31,123314123386405015691821122),(32,69287875487295499042946359508211023889),(34,1139547611231649980),(35,8412728729038447386839),(37,10604134430),(38,284755831075894770665110487071),(39,120960977551507),(41,14362820694),(42,76473708765689469098901648),(43,100059853537310),(44,11843327642267988451354),(46,139103389319341),(47,12953460790),(51,9335156008563756302517),(52,1085470326144606353),(53,819741997224173585),(54,1589880075775041558),(55,61661120461090940959932552),(62,163421989087055435124835434502),(71,120960977133715),(75,119861331779735),(76,239478555724302879372056982676053456799775627191435274),(77,132506252083360),(81,1049435480939176076),(84,708186330525489717430808944659),(86,2332717292596215017449750878502944),(89,8892321535513731235894),(90,2028471242300489109506482273075206),(91,9187505493130878361745),(92,133055739748507),(94,4464634531228745654297),(99,16308723859),(101,2398324453952106733582),(102,9335174030106943537182),(103,139104597450940),(105,8117409665079062012051),(113,117570471175457090184601610),(116,9187505493132287672477),(126,117659959222411),(127,14698602701),(130,8966135551550423122054),(137,1139547611097276589),(145,122407096840672632358789126),(146,1139536065218642120),(147,1825580289944514897476308764278790),(149,37783396492986989851140125),(151,1103507265045233832),(152,1026942225236975816),(153,1080925487582421023),(159,972895730301067431),(162,12618090910408166268950),(165,8154168030943002083464),(167,76473745614134474224230584),(168,139104395534385),(169,131951998918686),(171,9335137998564903846045),(173,74960485185549673909714975),(181,62476231120297846563851675032787419202),(186,1008893188419747873),(197,1080949679992872993),(199,9298167937122211668057),(200,1008911880116510744),(202,7084198295981418356761),(208,11437526291494759424041),(211,123709555220625),(212,309512515282083774287235506198),(213,13557293201),(215,6368924221690545833409223779008552),(217,1121521666641625245),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(224,14905419600110310195234),(225,1117024659654721674),(226,95117554827398),(227,99515601338502),(234,2900067),(238,1324083581899038726),(239,136902486646953),(243,15168036999),(244,871582331471090706600543387680),(245,819750800968704134),(247,950361788171845811),(250,125359158403214),(253,125732122414916735919767560),(256,12618090910408166268998),(258,131954348261406),(260,1085492869690138804),(261,1085495068377850032),(262,12765583798204147130397),(265,3186787),(268,57123921881760154756759566),(270,129757540212911),(273,837765199746654346),(275,1116979573369020446),(276,10551929459065653248025),(278,1414190210337841178),(279,8855405529915917942896),(280,390660774542806199975480254115423709274138),(282,136352328237113),(288,26297162157928485549760526),(289,16712081581),(290,1139547611231649965),(291,117570471193471488694116358),(292,113643491624268673533354039),(294,94902890714777104454901799),(301,3689794699695275442210),(303,16174882992),(304,132504909987978),(306,100067437764751),(307,76170591763467142023053466),(312,8892357563211104788655),(316,1008911871862104089),(317,846816881224440323224990384150),(318,136905372762337),(320,1080987070233444441),(330,792357796324581029851909455904),(333,9298167939323516395550),(341,1139544860908757149),(342,309514329630174494103362068497),(343,11289920815357093109778),(347,1794190),(349,1094498968694907027),(350,837769598330101906),(351,1089973376486105234),(353,106115086336030),(354,100067302621214),(357,819690869933482001),(359,846816880043695580120248672326),(361,9150449853955188408377),(362,1139547611231699126),(363,8043618185727237677083),(364,9187564045975093166254),(366,131956428505135),(367,1008911880251637793),(368,15168037003),(370,1794063),(371,16980517040),(376,136905574195416),(377,9187573042178493685946),(378,1121529914053034158),(380,76473708765682324488224968),(381,1026919683100868776),(390,61479310120983581664321861974965420066),(391,9150404801458388541468),(393,11806208973589042167833),(394,282270278373146871828672757766),(399,2028399433919380983149711151349784),(401,139104932995265),(404,1121529364297031849),(405,9187523502581048852648),(407,1139547609620979900),(409,139104933011638),(415,12765709902292852555850),(416,12618009843414642122777),(417,15168282794),(418,12617969311018801094687),(419,1116994968142667834),(420,118761685336198),(421,1851527),(422,8855419042361449373723),(432,1008911873942495263),(433,37781108803955435071840278),(438,864738961506164759),(439,139104395993248),(441,517286689366230118061172669833153459150879),(442,36574249186331140179812377),(443,123158187483167),(446,7121294485151041167390),(447,1139535513248047272),(452,132507057856724),(453,136354474958935),(454,1139547611097497804),(468,9187573055923261194414),(473,12987052816778924843040),(474,711654507393851420),(475,1139531116678127770),(476,96718677800160054364004384),(477,124258371403944),(483,1017924578943811722),(485,14794739153262386675778),(494,215509111463942),(497,14832820429),(500,1090001416650145997),(508,1026944424528289937),(514,16712081584),(515,9298140884736309698590),(517,117659959279639),(518,309519768837001462063827255318),(520,181425459003467),(521,1531950),(522,1139547610225057952),(533,125359024185548),(535,284361177655804617240852458975203837999482091549876258),(536,9298280542513307295960),(539,9298276025712023183453),(540,132505983885485),(541,19647221500728248306376718),(544,8597178146578054250641),(545,282280555275775397087943393298),(546,1116998266677551168),(547,8338824639908823556234),(554,1670883296013762582),(560,26599578080260235488075790),(562,4612095886679368613917),(564,3579060207452397232153),(565,132506319544525),(566,3689727158897085054986),(567,120960977199243),(570,8412728725738905321619),(574,16926990841650492131713038),(579,8929210537655118545042),(580,1089990971020722311),(582,849264650346164774728439889952),(583,16617236399593237087901235419493253126),(593,9298280542513911234771),(594,309521584070549423609117614102),(597,60149335690997480485543961),(599,136905506963637),(611,3342435),(617,96718529974000387191210001),(625,139104529866933),(627,132505983983792),(631,139104395731113),(636,8707773033831969702026),(637,1139545412074217688),(638,13557424263),(639,1425521),(640,136354476007638),(641,1117016417008943264),(642,819754099772031030),(643,9150593985088197378198),(645,13651113095329869389874),(651,55617340012339222881157258),(652,8892375604000712237256),(657,1581169),(668,123315045737123898500644930),(671,168796671290074395025922142542957067337753),(673,2332704912893443004169322554933273),(676,1139536064883155144),(677,1026942225773822109),(679,1135039062661112010),(681,1134975283938926647),(682,1026944424931295389),(692,309521584070535900715809177632),(703,3579060201952221806617),(705,1666464917665529957),(706,42041297796418856933272514776873041942),(707,33853944681719847509622818),(708,12618117935304398225478),(715,36574286124867380379582496),(716,7084369466306188484638),(723,309521584070535900715876286496),(724,1621357445551554600),(730,16174678185),(731,136905372663977),(732,132506319397033),(733,1117024664621220008),(735,11843354684208932642848),(739,124258572689581),(741,299616551934913580619228512281),(745,2398346971400487747601),(751,112713499254954),(754,1121528812594897041),(755,1135039063399170220),(757,37783211921946417352228890),(759,1794249),(760,284753715345052498620337020950),(763,284753715345052483775252078606),(767,117651435413527),(768,136354475982937),(771,60149335686491133622616095),(778,837768498281513018),(779,1094498968694874259),(780,75264598438087413739208851),(782,1932094823784398922),(786,1654985),(788,15168364679),(789,36272091640008663909163026),(791,124259512303790),(793,86441553675610017862246425),(794,1121529913046286504),(795,124259243835566),(802,16980517033),(803,9335169527061702738093),(804,1135030266030686301),(805,9298249016208954138736),(806,1135043461982617780),(814,1008905284121591904),(815,13557440685),(824,1013430876934512797),(827,8043618172539943247899),(833,14351864145614343323654),(834,8264843959346414444571),(835,14499438098204019736582),(836,188022327369750),(837,14315123789751604543522),(838,14942159955973048975366),(839,284754017687187866718277197846),(840,15089887040847405711394),(841,3449143),(842,3514655),(843,3547451),(844,37782916774058281973399612),(845,9298276039463032750258),(847,16309231829),(852,3514649),(853,3547417),(854,26296202859679909463449626),(855,3416349),(856,139104395591849),(857,1292601819780579388),(861,3547423),(862,14499591230488700059682),(863,2398328957001978265617),(864,14794739135668052885538),(865,7505105637502890508614596360028190),(866,26576027694),(867,1008893188418838559),(870,26307592238),(871,27808651527870649867649038),(873,981884780364947479),(874,52174511276858908223245567086349860904),(875,8892109854235006476430),(876,3186995),(877,1116994966531817529),(878,596758430023459518457370312736),(879,16711983320),(880,3383607),(882,891808394335355014),(884,3547447),(885,104576695600647841765384221),(886,16712081644),(887,3416379),(890,13872496542762679066649),(891,80273610948675),(896,3547457),(897,3187043),(898,343044507118220237439298888728319677956126),(899,9335169527061703041229),(900,225331384312115152915699851293),(901,3219811),(902,14942313105852063088706),(903,15052993570294320398402),(904,3252579),(905,12618469225971206258775),(906,127557913092262),(908,14698274961),(909,3579078226246335963158),(911,1089994819580379341),(913,9150593972441799458873),(915,284755528881373903497283764246),(916,3514711),(918,56221766037669437796352171),(919,86446239720617418101612558),(923,127558516924591),(924,9150449851754554531870),(925,711649014735487006),(929,3514721),(930,9150666030035837517881),(932,1080944184179867760),(933,5050921699085469258634026959601832),(934,1654855),(937,864726316518465559),(940,60149298811020685395771418),(941,284753715345052498618726211606),(942,30908242585300873994083168421199208470),(943,9187577551825502134482),(944,7084252339176946802713),(945,1080925486911315991),(946,11585118278274758623261),(947,13688047119174080364604),(948,3416435),(949,3449203),(954,136905372278929),(955,1117024664151195814),(957,1135009371148263485),(958,3579439765654531617179110517549393493321203744),(959,11806208973589243494429),(962,284754017687192385712879280150),(963,9003105606939157643476),(965,16711958729),(966,1121528812863414441),(969,29319845736440270149992480),(971,85771571175457),(973,27808651550416138681237526),(978,1139544311152943261),(985,8264843959344669401113),(988,98967590600728),(994,37782916774043986778521632),(1004,57128644878783260614418486),(1009,623990696873566398271783665809),(1012,1139534415615557660),(1018,113643639274792352479641625),(1019,34760233285634986286137366),(1033,309514329630174497402702397472),(1034,9298276039463032791218),(1036,1135040712867938506),(1038,837749804301860922),(1040,864771402066083904),(1041,792356585627828931104357138464),(1042,284753715308100463677694885914),(1043,963869287847886934),(1045,981883686357368922),(1046,1008886590141939808),(1047,12765664863547799822362),(1049,1950094376806252576),(1051,15168102535),(1053,96217066496030),(1055,1135006073687965820),(1057,1116992769119412278),(1060,26297162157928486757777430),(1061,55009703852667581214482458),(1062,125359426838743),(1063,136351656190009),(1064,1121529912375197876),(1065,133605965373644),(1067,16309108906),(1068,76171514204273961640632520),(1072,1499249),(1083,8265105217604838694970),(1089,1532017),(1109,113648177610738081756774490),(1110,72844274448711835198390328),(1111,8855148803294063091727),(1115,36574286205931623916429337),(1116,125904550633503),(1144,1080930438539124793),(1145,3383583),(1146,37783101264017565484982304),(1147,2398346975798534291481),(1148,14315123807345938333762),(1149,1117024664016519257),(1150,10551947470165694996502),(1151,13557424273),(1152,1589806406348177440),(1153,1292568830941724704),(1154,3449209),(1155,3088705),(1156,1753174),(1157,8264979067335235330075),(1158,16309354694),(1159,26599578134303431016497166),(1160,36574286124867380446691360),(1161,2892063),(1162,3088695),(1163,3383611),(1164,8855148803293056737310),(1165,1302667),(1166,136905372336297),(1167,14765744338),(1168,1558366973212639306),(1169,14497276039),(1170,132506319282349),(1171,8855419025868775497821),(1172,12618482721376321060879),(1173,86441553801713007995387935),(1174,8855301932278463569979),(1175,1163335),(1176,86871083065377),(1177,136128400686889749762659555718424179056646),(1178,10551947470165694996494),(1179,86441775180659589822799886),(1180,1135039062660710570),(1181,1094477525801844870),(1182,1026919682631098536),(1183,11437526296992653131814),(1184,11806479192865622130736),(1185,16980222122),(1186,10551974489564368805902),(1187,1080959577744744497),(1188,2629947),(1189,29319808829440772280672285),(1190,8154325639884241059904),(1191,16980517096),(1192,1139547611231568050),(1193,19647258394216945615552526),(1194,14429708433),(1195,106113475657758),(1196,12952387614),(1197,14697521179),(1198,123615100291544634567647238),(1199,846818694760842776950768074774),(1200,13023964301730452537376),(1201,11806208971939439173661),(1202,10588683330128273858582),(1203,29319845686869884500394006),(1204,29319808829438023770046493),(1205,3383643),(1206,26297162157915291007500302),(1207,2842939),(1208,2580767),(1209,36574175444400737622622240),(1210,1134987379708313724),(1211,16175087821),(1212,1761482),(1213,1139536065151606984),(1214,284752505349182113926925770781),(1215,284752505349182113926925770778),(1216,9335065932722649694272),(1217,2629943),(1218,1445686270402805782),(1219,27808651527870649867649046),(1220,16926990787607296603275286),(1221,16980418780),(1222,3449175),(1223,1292580927314640918),(1224,26599578080260235488083990),(1225,3383639),(1226,1400667868462891030),(1227,1008911880251736097),(1228,1292563332980850710),(1229,139104395796653),(1230,9335079442422691348680),(1231,9150593984536427307062),(1232,12765664862997775466522),(1233,3416445),(1234,16980418748),(1236,4543710409148386094868209466605594),(1237,16309330098),(1238,1139547609688113333),(1239,648554082684100624),(1240,15369650290),(1241,18136064257745605194104854),(1242,1139547611231699122),(1243,1117015867454570701),(1244,16309387434),(1245,74959267578856266007511130),(1246,3416411),(1247,2842967),(1248,1544785255830536218),(1249,1135044010932404336),(1250,1761422),(1251,299616249518986732075724759071),(1252,963872585442344983),(1253,1666466567536140370),(1254,27506309415048039130251290),(1255,114859759342597481028821024),(1256,1134992872366907451),(1257,8458391268877788209022059355234330),(1258,117269494144196338226946082),(1259,19647110820264355939139598),(1260,139104395952309),(1262,16174620839),(1263,123155906691105),(1264,981890277923299383),(1265,15570755719),(1266,139104395583657),(1267,139102986518701),(1268,1187975),(1269,11806208971939372072977),(1270,9150404794861318774800),(1271,3383667),(1272,3039553),(1274,37783211994006760236449824),(1275,37783211921949166198521888),(1276,792356585258722879859044245536),(1277,3039543),(1278,8855148809891133005857),(1279,139104059367485),(1280,120410952876179),(1281,1116979574979878942),(1282,129757070311563),(1283,13872496542212319518776),(1284,309521584070553912365539541018),(1285,9298275992726473170974),(1286,3088755),(1287,86871888371745),(1288,14497276102),(1289,13651153631026661179442),(1290,68311614263863674535338006),(1291,9298239962829606625341),(1292,708159737773159663218282725407),(1293,136343804387383),(1294,19647258443765338347929626),(1295,1094493471136735379),(1296,15167873163),(1297,14698463374),(1298,15167774859),(1299,8855419025868774957083),(1300,139104396001450),(1301,1666466560019808306),(1302,37782289463144991374442527),(1303,916113412467674390415538610231),(1304,139104597450972),(1305,777520038599202472565867233302),(1306,1589803657770450986),(1307,13651108582383788974135),(1308,86742825904327641916506138),(1309,139104060407989),(1310,11585073225236054728730),(1311,1116998271308333089),(1312,16175169737),(1313,123709756645530),(1314,139104597278893),(1315,12765556771658043711519),(1316,14698561690),(1317,124255954870343),(1318,1017926228211253386),(1319,206716307021912),(1320,1646734),(1321,1974501),(1322,118761685852310),(1323,1117024664151597254),(1324,37783211944481459865616416),(1325,14430060686),(1326,8855274911783164182555),(1327,1269899),(1328,139102986543292),(1329,708174246064032567529772343361),(1330,7084252354570109820987),(1331,8412710711340798935190),(1332,9335137963375833579550),(1334,4929185147571738717735974387990662),(1335,1026944424662982860),(1336,15369453742),(1337,9187564041573959565480),(1338,1121521666642092236),(1339,1044959370579157166),(1340,1089990971155439762),(1341,1026944424595751069),(1342,1026944424931451080),(1343,13872496542762007986201),(1344,9298280542513307254996),(1345,1414224295198343194),(1346,1292583126337929242),(1347,136905372663992),(1348,136904365695145),(1349,963886330949066886),(1350,73450582451812417874075794),(1351,133605831188693),(1352,1094498968963555482),(1353,1794246),(1354,74962293128634769458602077),(1356,8043744286519219970071),(1357,215421213946507966182341214239),(1358,10551929440923711389721),(1359,106390084357094681826557981),(1360,123709823656081),(1361,240186664156269352916145717279),(1362,16376553682),(1363,16926990841650492131688462),(1364,120960977617035),(1365,11806479192865420607517),(1366,1062973769357050028),(1368,27808651491856696322809878),(1369,16174620817),(1370,16174096433),(1371,86749319432977109074837529),(1372,29319698112917294823981078),(1373,10551803340134145040406),(1375,86871888756769),(1376,139104395698349),(1377,14430126230),(1379,1080962878159519856),(1380,29319845736440270149648410),(1381,111829881506892948957519927),(1382,2804242887868810346502),(1383,139103389311181),(1384,16980394189),(1385,13288857745),(1386,8412728729038313152669),(1387,1544765462205054998),(1388,16926990841650492131721238),(1389,13758750865),(1390,26599578080272879938953242),(1391,15101296729),(1392,132506319249577),(1393,14020088512500852293692),(1394,10551947455322220896270),(1395,123616834470152191827386402),(1396,10551929453568162258958),(1397,3514715),(1398,1026919682966642856),(1399,13651153631026661310546),(1400,11585046203638290464813),(1401,1089991520709730443),(1402,309521584070549423607439925273),(1403,7626953570371634206016490371997718),(1404,9335079442422825541786),(1406,123708816752797),(1407,10551929453568162258970),(1408,1622031),(1409,963879732268687506),(1410,118761685926023),(1412,1121529913046376658),(1413,14429593735),(1416,15101296673),(1417,14698463371),(1418,11437373169657520209951),(1419,1400971),(1420,1933451),(1422,11585118263981107462170),(1423,1139544312227045589),(1424,10551974491763392094230),(1425,2515308503280075497729613917339700),(1426,10588976081698453446681),(1427,542278793642921171429886263318),(1428,136904366031017),(1429,5050894460773731803735194545209366),(1430,972895730300936330),(1431,15101239456),(1432,131953609588783),(1433,136904365760681),(1434,1121529913046130869),(1435,1950089428668399638),(1436,86441553801710807428620317),(1437,73450656238788712510881960),(1438,708177872841491411418101317646),(1439,133605831123122),(1440,2398324453952576544793),(1441,76473745632148873740386504),(1442,123617277192009961460531234),(1443,124806650757288),(1444,1094495119531794579),(1445,98416425255046),(1446,14429634643),(1447,8966135548799832473746),(1448,1017922379652120710),(1449,445875056015392774),(1450,123709823361169),(1452,1139531116342124698),(1453,72846488039968136470396960),(1454,3039519),(1455,15237528569424879747159),(1457,11806208973588706598929),(1458,1026944424662982859),(1459,299616249518986732073845473305),(1460,1302663),(1463,15168364710),(1464,1292568831210225696),(1465,16174678189),(1466,125359426863319),(1467,284744042757759830836367278102),(1468,1139544860908806301),(1469,118761685508231),(1470,1017931725500956806),(1471,1135039062661095628),(1472,12618009843415447429145),(1473,12654984380961251581974),(1474,544759813427198308464242081834),(1476,849303339624973870246088081440),(1477,33853944717761840547381292),(1478,10552235715936553009183),(1479,7708108006276379231926934898696224),(1480,86742604520875811462660118),(1481,136905372827824),(1482,111829918476942290041921591),(1483,3039579),(1484,29319845722916825340444701),(1485,113652309244507547402698829),(1486,1139536064882999453),(1487,1080969471202172961),(1488,1666456664415027250),(1489,11437499272096421175334),(1490,1679502),(1491,1876183),(1492,1794263),(1493,9335169527061367455961),(1497,132506319397062),(1498,1026919682631073959),(1499,1851531),(1500,1089990971088363721),(1501,1666526483470770226),(1502,136904366022857),(1503,132506990485703),(1504,132506721984657),(1505,9298276039463167230162),(1506,16309387466),(1507,128107534688406),(1508,1139544311555875029),(1509,127557778874534),(1510,1139544311555596466),(1511,1139544311555612853),(1512,136905372655821),(1513,8855274888140710928435),(1515,15167774855),(1516,8892199941622528737425),(1518,309521584070576447957808676896),(1520,86867928686625),(1521,981851245260775511),(1522,1819479540909793286),(1523,1679558),(1524,15168250022),(1527,139104395927753),(1528,1139544311555645621),(1529,8929215044004330766538),(1530,1026942225639629000),(1531,1139543212178481356),(1534,1414224295265525810),(1535,16980582641),(1536,9150566947541339070491),(1537,136903627710614),(1538,26296202859679909463449614),(1539,1116994968679555130),(1541,123709756276893),(1542,16309108909),(1543,1121521666105204940),(1544,1026944424528674976),(1545,118761685704839),(1546,711622073411887134),(1547,76171514204273961640632536),(1548,9150404784419448447030),(1549,11806479192865622130720),(1550,9298275991627162722397),(1551,11806479192865622065184),(1552,1121528813534773422),(1554,284753715308032908034016804895),(1556,1117010367546597430),(1557,1139543211641249949),(1558,139102986281117),(1559,136903694672041),(1561,75264672184532411711291573),(1562,810742502202261534),(1563,864790096045736000),(1564,16309076134),(1565,16712081613),(1566,16309354662),(1567,995415378779332754),(1568,139103389049005),(1570,1017933924792647818),(1571,139103388950701),(1572,75264524164654729448087584),(1573,1117012560865607769),(1574,990912328102273181),(1575,11437373169657520111647),(1576,8265123232005697019962),(1577,614471),(1578,1761485),(1579,15571108055),(1580,139104395591853),(1581,75263934283211826116313222),(1583,103367622207080622914215958),(1585,921139219441970303187357958226),(1586,132506319184045),(1587,8412701696994047139994),(1588,990463861641951598581708914770),(1590,12619041168280206852168),(1591,711635268088307742),(1592,133605831221461),(1593,108863530737809),(1594,9335137993064527020204),(1595,136905372410025),(1596,9298140900131283918875),(1597,864791189852258327),(1598,1544798451580813362),(1600,11437499272096421175318),(1601,1121521114201645228),(1602,1139547611231748280),(1607,123158188507169),(1608,11806208974138932191257),(1609,94911671369464737698267180),(1612,981871589849776161),(1613,708167595791243854139286085654),(1616,1769687),(1617,14497276054),(1618,16174817449),(1620,131953140301878),(1622,8966135553199758000274),(1623,1324083581899038743),(1624,13909362977973501091862),(1625,123617129618052973334986786),(1626,12766061180315008196639),(1627,14362001441),(1628,837769598262911122),(1631,2129900615736198756450881027457048),(1632,14765744275),(1633,1017924576259162246),(1635,1794183),(1637,132505849667754),(1638,1080981565830078553),(1639,963872581348958266),(1640,136905574195384),(1641,14698463247),(1642,136905506545833),(1643,1080950782457413665),(1644,16174915754),(1645,12987070831177367224352),(1646,66797763742179984220291104),(1647,15100256345),(1648,188030850195478),(1649,1418650926796947470),(1654,11584825526706189361181),(1656,1139534415279661201),(1657,1085491218207735953),(1658,14697603155),(1659,9150666047630171045977),(1660,9150593984536695742522),(1661,981871590654828571),(1662,12987016787981636984849),(1663,1080925489058799639),(1664,1135039057291722886),(1665,132504641462417),(1666,1008911882129981473),(1667,1187979),(1668,123158188392481),(1669,981851245260578873),(1670,76473708765689471380701358),(1671,9150679567770338803846),(1674,1499182),(1675,2535600816706162261670369016897568),(1676,132506990493897),(1677,2535600816706162261670368614023197),(1678,1302574),(1679,7084401006901038776476),(1680,123154966519841),(1681,14698004615),(1682,8892393604103221395594),(1683,12765561280206010277919),(1684,125904550895649),(1685,15906660550),(1686,8855153307995283177584),(1687,1044959370579083423),(1688,1080930438539059255),(1689,131952066560058),(1690,27808651527885493341773846),(1691,8265123235304366096417),(1692,1080925489729904671),(1693,981871586695659553),(1694,105563720744993),(1696,68311614263863674467983382),(1698,1121529914053034165),(1699,8892312527214696603738),(1700,1581102),(1703,123709555220637),(1704,1121521666641895581),(1705,15369420974),(1706,73450582442805770187129014),(1707,19647221536757595215470614),(1708,11807033199941621514272),(1709,837722860897443871),(1710,123709554942097),(1711,8782716688776668839248514517295126),(1712,139103321718941),(1713,11621863147636018077725),(1714,792727004046802990),(1715,11437499272096353927190),(1718,309512515282083774287235506190),(1719,13288743051),(1722,10551803340134145040398),(1723,117658348609675),(1727,1139534415279677597),(1729,123708548309137),(1733,27506087995559712257204238),(1735,12987016787981905428497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8a031c1f50af5 0x24bc25d408b8616 0x132053c6b7131a 0xe7442240af88c6) (w 0x3cc41040b18722 0x2c206dc39101ee 0x1f3442640f78bd2 0x16720a3cca10213)) (q (w 0x17120dfc5fd0b7a 0x88c0df85930bf6 0x9c0f5839b0142 0x112c36b839f1566) (w 0x2b4c68389e9010a 0x1eec2f487cf004f 0xcac1c540a18742 0x30e401a41bf899e))) (q (q (w 0x14a429588f883eb 0xf641ef8ad283ef 0x8ae16a8034842b 0x2f841d280a10321) (w 0x2863e481711a42 0x646153824d1745 0x203c3d7818311a1 0x1f3c070886a849b)) (q (w 0xa5e267857a84ef 0x4ba14ec0dd028d 0x187c01a412f8b22 0xb561c78aac85a3) (w 0xd2182c52713a5 0x2f644ef431792a2 0xa7c301433982e2 0xf262d88714867b)))) (q (q (q (w 0x29ca14ec29d0bfd 0xd821efc2431a8a 0x28463d43618726 0x2843e0445381c2) (w 0x20444a087fa88af 0x298c44a44978ffa 0x126e4d787988933 0x126c0c981810f69)) (q (w 0x126e0908b1c8303 0x15c65e1863b1549 0x7cc1538303035d 0x167e4dc8034835f) (w 0x203a2fdc581095d 0x182415f45ff98de 0xac61588034857f 0xd2159c2b30069))) (q (q (w 0x18e401a42b5856a 0x186e30d80348c3f 0xd22c0c5810069 0x18c401a462d9276) (w 0x11ce23980348c63 0xd223bc4770069 0x120c01a447b88f6 0x120624080348907)) (q (w 0x2a0215cc2b90069 0x2a4401a46398c12 0x1a8e58f80348c77 0xd2353cbc30069) (w 0x243401a46b99792 0x1c5654780348daf 0x305a390cb3f0069 0xbd401a47338c12))))) (q (q (q (q (w 0x1dce5e2803485eb 0x2fca3ccc6091771 0x1e1c01a47ad8c12 0x1eee50f80348f0f) (w 0x1c7a3e6cb490069 0x182417c471f8c12 0x1f463048baa85f3 0xd234fc69f0069)) (q (w 0x182421847ed9032 0x2e630480b88863 0xd2406cc710069 0x26d401a4815902a) (w 0x1a6e34d80349033 0x192a323c6090c8d 0x2f3401a464b8c12 0x20d664280349043))) (q (q (w 0xd2422cb4f0069 0x11401a484d97e2 0x138e2718034808b 0xd242acbcf0069) (w 0x32b401a486d966a 0xcce19980349117 0xd21d4c3a90069 0x335401a485790ae)) (q (w 0x22966068034912f 0xd245acaa50069 0x182468646178c2e 0xfa630483e89187) (w 0x1222467cd0f0069 0x182457944898c12 0x236e6aa803491b3 0x128a194c6090651)))) (q (q (q (w 0x182438344a38c12 0x239659d80348e0f 0xd23a5c74b0069 0x182453c48eb987a) (w 0x24364d5803491db 0x121a497cb090069 0x91401a44878c12 0x21464288034848b)) (q (w 0xd23d2c7a50069 0xaec01a44af895e 0x18d631a80348577 0xd242cc60910b1) (w 0x31c01a493b951a 0x214e4298034818f 0x152015c02b0069 0x18242c140558c12))) (q (q (w 0x182653680348b07 0xd2016c02d0069 0x41401a42f385e6 0x186630c8034820b) (w 0xd21efc3df0069 0x17ec01a45718ae2 0x17ee4f687a0806b 0x652496c92d1101)) (q (w 0x358c3b24195832e 0x254618487be8ecb 0x269e37c86e11901 0x19fc33e85e100cd) (w 0x1364462406783a6 0x8343f745e19176 0x26640b2420d91a2 0x19740cb80a08cfb)))))) (q (q (q (q (q (w 0x118c59240a1986e 0x155c4db4999953a 0xf3427a82f89357 0x15343d642f987a6) (w 0x1eb24d7c3d30832 0x8d224fc51b093e 0x66c605419f833e 0x5fc0cb80568f5b)) (q (w 0x6240b98056936b 0x33c202bc7bd0fb6 0x21740cb8865003e 0x62602b87bd072a) (w 0x1fe40bf8d6110c9 0x5c43de80570312 0x15c035879c80af 0xb2c42e406b872a))) (q (q (w 0x15e02b879d00d6 0x1ae00f81710af5 0x1ef403589b510c9 0x6260d1857a80d7) (w 0x1ac41142cb803e 0x26d60d285789047 0x6944da85591821 0x26e600f8ca0936f)) (q (w 0x102c35fc6bf0825 0x112a4dcc7f91372 0x1be4038896b196a 0x26e442d88231ada) (w 0x218c2bd819b0ff2 0x149c2ad854710e2 0x7c165879d00d6 0x102a165c23510ba)))) (q (q (q (w 0x15ca411c0d91946 0x353c16549b9803e 0x2102165c01f1372 0x8c16542c5858a) (w 0x210600f886914f6 0x31322f9c5f30cdd 0x266c2a449b98832 0x2b0433f49db83a2)) (q (w 0x276e2f189db13db 0x191a32ac6210ca9 0x1fa43404647870a 0x1fa60cb84568d03) (w 0x30ac0e881131739 0x27ce5df8bb28227 0x167a089c1130c8d 0x7240e782e715da))) (q (q (w 0x44e2f1811303a2 0x21ec43b894b0ff5 0xb8c01b87dd10f2 0x21de2d286588c8f) (w 0x1582342c6851175 0x276c33d84ad0872 0x178c62c823f0cfe 0x266c4bd41138226)) (q (w 0x178c4f6811303a2 0xbac65782e88227 0x10e65078804847f 0xa7c17345e38d8e) (w 0x1ed24a5cc8f13be 0x54c4ab499b9702 0x323c29188cc92af 0x276e0ae855b1296))))) (q (q (q (q (w 0x1f943ee89c70fdd 0x1efc3c287c68fbb 0x105426787dd02e6 0xa7455f8171034e) (w 0x32dc363839100ae 0x149c0ae8d3d071e 0x30440ae86c70a8a 0x5c436385571172)) (q (w 0x5fc4ed417382ba 0x17a43e741a782e6 0x44a581a70d8f 0x5cc2ad8c8f0726) (w 0x5fc363417382ba 0x1ed41ca8456834f 0x156c1ca894a8fbb 0x8142f489589173))) (q (q (w 0x1672102c1731172 0x1fdc1ec857d0b62 0x8d408081d71126 0x3204177830913c2) (w 0x257a3fbc2a705c6 0x1e2a45cc27b032e 0x22ec1ec8acb0afa 0x22e426d86011196)) (q (w 0x1b9c37187290ed2 0x32dc17184530fee 0x1fde1cf806a88a7 0x157c3ee8d0508a6) (w 0x323c0b9855d0aa2 0x323a229c55b040a 0x156c22982050736 0x223c10a819488a7)))) (q (q (q (w 0x156c64784571126 0x656229855f0aba 0x34840cb88cb0429 0x8146478457032a) (w 0x156c2ae855f08a6 0x8160cb87b2832b 0x115c1028761111d 0x61c6c187a0840b)) (q (w 0x34f43ef87c11302 0x5ba10ac195040a 0x1bc04e80fd00a2 0x15ec20482e3010a) (w 0x1e5c1028d3d02e2 0x35745378d3d0fee 0x8543cb8d2912f6 0x65469e82050aae))) (q (q (w 0x150c080878480a3 0x142037c11701c2 0x1bc3fd40fd872a 0x1f5c6088cb7071e) (w 0x3f440487b51006 0x149c0b885450aae 0xe4402b819502e6 0xe5421c405780a2)) (q (w 0x1440b9819500ae 0x118c4e0814480af 0x3f6148840480df 0x2b2a05ec6230179) (w 0x28ba080cba313f6 0x25a43f541178ece 0xb6c53941739102 0xa341458a8705e2))))))) (q (q (q (q (q (q (w 0x8562318b80832b 0xeb2145c43711a1 0x299444d42918616 0x1e245c742db8ef6) (w 0x15144c544398e02 0x150e1d0880888a7 0x238a2aec5bf0521 0xd3c1ab83550d02)) (q (w 0xf462c7859107a2 0x452985e911ad 0x16342c587370abf 0x26cc15387868b7f) (w 0x87443f83d10242 0x163c1eb85910b16 0x74441380ed117e 0x30dc62b81cd03a6))) (q (q (w 0x21a40e881d3039a 0x16342ce81d70b7e 0x8762df8d530b16 0x16fc2c5858d1a5d) (w 0x87610e8809039a 0xf461ea858b16fd 0x87610e845314a6 0x26c21eac551070d)) (q (w 0x16fc0e9890d03de 0xc2c26c897283df 0x26941ea898a87af 0x22c21eac1d103a6) (w 0x3b461a4453974e 0x133c29383a10e4e 0xf5c46f86df1316 0x7440e981cd186e)))) (q (q (q (w 0x294c46b821d1196 0x7341ce88690142 0x7bc10e81d103a6 0x157c22983d5117e) (w 0x212407685428143 0x22fc5d3882708c6 0x1cdc43482a707a2 0x166c0eb83db14e2)) (q (w 0x294c2c6858b0b3a 0x7440e680a110fe 0x13fc1cc81ef03a6 0xb52050ca5311ae) (w 0x7442c581cd8726 0x3ea050c0a10b1e 0x24a07dc0c30052 0x48454241d1873a))) (q (q (w 0x16c0e841d391fa 0x11242608c13089a 0x7462f4888080b7 0x304c1a48d6f00b5) (w 0xa40dd405b8982 0x35dc01780c30b46 0x103c0e9402f80b6 0xbc2618b0280b7)) (q (w 0x63c477402f8186 0xb6c3bd887283df 0x30c49180f8843b 0xbe07d84c1005e) (w 0x1fea07cc15b0ff9 0xe6443a40fb9ab6 0x231c0e9888682b7 0x218c0e9885a85ab))))) (q (q (q (q (w 0xa60148a8a85b7 0x30fa1e8c39f005d 0x17a468e43d58a2a 0x13061d08b5088a7) (w 0xd22014c3d10051 0x108404b802901ea 0x2a2a014c02f083a 0xc61e880310986)) (q (w 0xa4018816d089d 0x2841fc4029805e 0xc60508208805f 0x25ea04bc0a107b1) (w 0x2842a442098142 0xf460508a6e8693 0x1a9a1ecc0a114e9 0x28400643f98142))) (q (q (w 0x2e050800a801b 0x2d0a2a1c0a10e65 0x28460745498142 0x162e0508bf68abf) (w 0x10522a5c0a10a95 0x2845ce44158142 0xbee05082fa8b1b 0x2be22c7c0a11339)) (q (w 0x2845fa45918142 0x4c605081308b47 0x55a2dfc0a114cd 0x2841d441578142) (w 0x3a605080e88753 0x24f20d9c0a10365 0x28463346818142 0x11d605084748d4f)))) (q (q (q (w 0x2d9236fc0a116e9 0x28453e47338142 0x1d860508ad48e6f 0x23922aac0a10aa9) (w 0x2843a547678142 0x1dee0508c108e97 0xe323c2c0a115d9 0x284092438d8142)) (q (w 0x2de05080b6824b 0x53a3d9c0a11769 0x28428c414f8142 0x1f7605087e28a33) (w 0x9c213ec0a104f9 0x28403142718142 0x1f8e050885880c7 0x10aa404c0a110a5))) (q (q (w 0x2842b8442b8142 0xf7e05083de8ae3 0x26da17cc0a105f1 0x2846a848278142) (w 0x11e05080469093 0x355a050c0a10329 0xc5a0cac17701da 0x24cc083485388b6)) (q (w 0x12a42cc42d0206 0x26d42ad8811094a 0x220c40548698f6a 0x125c1ab85f290ff) (w 0x1e3c37e86690ffa 0x102c43444978ff6 0x12cc43f84970722 0x125a2f9c80b0c46)))))) (q (q (q (q (q (w 0x17cc40088270732 0x142429b829b0fae 0x17a400086230cd2 0xe4c24b43999016) (w 0x296c1f5873b11b2 0x1074027883b089e 0x149c31183991006 0xe6640585e90002)) (q (w 0x338224bc39710bd 0x2bba2f9c89d01da 0x1f0a39dc3c3078a 0xe6c3ff482789b6) (w 0x21a6650889c9077 0x2f4443fc55f1941 0x19ac64887c29107 0x1c9438087690c1a))) (q (q (w 0x3b4344879b0e56 0xf0c1e283c1077e 0x22c607087c29127 0x1a2245cc89d19c2) (w 0x184c3b687291162 0x22c61e183c5054e 0x324411483311629 0xcc644487c30612)) (q (w 0xec245fc3a10ffd 0x4465c30904a6 0x152c096815491af 0x147e238851e82ab) (w 0xc2c1d8827305cd 0xf0c1e28a3691b3 0x1aec374833091bf 0x3b4344872b0e02)))) (q (q (q (w 0x2022198cca1113a 0x227a344c58112ee 0x22c4026889d1752 0xf141988689054e) (w 0xe4c0ad824b0786 0x144c4df8ce08663 0x227c44e812101da 0xf04344862f1942)) (q (w 0x160419683310786 0xf0c1e08a4691c7 0x10ac076886891cb 0x83c12b8cd902ca) (w 0x1a5c35d82a70676 0x227c19888470ede 0x237c3b68aeb11ca 0x18942a5486991c6))) (q (q (w 0x43429087e1121b 0x227c20e88690216 0x237c3b68aeb11ca 0x5e4450486991c6) (w 0x152c39b82410fc2 0x11244bc83e1113a 0x107415b852100e2 0x25b2471c3c3077e)) (q (w 0x1bdc07683eb19a6 0x4ec5d48139113a 0xf0c1df88e30216 0x1f0a09dc86910ea) (w 0x224c44448e382f6 0x191436b8bc11152 0x1bdc069800d0b5e 0x1e8c683806913d2))))) (q (q (q (q (w 0x2c040b1817111c6 0x1e6c293886910ea 0x1f8439586bb077e 0x1c944de8513021e) (w 0xf0425980ed19c2 0x224e09d889f0786 0x1bdc0698ab30019 0x238c3d18d0700d2)) (q (w 0x1f0a006c52702e2 0x9041c7888911ae 0x1f8444983eb001a 0x1c044de8513021e) (w 0x33843cd872b0e4a 0xf041df84b301da 0x21a443a83310786 0x1e4a006c13b113e))) (q (q (w 0x22a44508c8f0a5a 0xf0c1e0858b07a2 0x32841c78be7099e 0x574006889d07ce) (w 0x4ec44f886910ea 0x1f82034c83b001b 0x18ec0ac889f08ca 0xaf405d80c50e2a)) (q (w 0xc434d88a9012e 0x73c08982390476 0x27cc16c8aad041e 0x160417183c10b3e) (w 0x1ffc1d0806910ea 0x277447540bb801a 0x160434d82fb0b5e 0x1a62062c5d90baa)))) (q (q (q (w 0x11dc450889f0a5a 0x15c40198389101a 0xd5c17a80c50396 0x17542eb88a91012) (w 0xe5444480bb0b9e 0xb8c1e183c10742 0x21d42c0800d0ffe 0x2ee458806980d2)) (q (w 0x17542c58bd10fa1 0x1b7c45040d39942 0x149c06988a90a5a 0x22745d4889f0a1a) (w 0x2bac1e183c10176 0x1a603488df0eda 0x17542c589ab0fa1 0x1c943b4873b1152))) (q (q (w 0xf0c1df84cf096e 0x21d205dc89d114e 0x343ff80690736 0xf0c1e0833e801b) (w 0x43e47288be80d3 0x4ee2e6810b1505 0x7d20acc5a50ca9 0x1604317423b83c6)) (q (w 0xcc627a8ca085b3 0xcfe1e183bf0b11 0x211a232c5810c6d 0x13d600688a30bd2) (w 0x162606384831491 0x2b0c08789bf0be5 0x18de52480c1113e 0x227c39289bd021d)))))))) (q (q (q (q (q (q (q (w 0x13d424084830be6 0x43c31b82d0821f 0x1bdc06383a10ffe 0x237c2c082e103ce) (w 0x13d40ad876d09ea 0x43c39488b8821f 0xf422f9c9c502b7 0x1e8c67e88a117ce)) (q (w 0x17cc04880870ffe 0x1d0c27a800d1146 0x328426783e7021e 0x24624b800d82b6) (w 0xb62087c39f0ffd 0x56e006885f073a 0x211a24bc827096d 0xe7c42f44f5873a))) (q (q (w 0xe5c0ad45f3801a 0xf7a0adc00d10be 0x18de006885f0f1a 0x1a603489bf067d) (w 0x138c514878505cd 0x1ffa19fc58115c2 0x5c41cf8847145a 0x1a4450857b073a)) (q (w 0x24443a833f1152 0x18dc4538ca1113a 0x3442f83911112 0x145a034c15b113e) (w 0x2460e782b1102a 0x13d2034c68900d1 0x228c006885f0bd2 0x125c44e406980d2)))) (q (q (q (w 0x33b20adc3c3077e 0x27140ad449786aa 0x362c3988071131a 0x6141e183c111ca) (w 0xe4444485f30ffe 0x138e450800d10be 0x42c27ac6250d4d 0xb946ba81610fc2)) (q (w 0x2ea40ad872b0d76 0x614271889f083a 0xe4444485f30ffe 0x21d4450800d10be) (w 0x56e006885f072e 0x22a42ad80390fc1 0x183439d85730ca2 0x2734380876b099e))) (q (q (w 0x239409087350e62 0xf0c1e283c1077e 0x3442f83911112 0x15ca01cc15b00d2) (w 0x2ec1f083bf8e6e 0x56c13e80691526 0x227c01c810e80d3 0x9f445384b300d2)) (q (w 0x217c0ad839710ea 0x1ccc4bc4039801a 0xe444e80699942 0x211c0ad85e91146) (w 0x36006885f073a 0x203201cc5810695 0x11ec49740bb8b02 0x7d4137844c821f))))) (q (q (q (q (w 0xe42c08b5102b7 0x160417b82d084df 0xbdc390434b83ea 0xf0613781f50b02) (w 0xd2c1e0813f0909 0x7d42c083431012 0x1fb209fc00904de 0x1c841c485bb079a)) (q (w 0xeec158886d10aa 0x160409f80610ee6 0x9bc0fa86d70406 0x1b3c48288aa80c3) (w 0x12c39786770d6e 0xe7c0b885270ab6 0x1a6c22d857b0cfe 0x73c11c82d100e2))) (q (q (w 0x188415c844d0b82 0x1e1c0da83c70446 0x160452b8b2d072e 0x9bc0f283910072) (w 0x15ca09fc06103ea 0x186c168865b0262 0x16042d8863505ee 0x24434d41318406)) (q (w 0x4fc17e82f7067e 0x1b5c0fa85810262 0x6d2048c06104de 0x1b92098c7210572) (w 0xe7c33a85630312 0x202450887870ae6 0x4c4048859f0686 0xe413781e500c2)))) (q (q (q (w 0x25a01cc58103ea 0x16041a1806187c2 0x20242b940918072 0x160404887150686) (w 0xf8440680968123 0x4c601c85db0b02 0x4fe1f08417012d 0xe409886a30ee6)) (q (w 0x1dcc09f80388263 0x88a0c4c581101a 0xcc44583970012 0x1e1c0fe825d025e) (w 0x100c1f287ed0c0a 0xe42c083cd17d2 0x62411e85c10262 0x7a097c0bb0122))) (q (q (w 0x5a40b8804b0482 0x72c3268b290af2 0x9ac526839703d6 0xfac21f813107b6) (w 0x1e1c4848097176e 0x112c038858107ce 0x6242e08039025e 0x19320b4c0bb0122)) (q (w 0x1dda0dac1cb0b66 0x1e1c2ce81b50e96 0x116c31682d0836b 0x6d41358169149a) (w 0xfac1f3844b176e 0x2ec097809712ee 0x4c40c485c1047a 0xe62c080390122)))))) (q (q (q (q (q (w 0x57a048c5b10655 0x240c0b040bb96e2 0x4c62388096825f 0x5a607a80f112e9) (w 0x4f6290804f0279 0x21aa098c1310b7d 0x5ec3fe41898ec6 0x6d60c087c10f42)) (q (w 0x363a0f2c9190e09 0x2c8a0ccc1991202 0x7f6006852b0a52 0x27aa11cc5810d35) (w 0x56430d41938326 0x25c4048a5482b3 0x176c20b8772847b 0x9762c086b9047a))) (q (q (w 0xfe2135c5810c51 0x16040048481020a 0x239c1dc8880820b 0x9be474889510d6) (w 0x202411e84730991 0x4145db81b6847b 0x160411e834304d6 0x2ccc436800a820b)) (q (w 0x12bc428400b8b02 0x2c5a88845097e 0x106c10f821b0442 0x8f41a1826b0012) (w 0x2e12e81050b02 0x9a40f581c90e59 0x186416888eb056a 0x6dc24082bb0c2e)))) (q (q (q (w 0xd0c13581050016 0x2e12e8581047a 0x223c446852d1591 0x86e1cd880a820b) (w 0x1b8462789c5006d 0x96412983b10df2 0x25944eb422180e2 0x8840c4823d82c6)) (q (w 0x6261d2874510d6 0x86e3e7817d0435 0x8862b8861f1169 0x346a12ec4d90add) (w 0xa0459342698a7a 0xac646684b304ee 0x295a15dcbc71795 0x1acc0b042f787ce))) (q (q (w 0x23a440589fd142e 0x273c21a858685fb 0x285c41882fd0292 0x7cc35a89a30d5e) (w 0xa543f588e91556 0x202c0b088f30df2 0xa5417e8233074a 0xe940b088f30df2)) (q (w 0x24b447b41499016 0x1f3c4058393112a 0x4e409681350216 0x95c50e423390d6) (w 0x42c51c8d7504a6 0x24b43f588811016 0x4d444a89fd0272 0x8ca14ac001025a))))) (q (q (q (q (w 0x2e4457f4233873a 0x21ac45982a701da 0x414a83911402 0x202c05f810b0466) (w 0x31c09c8881026a 0x2fe09a812d19ae 0xebc1d681f30da9 0x292209ac7010d2e)) (q (w 0x2e7a09cc483017e 0xe5444a41f3872a 0xa5648983b28467 0x2ff217ecb410f9d) (w 0x1dbc2e4835f0d2e 0x184c3f583e911d2 0x15f435380970692 0x22040048c450bde))) (q (q (w 0x145423c845b0272 0xe5c440434b817e 0x29244bc834a86bf 0xa9c05f8cc1083a) (w 0xac209cc1391102 0x233404387ab0306 0x202c28a85470896 0xa02158c2e30742)) (q (w 0x5ec48784cf0ae6 0x116c3d588b30f9e 0x22cc1d0880b01da 0x1d34120434b88fe) (w 0xd2c28a82b119ae 0x202c23f88b308b6 0xb9405f87190742 0x181c54942b19952)))) (q (q (q (w 0x86c1a5c45b056e 0xe3c44a839b1016 0xe5c435847f1166 0xe7c09c886a8437) (w 0xadc049821b0562 0xf061588009000a 0x4e610d82b10271 0x225466b8a5d0291)) (q (w 0x16441f083910d4e 0x1c4042852710d6 0xadc66081391526 0x11e410d83c1083a) (w 0x5f42064139817e 0x29220a4c30901ba 0x125a05fc0bf0272 0x1dfa09ccb2112e2))) (q (q (w 0x3c4005421b934e 0x249c0c5856a8563 0x11ec06a84b08783 0xc4453f813f0c42) (w 0xe6c4738501078e 0x15ac47485270456 0x1de4460800919b6 0xd044c9873d0782)) (q (w 0x22cc0028b5107b6 0x33341cf886b0f9e 0x2fc01c88cd0562 0x160401c88cd03e6) (w 0x2cda06ac0bf0742 0x2254153872b0612 0x9dc1ca88811702 0x1f3c1cf839b10d6))))))) (q (q (q (q (q (q (w 0x230406a88b308c6 0x2b5c0a241f3817e 0x133c115c2a70612 0xe542bd8881112a) (w 0xf06435819b0736 0xf020c9c3090325 0x2fc460839f04ee 0x7cc46687cf01aa)) (q (w 0x2cbc09f41f39166 0x4fe0ce81ab15a6 0xa040c5839b02e5 0x22cc231813f119a) (w 0x7cc05f88c101aa 0x8cc184821a827f 0x34cc43587ab030e 0x22cc3e7839f04ee))) (q (q (w 0x3540f9813f0fd6 0x2df422d8ba0827f 0x64c44a41739586 0x1dbc3d583950e02) (w 0xe84000817312aa 0x21ac1cd8881054e 0x35409f80f1073e 0xe206ac7cf000a)) (q (w 0xd5c1af40f1817e 0x345209fc391112a 0x23044408173945a 0x2fc06a818b9016) (w 0x64e1cb8391112a 0x44a388af025d 0x24c4e241f39016 0x2406a8005073a)))) (q (q (q (w 0x12e426a853e8467 0x34d40e9898d0852 0x118c24c80df0d6e 0x220440588c111aa) (w 0x8ca1afc00d0f9e 0x2fc1af88b3005e 0x3c40a0856701aa 0x4cc0c983970722)) (q (w 0x3544058391112a 0x15ec3b085788267 0x2f407488e68327 0x4cc435855b11d2) (w 0x64c45984630f9e 0x15e405f88c101e2 0x22041a68b768327 0x68c35f87aa8467))) (q (q (w 0x69444a83090466 0xa740c981710f9e 0x202c078813310d6 0x262099c0bf01aa) (w 0x1cc38086bb0d56 0x340a285f70e56 0x20bc66f81448327 0x263435a89bd1182)) (q (w 0x4cc513815f0d6e 0xd7e06a880b017e 0x335c1af80691165 0x202c14e80d50266) (w 0x27f40c5435f81aa 0x3541c8889511d2 0xd7c4358397017e 0x33fc4c3418b8266))))) (q (q (q (q (w 0xe4444a89fd1016 0x33fc40543c188c6 0x2b7c0a243c381aa 0xf0c0af86b7131a) (w 0x289c46083c10a4e 0x22544fe80bf1016 0x4cc1af886b0722 0xbe41e8413381aa)) (q (w 0xbe609988b30316 0x24117855708e9 0xd7c43581331166 0x4ce17c85730316) (w 0x165441a40f181e2 0x614516418b9032 0x4fe09f88e885f3 0x124434b862b066d))) (q (q (w 0x336c52c8ac90e8e 0xc5c474813f0a5a 0x29432783971102 0xae417180bf1182) (w 0x202c1c88895030a 0x120407888cd01aa 0x141a09fc7bb099e 0x3cc3dd813f0d3e)) (q (w 0x7f2079c0f10902 0x29fc2bf865907ea 0x241446a88e70636 0x1cf466d856b0d6e) (w 0x614459822911e6 0x320c0c582fe827f 0xc5c12288190186 0xe5c4408313027e)))) (q (q (q (w 0x15ac66d852711d2 0x8a447986f90e7a 0x1f3c07988b30502 0xe4415c8895030a) (w 0x35440580bf1182 0x214a061c0f1119a 0x220419b83450546 0xb45bc834f099e)) (q (w 0x14b44748631008a 0x1bbc4608527124e 0xb635b898d0d6a 0x1cf401682810ad5) (w 0x22cc4668aff11e6 0x233405f8d39005b 0x202c061886b01e2 0xb1c0fe40f381aa))) (q (q (w 0x1cf432b856b19b6 0x1adc47983f1120a 0x2bfc56e8ab90d5a 0x1f3c0bf831101da) (w 0x22cc07988e719ee 0x202c05f88c111aa 0x21ac07888cd01aa 0xfec0fe40f38186)) (q (w 0x19642b58cdb058e 0x23cc482873d0cae 0x57c55c8ad90d6e 0x23344738763027f) (w 0x235405f88c101e2 0x30c43580d51016 0x30c473886b1a62 0x233406a880b1a72)))))) (q (q (q (q (q (w 0x62e07888fb01e2 0x110c4de84270a21 0x57c4c389670d6a 0x5fc27284e90a5a) (w 0x30418b87cf11d2 0x29426784c901b2 0x35440588c111aa 0x120425980f1119a)) (q (w 0x2960c580bf01e6 0xd3c1c088f71129 0x336c29388e9008a 0x23cc3f5873d0ad6) (w 0x5fc06e815f0e36 0x21ac0c580a50f9e 0x202c05f88c10186 0x11607888cd01aa))) (q (q (w 0xf2a052c00d0d19 0x3438640c3801a 0x62e00688f881e7 0x1a0a0fec00d0e1d) (w 0x343434229801a 0x2b600680ac848b 0x5aa189c00d12b9 0x345c5416b801a)) (q (w 0xd7e0068538862f 0x38a00bc00d002d 0x3412340e3801a 0xf06006842e848f) (w 0xc52093c00d024d 0x340914315801a 0xf0e006848e8247 0xfa04cc00d0131)))) (q (q (q (w 0x3403e403f801a 0x8c6006823080fb 0x21620fbc00d03ed 0xcb4029400d801a) (w 0xf1e0ae8676878b 0x2b0a0c9c17b0325 0x215a1e5cca111da 0x35d21e6c41f162e)) (q (w 0x3dc44a44039472 0x109e1f38b128837 0x242138a5f090d 0x22521e6c3cd083e) (w 0x263c57f441f8bd2 0x363c3ce442781da 0x302a217c86b10ca 0x3304661443582e2))) (q (q (w 0x13c1e681bb079a 0x10fe188800c809f 0x281c15482290315 0x28840b742a985d6) (w 0x175c58c82608887 0x11ce1858af684c3 0xc9c44d81970761 0x31dc395883f0e02)) (q (w 0x231c66882010602 0x10ac40484a90faa 0x9f44698243099e 0x25c1ed840504e6) (w 0x190441f420187c2 0x25c10082f10b6e 0x166a100c24307c2 0x270c37682011a56))))) (q (q (q (q (w 0x18c2bc420191d2 0xcd4024833680c7 0x16602c83ae8093 0x11d618480dd0465) (w 0x1f3a23cc9c500a5 0x1cc071447588ea 0xd74116867281c7 0x2a40098126845b)) (q (w 0xf0a054c043020e 0x15bc1fe80130a56 0x1d0c08381030ad6 0x2b6402186e70d52) (w 0x3740bf847d05d6 0x4c08f800c8087 0x57c4a2856b0ade 0x1aa434a8743020e))) (q (q (w 0x2b22006c0dd02fe 0xabc08f852b0c16 0x1a8436c82290186 0x2ac24e80d10d3a) (w 0x41c08183ff002a 0xc52009c2c702fe 0x6429583fb0552 0x25142b5856f023e)) (q (w 0x1aac479874702be 0xbb416380130d4a 0x1e0437386f50cb2 0x5fc06e8043001a) (w 0xe54498401389d6 0x2ae2b384570087 0x331c068c41d009d 0xe841c98c8e824f)))) (q (q (q (w 0x55414d42a98ace 0xc444f488ad038e 0x2044407806501ae 0xe241be8c351416) (w 0xb9c20280a30bb2 0x180c559806b04be 0x202c1c88bc1053e 0x323c02589df0bc6)) (q (w 0x19600085e902e2 0x159c0bf82a9072a 0x81401388948147 0x17a40cb81710146) (w 0x5fc15480650002 0xe5468440278ace 0x5fc1548065004e 0x114c44a40278ace))) (q (q (w 0xe7c22384c080cb 0xf8401240a38736 0x2b2c2318454804b 0x110a06bc57d0b02) (w 0x9c05541558112 0x65e2c088448157 0x97e2b3802708ad 0xaa643981850ff5)) (q (w 0x61640881851135 0x1c9a157cb470775 0x338c19d42c78a5a 0x87e10f8a0485d7) (w 0xa6a18acbd310d5 0x2b621bec5270cfe 0xe86188838981ba 0xe821e1c2a70f92))))))))) (q (q (q (q (q (q (q (q (w 0x252414843a1854e 0x172c3df43fb947a 0x19a1fec885180e 0x20aa1ffc3830b1a) (w 0x21ca190c321064a 0xb7a192c88d0242 0xbca143c289050e 0x2dcc3e7428989e2)) (q (w 0xd8414980010bd2 0xde419c4293874a 0xbce19487b9064e 0xa4c17985230f9d) (w 0xd4149c7b513be 0xbce2b38027141e 0xa6427f891d0f9d 0x277c1c982f30f72))) (q (q (w 0x1b1a14cc567004e 0xe3c00082890bca 0xe94149829906c2 0x1ed4507856713be) (w 0xe4c2324289804e 0xa3c27f42998722 0xa3e19c87cf077a 0x484153852d1411)) (q (w 0xdac1c087bf0faa 0x5c414742f3869e 0x1ed4179856713be 0xa3e1c8806b141e) (w 0x1f5429686231159 0x148c3e7829f05ce 0xa64147830113be 0x2ea43e382890fa6)))) (q (q (q (w 0x9e1ca80270ace 0x2df20a3c1470f91 0x2c2c30183e71a56 0xe4400085e9119a) (w 0xa2601780270726 0xb72147c4c303e9 0x9c144829f005e 0xca013c3930002)) (q (w 0x110410542898b02 0x148c66b829f0ef6 0x5c401385e31542 0x15643bd4027872a) (w 0x9c4ef8abf02e2 0x9c4ef8579072a 0x1faa013c171072a 0x5e6466880b02f2))) (q (q (w 0x6860d0825b0c1d 0x234c3d881831021 0x6ec0dc869a8307 0x143c5cb8a1284b7) (w 0x132c47684cc85e7 0x4a42bc8204864f 0x9c0b8816f0172 0x342402385788173)) (q (w 0x9c0b880b90102 0xfb419384cd16f6 0x3d4005800501ea 0x1e840c387de808f) (w 0xaa443d40818f2e 0x34f401781b48173 0x11c017c027191e 0x11fc096851c808f))))) (q (q (q (q (w 0x6160c288d281eb 0xea0c3c4cf1941 0xee04e809f040e 0x27601389551a11) (w 0x15ec0848afd0101 0x9e04e802702e2 0x1dea040c4a1012d 0x9e04e8171004e)) (q (w 0x13cc1e8843d0075 0x6ac2bd804702e2 0x9c04e8171010a 0x21c0004027805e) (w 0xee0e3825a805f 0xfc25d83f10add 0xbba01fc53b06be 0x23cc3708ae90032))) (q (q (w 0x188c488404781da 0x27e2d88348813b 0x4264958b5d145d 0x1d3a0d5c1df0001) (w 0x51446241c781e6 0x3e607c888e83bf 0x81e44683251331 0x1b5a12dc96119b5)) (q (w 0x1adc1ed890510ee 0x37c09088fd1322 0x1fec0a080128553 0x216c40d887d0c8e) (w 0x1d542fa85a88283 0x117429580f302d6 0xfc425c856b19b6 0x2ae4482898d0e7a)))) (q (q (q (w 0x48435b88f30afe 0x218c42d87f911fa 0x5ae188831d10ce 0x218c42d82a90ff1) (w 0x241452742a982d6 0x23f409086b7027e 0x5ac0a0804b063b 0x10fa154c0370552)) (q (w 0x41c176856b002a 0x47435586e90e7a 0x2b74234872b1326 0x50c2b540158682) (w 0x1aac39e81030152 0x5439589930d76 0xc441a08add08c2 0x2a629680ac802b))) (q (q (w 0x1a4c4c684730971 0xb1c4434103920a 0x14b469a410790f2 0x47c04c414388c6) (w 0x1aec3558309153a 0x21cc40d887d0e02 0x5143ad872b10b6 0x1be404c42c781be)) (q (w 0x1b8408e86a90d2a 0xa9c6408ad90dce 0x223443188790612 0x37c1638829117a) (w 0x33446198a868133 0xc9e3ae87f8858f 0x1b2a19cc10710f5 0x21e21afc1dd014a)))))) (q (q (q (q (q (w 0x183c30682a708c6 0xdae48588ba86c3 0x6be64083a7035d 0x16437c80470625) (w 0xd5c1538ae7183e 0x2a429380b286f3 0x13644318817015a 0x263408181de8167)) (q (w 0x9ee4c6827b03bf 0x48446e81f7130d 0x136426b80ed08c6 0xe961e2899f0bc2) (w 0x231a059c0b310dd 0x223437e83b911b2 0x3b43ad827b118a 0x6bc60f43a7878a))) (q (q (w 0x6be38086e90d2e 0x2e8a1e2c9d91869 0xf462d28659122a 0x1d2221ec0ed1acd) (w 0xd5c40f443f817e 0x136431180a914b2 0x203c07681428883 0x110e4cf84d903de)) (q (w 0x203c39c89731015 0x3b43ad44478ffa 0x91612283dc88a7 0x210443186eb0fb5) (w 0x11562aa857487bb 0x4ac1fd88410fb5 0x133c167412b86ae 0x2314185819488af)))) (q (q (q (w 0x22120cac8630fca 0x24aa22ec85b0c8e 0x2d214ac52d052a 0xbb42b783f10042) (w 0x1b843a184bb068a 0x1bfc246853b023a 0xee42ae80bb0df2 0x2d626c830b06ae)) (q (w 0xfea230ca4f11b9 0x17540ab446986aa 0xebc0a8800e82af 0x55c1a78383070a) (w 0x30ac51d8b4682a3 0x23bc1ab8a3c870b 0x1f1a239c89910de 0xfea23ec88d02fa))) (q (q (w 0xa7456c447f86ae 0x1f02240c2a7053b 0x236a246c85d0742 0x63c0eb800b051e) (w 0x160409f8989099e 0x14a09fc8e111a6 0x63e06c80ed0016 0x4840c781a9027d)) (q (w 0xe4647413f8616 0x312c18d85a68353 0x15ca147c8c50f8e 0x162c520831b8412) (w 0x168c4bc448f8e0e 0x34e65080d317de 0x1dba248c18700a5 0x183413984979066))))) (q (q (q (q (w 0xe14310834f0d62 0x3144518867f0933 0x21ec67c80ad0a4e 0x15f42ea881b10e6) (w 0x28e224ec05308c6 0x48449a86cf13fe 0x12b45d285608953 0xd3c0ab80cf0cfe)) (q (w 0x1c41298257143a 0x48400085d50952 0x226410387c08953 0x14c231849d0952) (w 0x81e1ce88c301a6 0x103c4c687130891 0x118c49a8d8b0d6e 0x1542c98c72895f))) (q (q (w 0xe74461894f05ce 0x81e10384b386de 0x3b437e834703bd 0x21cc442885b11b2) (w 0x30b43ed41df80a6 0x2b44b485050a4e 0xa9c432899f0166 0x1c440ea804d0362)) (q (w 0x17b412589e50d8a 0x13641d340b388c6 0x12a442e888f1132 0x123c23180d30166) (w 0x1754069805303be 0x2643df40b3840e 0xa9c18589a88363 0x11320efc99f09b2)))) (q (q (q (w 0x12bc03882078eb2 0x118c090815d03be 0x123e26c8452868f 0x21ec29686db1221) (w 0x22146508069099e 0x1b6c4e484a48953 0x57425480530f7e 0x21cc44388850c46)) (q (w 0x5cc47744a58166 0x2adc59e44a99132 0x28b422680710faa 0xf9c0ae839d0002) (w 0x2b0a25fcca1099e 0x1e8422d8d0701b6 0x223c44d82ad020a 0x133c09084bf0162))) (q (q (w 0x1f52058c0691942 0x14c4cc87c102e6 0x129425481210162 0x1c423c40b18166) (w 0x1a5449a892b01b7 0x48443784730de6 0x1f5423f87c0820b 0xab6650801f0742)) (q (w 0x21c4153830b0d59 0x118c09083470256 0x2174084889a8257 0x41415680530256) (w 0x2cc05884a50242 0x16345f780248163 0x16bc14686048167 0x4ae058833e8213))))))) (q (q (q (q (q (q (w 0x2082146c6891941 0x79c3b388cf056a 0x16044f28c6505c2 0x57409583a3051a) (w 0x2294157412b8162 0x160400484211276 0xf842d686d6855b 0x233c15c8721012e)) (q (w 0x25dc4048ca1055a 0xab62c08ae1106e 0xad643d8cf919b5 0xa3215cc0b10559) (w 0x1b450a43478162 0xe42c08cf9056a 0x2ea036c88500a6 0x1b2239c3c7043a))) (q (q (w 0x221c42d82d301da 0xae4029812b0162 0x23bc09f887080db 0x1d9c13885b4827f) (w 0x25c23d87210442 0x25dc632815b07c2 0x16040f382e1119e 0x226414a888e82b7)) (q (w 0x56a138c85d1136 0x4fa0adc0b1068e 0x1b401c8271145a 0x56c000834700a6) (w 0x1b615c812b0162 0x23144468d0b16b5 0x12cc058c5e10baa 0xcfc03680d300a6)))) (q (q (q (w 0x1a414788ba8257 0x307c4838652827f 0x180c2fe82730b4a 0x2414329415b8c46) (w 0x19bc2cd878f0b4a 0x9c631185cf0b7a 0x241460f8ab50ca5 0x19bc3c8878f0e02)) (q (w 0x188c1ab815b0b9e 0x4fc0298be302b7 0x231c43c8357118a 0x1b4446812b055a) (w 0xe9c5f180528257 0x218c462887901a6 0xf4209fc06d0256 0x2dbc62b84cf03ae))) (q (q (w 0x61c54c428f9942 0x231c1ab840d0b4e 0x218c1858879027e 0x1b444688c50256) (w 0x1e94084882a827f 0xa3402981950166 0x21e40ae81130746 0x4fc036812b111a)) (q (w 0x2d401c88ba8167 0x231c14680531532 0x4ac431813f0166 0x22f443c888d118a) (w 0x230a036c06d1052 0x252a059c5d5070a 0x1b40ae817106de 0x29041388448816b))))) (q (q (q (q (w 0x140c267835707c2 0x323c2bd8a3f0faa 0x5c40be80b50f7e 0x2d6036815d004e) (w 0x4260b8836f191d 0x195c329822d197d 0x1de43c482a50d2e 0x20bc5af82f30e6a)) (q (w 0x9e4447852d09b2 0x207c0138cb708c6 0x2d9a095c6231122 0x4ac2bc87c10a4e) (w 0x21cc44c81091136 0x32dc0b880b5064a 0xb8c0ae847d004e 0x25b2084c2ad00da))) (q (q (w 0x112c224807107b6 0x226401e89a1081e 0x118c05a832510e6 0x42403580ed08fa) (w 0x6a40368027196e 0x21aa036c15d00da 0x33e205ac06d08ea 0x2202084c4cf1942)) (q (w 0x239a095c06d10c2 0x33dc257413f90c2 0x23c40f9418780a6 0x656090815d073a) (w 0x116c289840f12f1 0x1ad41f384cd137a 0x1fc49a8187045e 0x7ea03fc12100e2)))) (q (q (q (w 0xfdc1fa89bd0632 0xd444d089cd0382 0x294114818b06a6 0x14ac0728a1d159a) (w 0x96403c807b0a52 0x2b43ad825304ae 0x14c67b818708c6 0xe74000807f138a)) (q (w 0x233441888d5032a 0x328402940798242 0x1e203dc4cf09b2 0x4ac036813f10c2) (w 0x1fe43088c080f3 0x239a03cc06d00f2 0x341c3a4413f832a 0x2184078813f13d2))) (q (q (w 0x1fc03680790256 0x1fe05a807980da 0x2214169897310f5 0x38c47e40b58212) (w 0xc343b786bb126a 0x4ba071c2a70d16 0x38c18386ad01b6 0xa1402c835306a2)) (q (w 0xe9206dc2a70242 0x118c229804d0426 0x21bc15388d100a6 0x1ebc04389c501c7) (w 0x21bc082866901b6 0x17a400088dd1072 0x3c603c807f016a 0x14ac4b58acd1341)))))) (q (q (q (q (q (w 0x1cf403a807301ca 0x974257875b015a 0x11646508053133e 0x1c8c2fd8817003e) (w 0x41605a81210616 0xf5c095c49112e5 0x219209fc79d0f52 0x14c0ef80ed19fa)) (q (w 0x23cc3a188fd138a 0x4bc37c86ff00e2 0x41409f82850762 0x41605a812102ba) (w 0x77c229897310c9 0x21c42789c500a6 0x2d409080f1020a 0x57403f85e90002))) (q (q (w 0xc2c09540f180f2 0x230445d886307ae 0x1e403680f1118a 0xa9c11a829c81e3) (w 0x416442886f0242 0x12f401084dd0489 0x313c1a2811f0236 0x14c2318aff01da)) (q (w 0x23cc370899300d2 0x206c14283b10df2 0xf1c2938b548257 0x118c07684270f36) (w 0x271420783db00a6 0x1e7c04388ff089a 0xb4c2f480010256 0x3c403f810510b6)))) (q (q (q (w 0x394566412b80f2 0x10447e89a10a6a 0x1be437d88f312d6 0x10ec5b1807500e6) (w 0x1a43ed805306aa 0x17ec40b8841050a 0x17a409081050616 0x3284240801e820b)) (q (w 0x268429a8acc825f 0x1bec072896b0082 0x2ec03a80730df2 0xa141aa843b12c6) (w 0x205c420879d0fb6 0x4bc029897f0242 0x1d609085e9020a 0x118c10384271085))) (q (q (w 0x2714226805307b6 0x1d42f48001010e 0x1e403f812b0242 0x2a64640407581e2) (w 0xec437c80690dc2 0x1fe43188c1050a 0x14c1ed83750f8d 0x1e9c04389c5089a)) (q (w 0xc2c2f4800100fe 0x21e446288c110c6 0x1b403c80f100ea 0x115203cc37700eb) (w 0x81c22684cf07c2 0x17a400081b5010e 0x1f3c1da87bf0242 0x5c4036815d08c6))))) (q (q (q (q (w 0x9c0be8177196e 0x5f43e3807900ea 0x3dc246407580ea 0x106a03cc873064a) (w 0x6d203fc07500da 0x2684000840f11fe 0x1fc035803d0bd2 0x225403c8027196e)) (q (w 0x223419288731132 0xf6036815d00ea 0x1f3a03ac2f71941 0x113c02983db0afe) (w 0x1d242108a2514b6 0x23340228581106e 0xf40368861069a 0x220203cc03d0072))) (q (q (w 0xe403c806d016a 0x2c67b407f807a 0x21140c78029063a 0x114466886b0e8a) (w 0xe403c806d11ce 0x1fc090803d0b02 0x2d603c884e808b 0x1c843d78adb012d)) (q (w 0x75c151828517d2 0x2d44c48ad90762 0x23cc2f486f90002 0x1604437818f11fa) (w 0x1fc090803d00f2 0x21c2fd40bb808a 0x23f455c80a708b2 0x267c4b940878242)))) (q (q (q (w 0x24140ac40e590ca 0x75c35b82a311d6 0x63c4c4892b0d5a 0x14c090858101ca) (w 0x11405d8075016a 0x1b401c858100fe 0x14a022c079007a 0x160445d807507ae)) (q (w 0x218c46288c10072 0xf40368079008a 0x1e6036841b008b 0x136400080870639) (w 0x223c03a80530bd2 0xf401c8581031e 0x225444c8873111a 0x11403c885d00da))) (q (q (w 0xf40ae81a8808b 0xe843e7403d808a 0x17541ce8d24808b 0x1f4a036c3cd083a) (w 0xadc22486010956 0x1e65d48053083a 0x149c2a5821d17b9 0x152c093407f824e)) (q (w 0xe741298000810f 0x149c5cc823102c2 0x21c3f8813d021a 0x1fc443883d11c2) (w 0x2ea4036805309b2 0x107431283cd02ba 0x17ac12b8402816b 0x1f9c09e810d0a4e)))))))) (q (q (q (q (q (q (w 0x188c43d835702ba 0x234c1ce8001010e 0x1e4312806d016a 0x1e601e83cd083a) (w 0x17a41e68cc7087d 0xf403c839d0002 0x4e404387ee80f3 0x2ea4153805301da)) (q (w 0x1e4442886f11a2 0x2d601e841d0c4a 0x40c59386b71719 0x216c5d4805301da) (w 0x49a05dc41d0212 0x42c35640e58692 0x21c435382a70616 0x21c2078c357043a))) (q (q (w 0x3c426c8bdd0aba 0x3de293812681e3 0x2ea4072805301e2 0x107431280790176) (w 0x103205ac0b5007a 0x39402988d301da 0x21ec43287231752 0xf420e8625016a)) (q (w 0x17a40c4407980f2 0x79c2c481b6816b 0x1e42c088570c5e 0x1e601e841d079a) (w 0x14c44d84d900fd 0x10745d4862500da 0xf444788990836 0x1e40ae80f900f2)))) (q (q (q (w 0x2ec015844a8177 0xae01e8079083a 0x15042a783d507f1 0x31c0cb40798b02) (w 0x2ee2c0863b08ee 0x1cda078c625077d 0x107409381058c4a 0xae01e802b021b)) (q (w 0x34f2095c15d191e 0xac095815d086a 0xc2c147402b807a 0x10f201ecca1003e) (w 0x1b8402380a517ca 0xebc02c86f9023a 0x31442884047854e 0x1a2a02cc879078e))) (q (q (w 0x4ae0908247117a 0x1a2a097c2850331 0xdcc24d413f848e 0x1bec48b896b1346) (w 0x3420acc3570df2 0x173c4fa41778a8e 0x61e56f815a82fb 0xeca0c5c4190b1d)) (q (w 0x346407240f781ee 0x2d8c04a856c832b 0x8c437d873f15ca 0x1f6c1aa852f0082) (w 0x10643388170f3a 0x25620e85d50329 0x6560af810b164d 0xa820ccc2e515d1))))) (q (q (q (q (w 0x90c20289dd04c6 0x6de2db83de8353 0x77e18382830761 0xb9a0f9c31303f9) (w 0x7ee5148c75046e 0xc04310817d1725 0x2a1c17880a106ae 0x2caa050c01f10e2)) (q (w 0x131406c81d708b6 0x16c41f28c030b42 0x19940a68d1e82fb 0xedc23884b10bba) (w 0x25c2a4863d065e 0x2b3c5de814d8692 0x13dc0c5855e840f 0x184c310845b0ebe))) (q (q (w 0x81a0c5c57d0c1e 0x6ea103cacf0abe 0x2c14256808f1552 0x23e238875f0992) (w 0x23c31c85b1012d 0x7c40d6835e811f 0x4ae1ae812a8427 0xbba0f1c1e30f65)) (q (w 0xa9c64081190426 0x65648981948427 0x31b2114c39305b1 0x292438b83ef08b6) (w 0x42c18987db0d4e 0x58c0b08d7501d6 0x1d1c39e86bb1326 0x205c029841d01ee)))) (q (q (q (w 0x159c1c8899f10de 0x3cc5f240eb85ca 0x117c1f88021085a 0x118425d856f0ad6) (w 0x33d42b54161921e 0x256c309422d921e 0x18bc12a857d0676 0xe2c116422f8002)) (q (w 0x159c57488f30e7a 0xb94075805301da 0x1074082891e81d7 0x1adc4c684b908b6) (w 0x208c42187db1576 0xe4400f88650596 0xd6c35e423182ba 0x4b43648a3d0fce))) (q (q (w 0x8429281dd0216 0x3b448784bb08b6 0x6b44c686b50dde 0x1adc349843d03e2) (w 0x23241538c0515d2 0x15f409d85248043 0x1074308860f08b6 0x20b432880208277)) (q (w 0x301416683cd11a2 0x13c09d8105054e 0x10f4117824b09fa 0x1adc37787690d26) (w 0x10741538ae90d6a 0x14c075823105ca 0x13640ca40218452 0x4f2075c41d01ee)))))) (q (q (q (q (q (w 0x1c7c082842b0ce2 0x57420e80eb10f6 0xe4442d80ed079a 0x84442822900a6) (w 0x7cc19d40219752 0x9540ed83f1085a 0x10f425d856f0766 0x1bbc349898d0e7a)) (q (w 0x1ad435b88f308be 0xa9c0768ae9121e 0x7c40b0419589b2 0x1a4c4c6873d087a) (w 0x2a9c35b88f3120a 0x58615380ed15d2 0x1f4373874319f9 0x1f608c811d0426))) (q (q (w 0x6400d899505dd 0x16b42dc82888037 0x2ec23580970233 0x2bc4337411d8b02) (w 0x32cc37789a306ba 0x7760b18aa70d6a 0x1ad43a887691775 0x58e153816303ba)) (q (w 0x267c431840b0eb5 0x7762b3815d0722 0x7c6460848f11cd 0x20a4053807d15fd) (w 0x58422980710036 0x38a00dc2a701da 0x17a400d85e109b2 0xe4402981dd03e2)))) (q (q (q (w 0x114473401b8ace 0x231203ec34d008b 0x38e30788c70c46 0x328400f852300f9) (w 0x6e01083910036 0x6e00d85231101 0x1f61c8852310d5 0x239c67b82a90f9d)) (q (w 0x57400085e91182 0x58602980ed0ace 0x7760148b4b05a1 0x1f1c00a83db1a81) (w 0x30040908829117a 0xe4c0b0401581da 0x6c010839100fa 0x1f42c0807480fb))) (q (q (w 0x102c193401b8036 0x5741c8899f10c6 0xb3a03ac0530ace 0x1b9c394844d07b6) (w 0x654038825905de 0x114c41488bd118a 0x1f615380ed02ba 0x230c2778a95168d)) (q (w 0x118c2218d350226 0x403e85e109b2 0x159c0ae83910726 0x8400d807501da) (w 0xf84033407d80a6 0x1c4652844d0c2a 0xe04089890f0a4e 0x117408384630e4e))))) (q (q (q (q (w 0x3b403e88790212 0x5741c8805300ea 0x19e00d85670042 0x24c22485bd0679) (w 0xf2c244800916fa 0x1d61f38391138a 0x188c1888cb10de9 0x23143e388c700fb)) (q (w 0x10dc29685528127 0x24c0908ab115b2 0x1d406c8979081e 0x7c15380d302ba) (w 0x6c01083911942 0xff2049c39300ce 0x34c44386230a5a 0x19c650801f0036))) (q (q (w 0x24c43c88850722 0x88406240678042 0x14b4564860308b6 0x16040fd805f10e2) (w 0x159c4cf80670036 0xe4401082d710c6 0x3040cb401b8726 0x2f5c5a840298052)) (q (w 0x2bfc56e80a707b6 0x16040768021002a 0x159c1c5839100ce 0x56029801b0726) (w 0x3b43df816b0281 0x221443c885b0212 0x5741c88053002a 0x5603385670042)))) (q (q (q (w 0x5200dc39108c9 0xcea00ac0670532 0x114440405f84ae 0x841c8886b069a) (w 0x1ef2022c0010bd2 0x15cc029852716ce 0x219443182d71942 0x19e1c8801f10de)) (q (w 0x1f9403881a500c5 0x22ec311836302c6 0x20a445e88c5118e 0x19ac4694093854e) (w 0x1da42b98a3d172a 0x133c35a85270dde 0x118c229892b1a6a 0x24e07680930242))) (q (w 0xa7c3078b5d1935 0xdfc33d82e70c42 0x175427788c30afa 0xa9c00080ed0126) (w 0x8400a804500ce 0x127 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,16711606407),(3,139104932995288),(5,14429634674),(6,71281879755114352782148243267682295833),(7,1116991675178483832),(8,1139547609419415733),(9,164713282907300581937537245383196120678425),(10,9150454357549111312415),(11,309515236545769524621889232925),(13,118210453422194),(15,14564114486),(16,9150571454993686331423),(17,16711950537),(18,132505648308406),(19,1761313),(20,837769598262763634),(21,136352328269855),(22,338961118836927814842548535442753462722586),(23,9731956782),(24,132506319429812),(25,1044959370579132584),(26,16711590002),(27,14362787926),(28,15101280370),(29,9298275986130812846194),(30,68312241727899903831056443),(31,67797768039999964398932169738355474454),(32,2029580173191316914665725804332656413078970394),(33,106112536551457),(34,614090802156006471748255219743),(35,10505513189215386612906383436994383728851407855634),(36,1414163272303001611),(37,10604134430),(38,284755831075894770665110487071),(39,120960977551494),(40,1139532214645448737),(41,14362820694),(42,76473708761158930228445299),(43,139103052914721),(44,856722215074999740898906423327),(45,61356343022191452939870230),(46,139103389319341),(47,11584821018158558298127),(48,14228750535),(49,15100805262),(50,131954281537600),(51,614084153063998558850926428191),(52,1843415),(53,12214255649),(54,1139543211574247607),(55,34760011924706101771321366),(58,596752993325691531882705109107),(60,5111781310923557702577905604903026),(61,102262702350425),(62,309521584070576429813651939350),(63,343041017529647929168184859921976404934688),(64,121510196510920),(67,14698479773),(69,299610809168213914324107051039),(71,623997043807910885759500517491),(72,9187451436740673716392),(73,5030515482782249018904726791782431),(74,16980517083),(75,14228750536),(76,36225357568351563639451569706118668313),(77,132506252083360),(78,309521584070576447957808644128),(79,1139547610560569563),(80,5111783787104281101001518018379808),(81,8338712035072651903110),(82,1823976541990764550),(84,309519770017737215563647959072),(85,9664471073),(86,284755528881373903497283780640),(87,284755831075917288663247339551),(88,5132063720829403920891712119693344),(89,5132063720829256202814043997839475),(90,74962256072953258880270367),(91,1121520015696437393),(92,8265006138415519318049),(93,986405428866236530),(94,37783396492984790827851801),(95,131956093378672),(97,1805998431794724936),(99,10403078258),(101,2398324453952106733582),(102,9335174030106943537182),(103,139104597450940),(104,14765744262),(105,139104395911283),(106,131952066846832),(107,68609897962403275251048470),(109,139193051902187121781984319479063107679730983541923857),(113,916151800548384033570558787634),(114,16980336840),(116,1121520017105748125),(117,66193153172863779785138198),(120,123709756735690),(121,1824012830304206920),(122,8117553798961654112403),(123,12987494182736882229280),(124,74961665822243225328312384),(125,837756398619541537),(126,136905372328081),(127,14698602701),(128,284755831075917288663650066470),(129,1042382087327481035551121268758),(130,123709890977994),(131,41875103893066900871162440650368221206),(132,1117015865373171770),(134,1843419),(135,1121520566324584562),(137,16980517037),(139,2535600816705977789725482202652727),(140,8892348567556923441266),(142,8892317034113194639474),(145,14942272559708702466054),(146,139103389253832),(147,1802459),(149,36223998337385932362728991461736669190),(151,4169401060404111015953),(152,8154447287109207785622),(153,1080987615492989040),(154,71946777714161043026866710741162213408),(156,29318849468124207614500886),(157,111837223855983586045288498),(158,66499000662538279307149450),(159,2028387053007461865898507810070534),(161,2535585955985303265378411156332566),(162,12618090910408166268950),(163,14429192216),(164,37783174906860529969782809),(165,8154168030943002083464),(166,5132066190060095322362427674722490),(167,9335174025161289031864),(168,792358098851404515620589936672),(169,131951998918686),(170,1017901487387492491),(171,139104395690141),(172,6510963002542203947807878729392159),(173,596724882332046277840820723744),(180,9298127374490807648380),(185,55312968343251016309014559),(186,1008893188419747873),(187,123709756252294),(188,8855446048569004261409),(190,75263602232834937173327927),(192,86871082803233),(193,9298167906337228292129),(194,9298167925029865488417),(195,4888617853993263303116805355560992),(196,614090801749844775826272550943),(197,916152102816773014954374488114),(199,837732206544936983),(200,6369444173129812637842476311650351),(201,1282428976984032725543442498211747406125645841),(203,945858188544196722),(204,10552523946312704720927),(207,9150598470542459920441),(208,4126059831970073725396112846896313674863312930),(211,1080917240037253151),(212,1121528811252670608),(213,136902486597678),(215,71947000857815462659191851700164231190),(216,36225357568351563639451569707863506975),(217,136904298463389),(218,105563720646689),(219,136905372663922),(220,98416089710726),(221,124804368777350),(223,70125962543784709300363351),(224,14905419600110310195234),(225,1117024659654721674),(226,95117554827398),(227,1598832848935682120),(230,129757540262060),(232,131953878057007),(233,27506087995559712257204246),(234,2900067),(238,1017896538175750258),(239,11806425149669825126432),(241,98967590592647),(242,41875550185329618828039415127968317470),(243,15168036999),(244,871582331471090706600543387680),(245,819750800968704134),(247,9298276029016866521177),(250,13288915058),(251,14315123814493904920648),(253,1139543212044009646),(254,1837523629186318408),(256,9298280521615337717847),(258,123158188490785),(259,76473745587107929395822778),(260,139103322218696),(261,1085495068377850032),(262,856729468851143229779579912251),(266,103367400765086945107173401),(268,57123921881760154756759566),(269,284745856257174233466464870422),(270,1135012671697158205),(271,129757070352523),(273,837765199746654346),(275,1116979573369020446),(276,120409476776050),(277,2332702436106670095721047907311638),(278,7139950427542293130232330484629518),(281,39881261899389527615064919489227513878),(282,136352328237113),(284,1135043457620263026),(285,108862993653874),(286,160949132097927575430135726094),(287,93702597957880921314410536),(288,26297162157928485549760526),(289,16712081581),(290,2656650920880624451590),(292,113643491624268673533354039),(294,9150593953747551846433),(301,309514329630174497402702463008),(303,12885696545),(304,16174915770),(306,100067437764751),(307,76170591763467142023053466),(308,309521584070576445756839034909),(309,14429511794),(311,6490995069910590485377454237941792),(315,1080963973643952151),(317,69955653855569445169670854628402978838),(318,16712081633),(320,1080987070233444441),(323,8264938578374802260001),(324,1044935180786401394),(325,9298276029017134923869),(328,11806461178467179749408),(329,616561846531172663645939441688),(331,15100805209),(333,9298167939323516395550),(341,1139544860908757149),(343,111062755410088),(344,118208171499634),(345,102816485367922),(346,7140022266452615480466820164960288),(347,1794190),(349,118210990227606),(350,837769598330101906),(351,837768498751094899),(353,106115086336030),(354,100059182383134),(355,75264524610578171827781813),(359,846816880043695580120248672326),(361,9150449853955188408377),(362,5111707018196975146580953457221654),(363,8043618185727237677083),(364,120409006915698),(365,4422025862299828705672540457263126),(366,131956428505135),(367,1008911880251637793),(368,15168037003),(371,16980517040),(373,17833500702891379806879758),(376,136905574195416),(378,1121528812863340658),(380,37782510941170765541007391),(381,98968060395688),(382,72539681540314476992315423),(386,8458391237142673787398800298926106),(390,61479310120983581664321861974965420066),(391,9150404801458388541468),(394,8855274924974552252467),(395,4132561611054912176172),(397,139103322177736),(399,2028399433919380983149711151349784),(400,9187460435143231373402),(401,139104932995265),(402,8043645209524696244251),(404,1121528811319795827),(405,9187523502581048852648),(408,16711950551),(409,139104932511858),(412,41875225666774144392830268248814780438),(416,12618009843414642122777),(417,15168282794),(418,12617969311018801094687),(420,139103053766856),(421,8080624211638605840415),(422,8855419042361449373723),(432,916141522391061676920597569591),(437,8265123232001669980187),(438,864738961506164759),(439,139104395993248),(444,37361029557394780168056576227783341733437218488351),(446,71334888480496226650529822),(447,1139535513248047272),(452,16926990841650492131721241),(454,139104932995276),(460,8519206292509740666384859980562462),(468,1121528810581639282),(476,96718677800160054364004384),(477,124258371403944),(480,34712057819312087065533747433459632737751801389090),(481,4543559367467640591516067615203354),(482,76473450412155310601125918),(484,136903761928358),(485,981902926334279795),(486,1794187),(492,136904298930380),(494,7018270861774328734662755027959839),(497,14832820429),(500,1067473522573025395),(508,1135043459768008818),(509,299616248522722925113529073690),(511,1139543210299138205),(515,9298140884736309698590),(517,117659959279639),(518,309519768837001462063827255318),(520,181425459003467),(521,1531950),(522,139104932864160),(525,131954281734208),(527,131954280759343),(531,26297162157928485549760538),(533,14698619084),(535,871582331471045670604538036256),(536,9298280537015010918515),(540,8783303496237146274366720655712288),(541,19647221500728248306376718),(542,93695994163116321102151711),(543,1080984316354281584),(544,3894532165485191297845280232661024),(546,1116998266677551168),(547,5030631850959625915637973905571870),(553,284753715345052498620269723679),(555,846816881335075775312286113862),(562,118209715224690),(564,299616248522718419313334919194),(565,132506319544525),(566,3689727158897085054986),(567,120960977199243),(569,41875103907943641952497364479131246614),(573,117112149532786),(574,981890277923102751),(577,120410684416114),(579,8080637785666051260531),(587,1670871199909281824),(588,23112726809653140937742669113510934500290423431200),(589,94905288935630121780789279),(590,23112760260769443291329950372697138338460523249696),(591,8117553800061971415155),(593,9298280541962477658227),(599,284753715345052498618726211598),(601,626472622171562585117550895219),(611,3342435),(617,96718529974000387191210001),(627,132505983983792),(631,139104395731113),(634,120410080518298),(636,8707773033831969702026),(637,1139545412074217688),(638,13557424263),(641,1117016417008943264),(642,819754099772031030),(645,13651113095329869389874),(652,1085495068377948360),(655,990912328974901402),(657,1581169),(673,9298280541962813243507),(677,121510733349021),(679,1135039062661112010),(686,299610809352780439751368302624),(687,136903762043084),(692,309521584070535900715809177632),(704,1859698),(705,1666451723256750181),(706,42041297796418856933272514776873041942),(707,33853944681719847509622818),(709,139104395927756),(710,139103053611165),(715,36574286124867380379582496),(716,7084369466306188484638),(733,1117024664621220008),(739,124258572689581),(745,2398346971400487747601),(751,112713499254954),(755,1135039063399170220),(760,284753715345052498620337020950),(767,1116979575516766238),(772,4584356940863936239962730404036722),(778,837768498281513018),(781,134155586650226),(782,1932094823784398922),(786,1654985),(790,842271545871089778),(791,124259512303790),(793,86441553675610017862246425),(802,16980517033),(804,1135030266030686301),(805,9298239943588489093232),(814,1008905284121591904),(815,13557440685),(830,16624574865262352122691598),(832,98967590625448),(834,8265123215508995792923),(836,16175014002),(839,284754017687187866718277197846),(840,15089887040847405711394),(841,3449143),(842,3514655),(843,3547451),(844,37782916774058281973399612),(851,986399382491603098),(854,26296202859679909463449626),(861,3547423),(864,14794739135668052885538),(865,7505105637502890508614596360028190),(870,26307592238),(871,27808651527870649867649038),(873,981884780364947479),(875,15570878578),(878,596758430023459518457370312736),(880,3383607),(884,3547447),(886,16712081644),(887,3416379),(896,3547457),(897,3187043),(899,9335169526510873321587),(900,225331384312115152915699851293),(901,3219811),(909,3579078226246335963158),(911,1013430327044579443),(912,124259109585010),(913,9150593972441799458873),(915,284755528881373903497283764246),(916,3514711),(923,123709890977992),(924,9150449851754554531870),(929,3514721),(932,1080944184179867760),(933,616562451916671906465533198450),(937,864726316518465559),(941,284753715345052498618726211606),(943,9187577551825502134482),(946,37782326473739374294351901),(948,3416435),(949,3449203),(954,136905372278929),(958,3579439765654531617179110517549393493321203744),(959,11806208973589243494429),(965,16711958729),(972,981903480452620403),(973,27808651550416138681237526),(982,123709756268701),(985,98967590600871),(994,37782916774043986778521632),(998,986399381619105906),(1004,57128644878783260614418486),(1006,76170628652427497673293969),(1009,9298280541962813112435),(1012,1008911876157349921),(1018,113643639274792352479641625),(1019,10670751777),(1028,14564294770),(1033,309514329630174497402702397472),(1038,837749804301860922),(1040,1139534962686836850),(1041,118759470907415),(1042,284753715308100463677694885914),(1045,981883686357368922),(1046,1008886590141939808),(1056,123707273224246),(1060,136904298733725),(1061,55009703852667581214482458),(1062,1139534963089514610),(1078,1121520564311597170),(1087,16711868620),(1089,16712081623),(1093,8338910223695174844530),(1099,136900943093874),(1114,16376283250),(1115,36574286205931623916429337),(1125,96716463893623736394522639),(1132,96723400707105666021908512),(1141,15570616434),(1145,3383583),(1146,37783101264017565484982304),(1150,10551947470165694996502),(1151,13557424273),(1154,3449209),(1158,121510733365405),(1159,26599578134303431016497166),(1160,36574286124867380446691360),(1163,3383611),(1165,1302667),(1167,14765744338),(1168,1558366973212639306),(1170,132506319282349),(1172,12618482721376321060879),(1173,86441553801713007995387935),(1179,86441775180659589822799886),(1180,1135039062660710570),(1183,11437526296992653131814),(1184,11806479192865622130736),(1185,16980222122),(1189,1139543211909562401),(1190,8154325639884241059904),(1192,837705268711596087),(1193,19647258394216945615552526),(1195,131954348638238),(1204,29319808829438023770046493),(1205,3383643),(1207,2842939),(1208,2580767),(1211,16175087821),(1212,1761482),(1214,284752505349182113926925770781),(1217,2629943),(1218,1445686270402805782),(1219,27808651527870649867649046),(1222,3449175),(1225,3383639),(1227,1008911880251736097),(1229,103368987185075084769812510),(1231,9150593984536427307062),(1233,3416445),(1238,1139547609688113333),(1239,1139531116610953331),(1241,18136064257745605194104854),(1244,990912328303599773),(1245,74959267578856266007511130),(1250,1761422),(1251,299616249518986732075724759071),(1252,963872585442344983),(1253,1666466567536140370),(1256,1134992872366907451),(1257,8458391268877788209022059355234330),(1258,117269494144196338226946082),(1260,139104395952309),(1262,16174620839),(1263,123155906691105),(1264,981890277923299383),(1265,15570755719),(1266,139104395583657),(1267,139102986518701),(1271,3383667),(1272,3039553),(1274,37783211994006760236449824),(1275,37783211921949166198521888),(1276,792356585258722879859044245536),(1281,1116979574979878942),(1285,9298275992726473170974),(1286,3088755),(1289,13651153631026661179442),(1290,68311614263863674535338006),(1292,708159737773159663218282725407),(1293,136343804387383),(1297,14698463374),(1301,1666466560019808306),(1302,37782289463144991374442527),(1303,916113412467674390415538610231),(1304,139104597450972),(1305,777520038599202472565867233302),(1306,1589803657770450986),(1309,139104060407989),(1312,16175169737),(1313,123709756645530),(1314,139104597278893),(1316,14698561690),(1317,124255954870343),(1318,1017926228211253386),(1320,1646734),(1324,37783211944481459865616416),(1328,139102986543292),(1332,9335137963375833579550),(1339,1044959370579157166),(1348,136904365695145),(1353,1794246),(1356,8043744286519219970071),(1357,215421213946507966182341214239),(1359,106390084357094681826557981),(1360,123709823656081),(1366,1062973769357050028),(1369,16174620817),(1379,1080962878159519856),(1381,111829881506892948957519927),(1383,139103389311181),(1384,16980394189),(1385,13288857745),(1388,16926990841650492131721238),(1389,13758750865),(1393,14020088512500852293692),(1396,10551929453568162258958),(1397,3514715),(1400,11585046203638290464813),(1402,309521584070549423607439925273),(1407,10551929453568162258970),(1416,15101296673),(1418,11437373169657520209951),(1432,131953609588783),(1433,136904365760681),(1435,1950089428668399638),(1436,86441553801710807428620317),(1440,2398324453952576544793),(1442,123617277192009961460531234),(1443,124806650757288),(1446,14429634643),(1448,1017922379652120710),(1449,445875056015392774),(1450,123709823361169),(1452,1139531116342124698),(1453,72846488039968136470396960),(1455,15237528569424879747159),(1460,1302663),(1472,12618009843415447429145),(1473,12654984380961251581974),(1474,544759813427198308464242081834),(1476,849303339624973870246088081440),(1482,111829918476942290041921591),(1485,113652309244507547402698829),(1490,1679502),(1492,1794263),(1499,1851531),(1504,132506721984657),(1515,15167774855),(1518,309521584070576447957808676896),(1523,1679558),(1524,15168250022),(1535,16980582641),(1538,26296202859679909463449614),(1541,123709756276893),(1546,711622073411887134),(1548,9150404784419448447030),(1549,11806479192865622130720),(1550,9298275991627162722397),(1551,11806479192865622065184),(1552,1121528813534773422),(1554,284753715308032908034016804895),(1556,1117010367546597430),(1558,139102986281117),(1559,136903694672041),(1562,810742502202261534),(1563,864790096045736000),(1565,16712081613),(1568,139103389049005),(1571,139103388950701),(1572,75264524164654729448087584),(1577,614471),(1578,1761485),(1581,75263934283211826116313222),(1583,103367622207080622914215958),(1585,921139219441970303187357958226),(1588,990463861641951598581708914770),(1596,9298140900131283918875),(1597,864791189852258327),(1598,1544798451580813362),(1600,11437499272096421175318),(1601,1121521114201645228),(1607,123158188507169),(1609,94911671369464737698267180),(1612,981871589849776161),(1613,708167595791243854139286085654),(1616,1769687),(1618,16174817449),(1625,123617129618052973334986786),(1627,14362001441),(1628,837769598262911122),(1632,14765744275),(1635,1794183),(1637,132505849667754),(1638,1080981565830078553),(1639,963872581348958266),(1645,12987070831177367224352),(1646,66797763742179984220291104),(1647,15100256345),(1657,1085491218207735953),(1659,9150666047630171045977),(1661,981871590654828571),(1664,1135039057291722886),(1665,132504641462417),(1666,1008911882129981473),(1668,123158188392481),(1674,1499182),(1675,2535600816706162261670369016897568),(1678,1302574),(1681,14698004615),(1683,12765561280206010277919),(1686,8855153307995283177584),(1690,27808651527885493341773846),(1691,8265123235304366096417),(1693,981871586695659553),(1694,105563720744993),(1696,68311614263863674467983382),(1699,8892312527214696603738),(1700,1581102),(1708,11807033199941621514272),(1711,8782716688776668839248514517295126),(1714,792727004046802990),(1727,1139534415279677597),(1733,27506087995559712257204238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a41b583c311a1 0x54033809300a6 0x2f43df40938042 0x21e423180a7910e) (w 0x290410489d8817b 0x2f408985d50c2a 0x21ec0348ca500a6 0x1140338093110a)) (q (w 0x2332022c0150042 0x4033c5e90072 0x2f601c88648127 0x1bbc34982a31465) (w 0x25c35a86b70e42 0x21ec4bb88fd004a 0x63c34488bb06d6 0x24c05e85810072))) (q (q (w 0x841c88001008a 0x6ea00ac393002a 0x17a431780bf198e 0xe4c010c3cd0002) (w 0x34d418288e8804b 0x24ac23181430d6a 0x2f9c43f404581da 0x11402980c187ce)) (q (w 0x21ac1a688c11102 0xe4c00085e9119a 0x11600a8391004a 0x3161f981c703a9) (w 0x118c2298cdf1a69 0x2204034805301da 0x42f4886b1182 0xe4c02280250722)))) (q (q (q (w 0x10ac251891e804b 0x10743128c3b0fc6 0x218c0a18870808b 0x4ac19a414190ca) (w 0x76446386270676 0x183c0d6825503b6 0x504153843d1596 0x1adc37787690d26)) (q (w 0x14c2058c9b0d6a 0x2f04191815d0722 0x333c20581068257 0x220c029812b10f6) (w 0x11400080330afa 0x5741c8839304fa 0x9419485ab0646 0xd340164025802a))) (q (q (w 0xe42f4801b10d6 0x9411483910002 0xea200dc393002a 0x6c01283930722) (w 0x3ec43d4015802a 0x1c7c215857a8037 0x348a012c02702e2 0x23343a480430106)) (q (w 0xf3401285e9017e 0x23a2016c001002a 0x514296872513a6 0x10e2938cf7119a) (w 0x2a843d5817b0f9d 0x23044e385270086 0x17a444088e7069a 0xe4403580ed005a))))) (q (q (q (q (w 0x400a8027196e 0x20e374843c8087 0x23340bc817f0525 0x400a815d0bd2) (w 0x14dc3b240fb8086 0x23043f588e908c6 0x17a444083150257 0xb407d84151092)) (q (w 0x32dc0b880010086 0xb61c88015004e 0x1efa021c41d1219 0xb207dc79f02f6) (w 0x164c549402d8726 0x95433e41419782 0x188c5c2810b00ee 0x60c2a586a70f52))) (q (q (w 0x5040ba80ab049a 0x18bc31280e5008a 0x32dc076815d083a 0xe4403582a7004e) (w 0x39601680150002 0x1a54377805f02c9 0xef202fc6e70dc6 0xc0412a82590432)) (q (w 0x58602f8c81087a 0x5740908d3b06d5 0x3b40b8816082c7 0x1ac1538027196e) (w 0x414f81630722 0x3960728015005a 0x39400a815d13bd 0x540ae801b0726)))) (q (q (q (w 0x3264090806e81cb 0x15e4267829f0a4e 0x5c40ae857b0136 0x1ac0138cb701da) (w 0x964175406f8722 0x94037416184aa 0x96072802d002a 0x940b88cf301f5)) (q (w 0x9600a802d01ca 0x69c049402d8452 0xe4c01280150002 0x160408c402d805a) (w 0x2ec235809680df 0x1bc0b180938b02 0xe440168025002a 0x17c0b082ee81cb))) (q (q (w 0x25c39082a301ca 0x32dc03580ed12ee 0x1bc2c08001004e 0xe44012802d002a) (w 0x540ae801b0726 0xe4c08e8038802b 0x540128391005a 0x6e1a58a48802b)) (q (w 0x960778b531595 0xb643c82b5110d 0x25402fc01512ad 0x27bc09d406f872a) (w 0x3dc3a3873d0d2e 0x114029880f1416 0x17c3fd82a71752 0x201400a804b002a)))))) (q (q (q (q (q (w 0x1be1ca806f002a 0x2b2072c5d50399 0xdfc029837d09b2 0x1fcc07284ef01a6) (w 0x203c2ea8803100a 0x44c02580150646 0x1ed2072c01500be 0x1d603a80d900fa)) (q (w 0x14c03ec4d90151 0x200c3fd87f300ea 0x30540564075802a 0x1d4407888300a6) (w 0x204440187f30726 0xa6c025801512ae 0x54402806f01ca 0x541c882c3072a))) (q (q (w 0x4dc211848680df 0x2b2c07140758012 0xe5402f40e3854e 0x1f5410a88c680bf) (w 0x10741e6813c81cb 0x7aa07dc41d020a 0x85c00041198496 0x4de1258222823b)) (q (w 0xe8a09dc24b0541 0x9b4000415d8496 0x58e2e3800082c3 0xbd20b2c8ff0001) (w 0x92c019416b8496 0x5d656d80008067 0x2d420bcc24b1841 0x92c556417b8496)))) (q (q (q (w 0x60e44b800082ff 0x7ea0c7c24b0c5d 0x357c00041958496 0x69e5448000834b) (w 0x20e3cd030001 0xb8400041cd988e 0x156125805483b3 0x29320f5c24b0c11)) (q (w 0x92c53b41f18496 0x79e0f3800083e7 0x20fdc24b08c9 0x87c00040fd81fa) (w 0x85614380008427 0x13e210bc24b0511 0x92c05142198496 0x87e4f280008147))) (q (q (w 0x2ca110c24b05b1 0x92c01040b38496 0x88e27e80008043 0x32da000c0a10001) (w 0x282c5ca40a1804e 0x5060a0818e8453 0x1bc291894b1015 0x2834329422f802a)) (q (w 0x2f040a085a50d86 0x282c2f480ab1016 0x203c26c822f1022 0x20146a4806f0142) (w 0x5402587fb054e 0x202c2d58bc08283 0x1bc0a085e90156 0xe5400a88051a92))))) (q (q (q (q (w 0x15f4565858080df 0xe4400a82c28157 0x328401b406f80de 0x1ba0a0c4cf09b6) (w 0x75c4d9410d821a 0x8c627d80ce845f 0x30d4383837b0b16 0x1bc00a811309de)) (q (w 0x22dc3da423780be 0x1a44018037048f 0x1bc00a8391021a 0x5440782371416) (w 0x9f41ca80150096 0x54161806f00be 0x48c0e040158722 0x1be04682b680bf))) (q (q (w 0x1bfc324874301ed 0x1fc44e8877f0aba 0x5450c410d8616 0x572091c0150ffa) (w 0x347409141c1802a 0x8de68e87fa8247 0x2bfc00c81ad027d 0x13a09fcae9087a)) (q (w 0x6b620e8cc70a9e 0x2c42125c0151a09 0x6ca074c17101d2 0x28b4460419b8336) (w 0xc2412d424d8bd2 0x323a12bc2810f9e 0x3a469e425b802a 0x9762de844a81d3)))) (q (q (q (w 0x2bc2131c3090711 0x2232136c317122e 0x1f1a0a1c88f0286 0x25c424d41498292) (w 0x5260a482719256 0x171420785cf0d31 0x3b40a142798b9a 0x9c43e342838ffa)) (q (w 0x5261538148850f 0x1efc66780e10671 0xa2643d82e3006e 0x1cac18480e1166d) (w 0x39646980e50faa 0x31ec146c4db0e4d 0x3b4347428f8f82 0x33a149c7fd111a))) (q (q (w 0x3842064295869e 0x260c58a42998612 0x34743fe429d875a 0x25e40918036853f) (w 0x2012091c2e3083a 0xb8c40285ff088e 0xa8668e80150056 0x88c0bb42a580d2)) (q (w 0x102c2c24177883a 0x203c01b855b1406 0x8a44f883b88553 0x200c23182a91022) (w 0x203c171803702ee 0x33ec23487d68553 0x1fec3fe82a901f6 0x54015880f0b32))))))) (q (q (q (q (q (q (w 0xa8617182a50542 0xa82152c105009d 0x2e0c62f42a19a3a 0x10e0218cc08553) (w 0xab600a8c8f0541 0xd5c08b876b0731 0x45e40788110452 0x200c08b855b1621)) (q (w 0x203c2cc80a102ee 0xab469e87fd05c6 0xa8400a802b0ff6 0x1b7401b41179a3a) (w 0x15a440885d501a6 0xb8c407859900f6 0x5401587fd0ff6 0x55c1c18c3482ef))) (q (q (w 0x15a2114c113043e 0x166411488110bfe 0x20143fe82e3101e 0x20442ea86dc8453) (w 0x25a150c4d90ad2 0xaec66581310a3e 0x24fc19a81d7041e 0x42c67d86e1122e)) (q (w 0x86c1fd86f901b2 0x8a43eb83550efe 0x203c2cc82a1006e 0x201415387fd05c6) (w 0xf1206cc80504be 0x4c6089855b043e 0x124c276843304d9 0x15a44fa89f70df2)))) (q (q (q (w 0x204450583b906ae 0x203c2f687b50262 0x6f46494131854e 0x29436586d1047e) (w 0x1b8448b893f003a 0xfec37c81150222 0x1f5c1aa877f0436 0xa9c3f9880f0262)) (q (w 0x6040e38502803b 0x36400e802702e2 0x203c2cc87fb0ffa 0x45c00a802b05c6) (w 0x1df42b4401d9a3a 0x231c07082a8814b 0xa643e940d98faa 0x17c44a640e191de))) (q (q (w 0x31ec61b84e113b2 0x44c33482e30f82 0x4560e8801c8223 0x45e00a841f0039) (w 0xf9c22680890385 0x54015815301aa 0x292a044c01d0bd2 0x12dc055824903ae)) (q (w 0x264c4f78905127e 0x4c637c86fd0dc2 0x1c0c0ea82510201 0xa441d8835113aa) (w 0xc2c15384630262 0x60603787488263 0x33dc09888c100ea 0x3544668089006e))))) (q (q (q (q (w 0xb8c2f4883111aa 0x54015801d02a6 0x239a044c117022a 0x7404481bd8bd2) (w 0x2e2462f88c08113 0x133c3d687cf04ee 0x86a0e1c55b1afe 0xb8c0e187eb04ee)) (q (w 0x9ba0e1c5e90616 0xdc0e188e9014a 0xb8c18585e900d2 0x54015801d02a6) (w 0x45c0448115054e 0xb72044c01d037a 0x5400e80a584be 0x15c2bc41c38112))) (q (q (w 0x6444a0421b82e2 0xd5c38086e90d2e 0x87e2be818e8323 0x1dbc285860f1182) (w 0x86c474864b0322 0x70c08a82a70bd2 0x224050801d0616 0x22600e81bd022e)) (q (w 0x44c32289d9186d 0x1ba44f781a0822b 0xd641ae87470e7a 0x22343118a5919b6) (w 0x207c0698ba91136 0x45208bc2a71122 0x25444680ad0a4e 0x45603d8015103e)))) (q (q (q (w 0x68620e812909e9 0x1104134888d0fbe 0x45c01b81151136 0x74171888f00f6) (w 0x1ff444c88730112 0x44208ac0150056 0x22641718645046a 0x10ac07841118ace)) (q (w 0x3c6034871f083a 0x3c444688b70f81 0x44408bc89b0c46 0x226408a8069006e) (w 0x22400a82e310e6 0x25424e88788223 0x45600a819501a6 0x149c296812710f1))) (q (q (w 0x45444386231222 0x2214169887b0212 0xa5419a4109802a 0x24fc30782550c42) (w 0x1be4370891713de 0x83208ac2a711b2 0x1db43808aeb02a2 0x23142318acb0ede)) (q (w 0x4540698095006e 0x42408881950afa 0x49e171801d0112 0x5401581771009) (w 0x184c0b48b4c82ef 0x134c37c89ef1236 0x5a456987b082d3 0xf4267857d0ad2)))))) (q (q (q (q (q (w 0xa9c1718ca107ce 0x684463403d8616 0x23840f7810d0262 0xb8c01b88d3107a) (w 0x12d43b78a12821b 0x4342b4840d0322 0xb8c185803d006e 0xf600e8177054e)) (q (w 0x204c66d824f1469 0x32845d484cf118a 0x4a4353410d86ae 0x82c32f81368263) (w 0x2a4c13385931996 0x4c4037804f1376 0xf3420e818f0c4a 0x12401241318a12))) (q (q (w 0x1be4073876f122e 0xa9c60d840d0322 0x17443e2402586ae 0x1c0c079869113aa) (w 0x15b2024c74f0ea2 0x1e2460f80e78782 0x1db44f787010e86 0x1240ea80e30ede)) (q (w 0x135c01283070606 0x231414580ad09a2 0x23bc08680370262 0xf441c88dd11a2) (w 0x424153812702ee 0x74088808905c6 0xdbc0ce8054807b 0x21e423180a70093)))) (q (q (q (w 0x1fec03480f1006e 0x7400a802b05c6 0x45202ac089007a 0x362053c1950afa) (w 0x33740c340e38616 0xdc071862306ae 0x154053806901e2 0x22400e82e30616)) (q (w 0xda02ac03d0222 0x203c034804901c2 0x44401e8055110a 0x7400a802b05c6) (w 0x76c177403d8112 0x97c447405581de 0xd3c0ab8684814f 0x94412a83ab0676))) (q (q (w 0x25445d82a70202 0x1dbc38086970e46 0x97c04a88bb0156 0x740ca857d014e) (w 0x22401e824b0142 0x22ea070c2e3002a 0x1dbc517860f043e 0x97c46986230322)) (q (w 0x29c15380a10616 0xf400e824b01c2 0x97c46840a7802a 0x29e01e8015014e) (w 0x195c070cb5f0ef1 0x221c26785270c46 0x1242bd857910f2 0x221416987fb01e2))))) (q (q (q (q (w 0x7400a802b05c6 0x29c01e80a102e2 0x162c2bd40e38112 0x36405040ef8e0e) (w 0xa5c32b40d98616 0x36431181910f06 0x28408b830b01e2 0x250206cc17101de)) (q (w 0x149c5af86f9046a 0x15e44628273099e 0x23bc078809b0af6 0x38c07780d91132) (w 0xf40b880a1014e 0x7400a82e30112 0xac68e804a803b 0x7aa01ec01d002a))) (q (q (w 0x1604135800b0562 0x72c2dd82168113 0x222c24282bd079e 0x17a406a818f032e) (w 0xac02580890b02 0x16040ca809b802a 0xf6171801d007a 0x12c171809b1a39)) (q (w 0x26e00a802b003a 0xcc0e582bd0471 0x24c1fc85ad0906 0x12c68e85810176) (w 0x32e2049c0150056 0x22d430d80330192 0x165c32c86210b4a 0x5ea053c4d90b02)))) (q (q (q (w 0x32604b8b6907c2 0x1d044828235014d 0x223426c852d19b6 0x22401b888f1136) (w 0x54015804b1a3a 0x241405340d98126 0x21e4016852d0e82 0x22401b887b110e)) (q (w 0x54015804b1a3a 0x11ec15e402d8126 0x188401988b50396 0xc2c12486570b4a) (w 0x12c044803709b2 0x1c8417180150056 0xba2053c01d0b02 0x1c0437483b104a2))) (q (q (w 0x1c8415180a70f06 0xac0258d1d0b02 0x29e1858015003a 0x29c064c9770191) (w 0x12c1718d1d0b02 0x29e00a801d0056 0x245c19a825505d1 0x1c8437c82a30dc2)) (q (w 0x234c06483570772 0x364185802d014e 0xac0258d1d0b02 0xb8c00e809b002a) (w 0x11ec01d402d807a 0x18845b4891b116a 0xeba053c35713ee 0x1be439e878901ce)))))))) (q (q (q (q (q (q (q (w 0xcdc108805e81b3 0x1b8448b8055066a 0x36426b8cda80ab 0xc1c18180550e7a) (w 0x122c39082a3014e 0x234447783570192 0x221444c883911ba 0x24c01688c50516)) (q (w 0x22401b85810136 0xac025803d1a3a 0xb6171801d002a 0x347401682210071) (w 0x7400a802b0096 0x75c2d288ea805b 0x31c051816e80bf 0x16040b88155000a))) (q (q (w 0x28c5b4882c8147 0x324390802902aa 0x34740b8858104be 0xb400a802b0096) (w 0xa6171801d0136 0xfe424180790af1 0xa401c80bb0126 0xb40b88027007a)) (q (w 0xaaa00ec2e3003a 0xdc4be87df0aa2 0x5443982e3040e 0x2b62014c01d0c7e) (w 0xa4016c3250ea6 0xa600a8873054e 0x10ac01b80990f81 0x442678ad110fe)))) (q (q (q (w 0x73461b80290602 0x741718015034e 0x1dbc35d81228053 0x1f7c0858b58807b) (w 0x116c01b897d0d5a 0xb8c01e86130316 0x5443982a7003a 0x21cc153802d0afa)) (q (w 0x10ac332402d802a 0x183c0c58621135e 0x21cc153801d007a 0x7a201ec57d002a) (w 0x1cf40a0887f02ea 0xb8c3e0863311e6 0x2bc01b4079911a 0xc0401e888d00f2))) (q (q (w 0xa9c014857d005a 0x740ae88730ffa 0xaba014c2e3002a 0x27c195402d883a) (w 0x69c016842b135a 0x74567815d039a 0x21fa01ec2e3002a 0x24e00e807995a2)) (q (w 0x26630a8c251055 0xdc00a8ccf0361 0x20a40ef830c8137 0x4843b486f9117a) (w 0x1ab437186e106a6 0x26c1538c81053a 0x3b411980990582 0x193c1718093006e))))) (q (q (q (q (w 0x73400e81a70cd2 0x102c26d85f08133 0x200c03c80370f6a 0xa401e80990ff6) (w 0xb8c00a801d02ba 0xb42158010807b 0x7340d38acf003a 0xb8c00a801d02ba)) (q (w 0xabc231805a805b 0x26a02dc6151056 0x4426789e108a6 0x24c01b80ed00b6) (w 0x740d382e3002a 0xb43da8301039a 0x57401e83010612 0xb601482e3002a))) (q (q (w 0x542af817d0299 0xfb40d5403d803a 0x3d44f381bb168e 0x10641098a3b027a) (w 0x57401e85db0a9a 0x15f41718015003a 0x13c312834880b7 0x57420e82230127)) (q (w 0x1d7a04cc2e3002a 0x157c3cc89ad0102 0xf8c51d40818c7e 0x74040c0810bb6) (w 0x2914250875e813f 0x157c3cc80970c7a 0x74051c11d1286 0x2ee1f381aa814f)))) (q (q (q (w 0x29c5a340c7803a 0x19ea04fc09f018e 0x30141a7807104ba 0x163415540a7853a) (w 0x133c2d884530fca 0x29c18080110cc6 0x18fc04d82a70272 0x26404f803701da)) (q (w 0x740ae8029005a 0x30b2008c2e3002a 0x21e402c84631242 0xa9c51580a680b3) (w 0x69439a876f00b2 0x103c01b80ed0afa 0x27c08e85dd0b92 0x5740148099005a))) (q (q (w 0x1832053c2e3002a 0x1dac6318145092a 0x118c3988771131a 0x21f443c80590d82) (w 0x16611286691036 0x1644f0846303a5 0x103c05383070606 0x193c2ee811d0b92)) (q (w 0x27c01b80ed0afa 0x574014802d0132 0x1661718015003a 0xc3204dc2e30135) (w 0x20a41a983510ed2 0x35c14e86e3117a 0x193c04d82a71902 0x27c01b80ed0cd2)))))) (q (q (q (q (q (w 0x6ac1ed81ed05c6 0xa9c63e40a7803a 0x1884267809b059e 0x29c18086630cce) (w 0x2d1c2d981ab07b6 0x27c01b801100b2 0xb8c00a801d02ba 0x264016857d0052)) (q (w 0x2ec0518b468023 0x1ca44cd40298102 0xdc05584630eda 0x443fd88030052) (w 0x740ae802d0132 0x1f22008c2e3002a 0x54447836b04c6 0x201404c887b054e))) (q (q (w 0x4600e8bff0022 0x862014c015083d 0x153420c867f08de 0x15f401e402d8bb6) (w 0xf600e8015040e 0x1d42f480d50301 0x3474016803d00b3 0x7fc0a7402d8022)) (q (w 0xf62d9859d0b36 0x1f3c66682770455 0xa42f488811182 0x347403c82e3006e) (w 0x1d6016801d0022 0x3544e2816d0795 0x1f3a03ccd1d0bd2 0x2b2c3b687291702)))) (q (q (q (w 0x17a444088c108c6 0x347403c80370afa 0xb8c008802d00ea 0x2ffc0088d1d05ba) (w 0x5412f4011803a 0x15c155402d8022 0xf203ac63f040a 0x15c02e407995a2)) (q (w 0x7403a80790cba 0x15e01680150022 0x9c64780591a39 0x201202cc0150022) (w 0x118c2f48d1d009a 0x15c2be80591176 0xb443d88cd054e 0x745ff80110142))) (q (q (w 0x1ecc5f4831a8023 0x15e2d88208805b 0xb431f89ad0cc2 0x1a02016c3d9007a) (w 0xd0c0bf8a3b034e 0xb601685db0aae 0x73402e80570065 0xf62019c02d0392)) (q (w 0xf64d68a3b0bb6 0xe1a02bc3d90ae5 0x290c530805b0252 0xcc00a80570e3e) (w 0x442a2803d05c6 0xf640484059803a 0x18f420c809700b7 0x1640e48a4513ce))))) (q (q (q (q (w 0x7400880150a8a 0x16c104405985c6 0x16e5a3803d0aae 0x4402b80230411) (w 0xcc40084057803a 0x115c2b9405d803a 0x540ae81ab07b6 0xdc1b0876d0e52)) (q (w 0x155c2ed86790c42 0xcc2be805900ae 0x66c00e82e30022 0x155c0e58a61070e) (w 0x74019805b00ae 0x174008801505c6 0x155c20b89e68067 0x46008803300ae))) (q (q (w 0x6b2019c3570669 0x4400e80450022 0x1fec05c819880af 0x4dc2e44059802a) (w 0xeba02dc3cd083a 0x4b42b6821d0bf2 0x23cc00d86f90e7a 0x21cc02c87fb0172)) (q (w 0x265a02cc87b002a 0x157c04740438086 0x288c2c9843080bb 0x17241118161009e) (w 0x15c2f3841d0856 0x179c02d801d0022 0x150c28d40758022 0x6a41e440798946)))) (q (q (q (w 0x1e424f8519038e 0x1742d586ed0b7a 0x7437680748103 0x52c0028486811f) (w 0x4ec13285650232 0x129c1e4840913ba 0x1e424f851909ce 0x174040808f0b7a)) (q (w 0xb8c00a80750b56 0x15e02b8011003a 0x10642e481610895 0x3fc1f4405d80ae) (w 0x16c02b805d00eb 0xeba02bc05700ea 0x11442fc81fd168a 0x2b42b684d709a2))) (q (q (w 0x97c02dc52d03be 0x1cd44b587010e7a 0x21e429684630a1a 0x21cc440887b110e) (w 0x4400a881b10fa 0x1d6141889a80bb 0x20444638c791049 0x200c3f9805a80f3)) (q (w 0x9fc09f405b9016 0x2012040caff069a 0x307c183808100b6 0x1dac37c85831836) (w 0x245c34a87430d26 0xd5c19a86f30de2 0x4400a807500f2 0xb8c01b805d054e))))))) (q (q (q (q (q (q (w 0x83c34082c11a3a 0x4400e8939034e 0x2bc463405b80ae 0x23d402340799022) (w 0xde4309803f08ce 0xc1c39587470ede 0x2a6414e81af0606 0x230445e88031052)) (q (w 0xd5c15382e3006e 0x202c47a8496807f 0xfc138852d0156 0x15f415382e3006e) (w 0x9c445d404786ae 0x1d403c8047100a 0x15f415382e3006e 0x5402d8d1d008f))) (q (q (w 0xdc207805d0022 0xcd2040c05705c6 0xa6c1ab850d12de 0xa9c41281210ffa) (w 0xa6c30e408f88c6 0x15f4055804d0eda 0x118c047820f0b8a 0x34741538d37030a)) (q (w 0x54207805d0102 0xb8c01b80570022 0x264c4948ae88103 0x15b43a3873d0d76) (w 0x261c08f846d08a2 0x44144408f81da 0x92c00e887f0123 0x1ff434b80328133)))) (q (q (q (w 0x118c055804d0ede 0x347403c80471a6e 0x15f41078099054e 0xdc04085c30b92) (w 0x74171801510fe 0xce00885e700ae 0x231c076846305a9 0x254409740819022)) (q (w 0x221c43c879f0a5a 0x54439888110f6 0x10441bc871c8133 0x22f446388031052) (w 0x794402409b9182 0x118c120409f802a 0x2f9c038809b07b6 0x16c1dd844b0582))) (q (q (w 0xdc0238075034e 0x74171801518aa 0x27c04c8417084a 0x4402b803302ea) (w 0xfc1bc84c680b7 0x22f446388bb1052 0xfe17180371182 0x5d46848d1d00b5)) (q (w 0x202a019c033002a 0x225447488c1145a 0x540e8805b8bd2 0x36204fc0110137) (w 0x135c181830700aa 0xa9c05684d1004a 0x34b2012c52d06ae 0x9401b89c5011a))))) (q (q (q (q (w 0x225406a88e91182 0x7442f4883111aa 0xb8c00a82dd013e 0x15600a80a50022) (w 0x242019c0570066 0x74019888300ae 0x52414d8c48811b 0x1b3438581d500f2)) (q (w 0x15c008801500ea 0x7444180370bda 0x23415382e30066 0x5407e8d091a3a) (w 0x312203ac01d0066 0x39444d40918a5a 0x31ec296828c813f 0x28e447888d0f82))) (q (q (w 0x1f243e587b70049 0x27c05182990f8e 0x220c0468037054e 0x15c00882e3002a) (w 0x9603a801d0066 0x2140f9825d0dd9 0x16ac6478d090c0a 0x540198075004a)) (q (w 0x1f7a012c01d05c6 0xa9c00d8017025a 0x2244447889b053e 0x4400a8873103e) (w 0x9420e8223038a 0x4402c4017879a 0x4b409c87f08067 0x6e408801b01da)))) (q (q (q (w 0x6c3e2835711e9 0x19cc0d787908037 0x234c402835701da 0xcc153801b1192) (w 0xdc05f8527002e 0x21fc68e81c5009e 0x17242ef82230b9e 0x7417183cd083a)) (q (w 0x5e012811d0022 0xda00dc0c10039 0x2234296801b051e 0xb8c00a888f1136) (w 0x23a019c0170022 0x17426b84d1081e 0x1fec01b8463015a 0x14b40ba8d1d10fe))) (q (q (w 0x21ec44388790132 0xb8c40d887d1102 0x15e00b8011003a 0x1c0c4c384d703ed) (w 0x754090845301da 0x231c03c881108c6 0xfa02cc2a711c2 0xa9c138829d0606)) (q (w 0xfe1ab82e3006e 0x200c14d846304f1 0x47402c8357007e 0x11c1718037004a) (w 0x5c00d80570066 0x2012023c0150022 0x4402388d3007e 0x6c02b8033002e)))))) (q (q (q (q (q (w 0x8402a40179a3a 0x7412180170037 0x10c0e24017804a 0x10741e682231a3a) (w 0x7400a80450036 0x6e00b80250022 0x359439a81d70105 0x8543fe802f1a4e)) (q (w 0x3474296846305be 0x21cc447889b111a 0x5c0508011002a 0x86012811d0036) (w 0x3b41b5822f1ac9 0xb7c10a8805005e 0x92c08e80a1002a 0x1fa446983571a3a))) (q (q (w 0x54010824b054e 0x6c00b80250022 0x5c1218054802f 0x5e00d8025003a) (w 0x13c0b3815d0445 0xf6408285210aee 0xcc400a871f083a 0x544a888728037)) (q (w 0x12f408d82448043 0x1be4479899302be 0x32c1d8801900e6 0xa140c98b4109be) (w 0x11cc05b879f0f7e 0x206c01180ed0042 0x4400a887310fa 0xdc00d887908c6)))) (q (q (q (w 0xb8c00e80170662 0x109a00cc881046e 0x1342988533018a 0xa4c2318453064a) (w 0x224444d888d0ffa 0xcc401b8011002a 0xb8c00e80170036 0x5943d84021854e)) (q (w 0x204404080db081e 0x20f447088e9118e 0xcc401b80110c9e 0xb8c00e80170036) (w 0x1ed2012c0190042 0x840128299050e 0x5c00d8331006e 0x6415382e3003a))) (q (q (w 0x860e880199a3a 0x6c008801500b5 0x64171801d002e 0x17a409540258042) (w 0x8415380250336 0xcc401b80110032 0xb8c00e80170036 0x8600a80e88033)) (q (w 0x1f743f5818d0f55 0x19468e819b0bd2 0x5400c81710042 0x7400b801b0022) (w 0x5c00e827d05c6 0x5d408780968023 0x79c0ec8099103a 0x1e2c1718333035a))))) (q (q (q (q (w 0x17a40088581003a 0x58c04b40179102 0x774005810f0e96 0x60c0f381d91a02) (w 0x2e2c0878b035a 0x4400e83330052 0x17a4474401985c6 0x5c0058019049a)) (q (w 0x742c08333035a 0x5e008804b05c6 0x17a447482571181 0x22416e81d1083e) (w 0xccc00a81ad0016 0x44171801d0b02 0x6b401c4017802e 0x742c08333002e))) (q (q (w 0x25a00bc01105c6 0x26004810f03e2 0x73c1e985e702fd 0x65c44582bd090a) (w 0x6b43c5800b0012 0x5c01385810666 0x5e00882e3003a 0xd40188809036d)) (q (w 0x740088581002e 0x5e1ff8c368023 0xac0088d150ff1 0x21c200ccd1d002a) (w 0x1f6c3808551183e 0x10bc142843b0e8e 0xadc038802f0f3a 0x1074111804f0a4e)))) (q (q (q (w 0x26b4282401b90d6 0x69c3c581cd0b1a 0x1fe441182da803b 0x328401b886308c6) (w 0x212a012c011003e 0x94207844f07b6 0x328443282d7006e 0x217442d87f90036)) (q (w 0x96008801f002a 0x1da4061857d18d1 0x135c2688429003a 0x1b3c6c580410d6a) (w 0x1c40178937095e 0x219c3278669004a 0xdc23182d710ca 0x6c00f8ca110c6))) (q (q (w 0x5442e885b0ff2 0x307a00ec0110032 0xd5c29688f502b2 0x6c431801d10e2) (w 0x216c43588650ff2 0x3454008801510ba 0x2b40a087bc8037 0x347400d401d8a5a)) (q (w 0x6c199800a8037 0x1aa005cd150032 0x4400580199a2a 0x7c011831a8017) (w 0x2c00a87f90056 0x25ac21c401b8022 0x21c41ee85370e6a 0xe4431801f0036))))))))) (q (q (q (q (q (q (q (w 0x21743fc80fb0056 0x21043ed885b002a 0x44005806900a6 0x4400c8d151a3a) (w 0x30ec1c680008017 0x216c00a885d0016 0xac16240018022 0x345400880150002)) (q (w 0x2cc2000c0110032 0x54a005c0010022 0xe7c00080150056 0x101c68b40198016) (w 0x12c0698ba91022 0x1f5c24c8a308037 0x2b44b4852706fa 0x1b42be80b108c6))) (q (q (w 0x6c02981950baa 0x17a4405880500f6 0x43f987f90096 0x203c3fd87fd0022) (w 0x342012c0150056 0x2a45ee88030a4e 0x14c012881106ae 0x202c402807b0036)) (q (w 0x1fcc3fe804b0bd2 0xac000880f0ff6 0x12cc3fc401b802a 0x54015804b0022) (w 0x2044501815a8053 0x202c03480530052 0x1fec3fe804b0bd2 0x540158001101e)))) (q (q (q (w 0x16b403f8406805f 0x20444f1835717ba 0x2014012801b00f6 0x12c2f4880b005e) (w 0x1ff43fd880f0002 0x5401580110ff2 0x9600a8c8f0037 0x2b8a017c5e90001)) (q (w 0x149c1ab8b5f0f12 0x15e440884cf1006 0x94014857b01e2 0x203c025802f1016) (w 0x5401587fd0ff6 0x6e00d80a102e2 0x345a005c39f0015 0x25402788710a4e))) (q (q (w 0x5442e806f083a 0x21bc03d801b10b6 0x27c44fc40258022 0x1884559834f0c1a) (w 0x28c405981570afa 0x21c429387db032a 0x2a405684630a5e 0x3284029802510c6)) (q (w 0x5442e8001003e 0x44437807b102e 0x93c09a8746804b 0xd5c4098cdb04ea) (w 0x8840ca886310e2 0x217400080250b02 0x1ec433885b002a 0x44432801110de))))) (q (q (q (q (w 0xe7c00d40198032 0x30a42b440198032 0x15ec024819f10e2 0x400f85e910d6) (w 0x216c00a885d0036 0x96008801900d2 0x4401282210179 0xe7c00c85670002)) (q (w 0xe7c43740198036 0x1fdc00d80110032 0x200cc0110036 0xbc440401b8382) (w 0xa620e8092804b 0xae00d80150835 0xa043e780df0eb5 0x94017880b1182))) (q (q (w 0xc01480c100a6 0x10fa018c0190036 0xc00083cd0bd2 0x2302019c0190036) (w 0xbc46688e905f2 0xac01980310002 0x960008153004a 0x108443f81b91115)) (q (w 0x21b400483bb082e 0x16041108b330f16 0x6c0018001004a 0x316c17f40098032) (w 0x320c56381e1185e 0xafc21089e7005a 0xf401781330e92 0x8c00d80030412)))) (q (q (q (w 0xa92011c0090032 0x6400d8003083a 0x4011809a8007 0xc01c80090006) (w 0x5464780038012 0xe00c80030042 0x640018bff0089 0x272466781068013)) (q (w 0x50a011c05310f6 0x802012c89b06da 0x220c029802b8bda 0x1c4528402d8032) (w 0x351c1908953058e 0x1e9c302824304e6 0xd5c3e380df0ba6 0x8c012802d02e6))) (q (q (w 0x220c02985ab1876 0x6c001800117fe 0x2600480150032 0x5aa00dc2610719) (w 0x400480238d12 0xa6a004c0030032 0x2ffc4088c49008a 0x243fd804b0ffa)) (q (w 0x260018019002a 0xc004827d0031 0xc010825b0007 0x2600580038032) (w 0x218a005c01b0031 0x21c40118091008a 0x217400c80010016 0x2194008885b002a)))))) (q (q (q (q (q (w 0xc1cf80090022 0x413e80088003 0x4400187f70032 0x223462f87c08003) (w 0x223c54f889a8007 0xcb400040099132 0x461c780008017 0x200ac2b30001)) (q (w 0x18b4000401986e2 0x861cb80008037 0x2012c4130001 0x1f34000402d8736) (w 0xc63ec8000805f 0x2019c84d0001 0x249400040359882 0x64dc8000807b))) (q (q (w 0x2262005c00b0025 0x2ce444640038006 0x14f45ee401390ba 0x21c43ed899f10ca) (w 0x944176403f90de 0x10606e83090196 0x2d6a021c5e90049 0x1ff406988011406)) (q (w 0x29a439c85d50022 0x54c0088113019a 0x348c0144047804a 0x12620f80248053) (w 0x13e5ff804d8022 0x17a4020c0410f9d 0x9457486b70d26 0x94c17e4053806e)))) (q (q (q (w 0x13c02985e904b2 0x11c01280c117fe 0x13c00880f8809f 0x9406980b500d2) (w 0x1f7a029c04f008e 0x4c5598a41002e 0x9ec03b86b70f42 0x22342318445121e)) (q (w 0x13408985d5012a 0x3b40278011004a 0x4e0238053006e 0x11c02780b50049) (w 0x314c38440178026 0x54423187ef0482 0x23cc37c88d9118a 0x260c6ac404d95d2))) (q (q (w 0x286c12c825305da 0x6432180ce80ab 0x2acc520800f012e 0x3e2ea87af174a) (w 0x3c185898511b1 0x134038807704b2 0x4c00b8113012a 0x13c029803701da)) (q (w 0x2cc2007c025008e 0x3c00f8025000e 0x4e021886a800f 0x243c1a78231133d) (w 0xdc008885d12a6 0xc433f40179942 0x21944cf80ad0a4e 0x5a00cc037102e))))) (q (q (q (q (w 0xb9c23182731046 0x10c435809510c6 0x328401b80070ff2 0x6200bc00f003e) (w 0x21ac2ea8a410636 0x1c401488630086 0x7c0038ca1002e 0x1a4c0204007801e)) (q (w 0x30401b8ae90d6e 0x942f488950312 0x5e02a80f8801f 0x225200cc0711389) (w 0x17a412c825305fa 0x3e008800f004a 0xc2406e871b0015 0x226c46388d311de))) (q (q (w 0x133c41e88e10faa 0x1f4c296809c8017 0x8f406e86d3028e 0x133c00580f91436) (w 0x2ea40348ca11106 0x2e003800f004a 0x133c0bc89cb05e1 0x8f2014c463028a)) (q (w 0x114014888d13c2 0x1ad43b480ed004a 0xa657486b7131a 0x226c0f7810311dd) (w 0x2600487de8063 0xd9426b84d101b1 0x20e446e822d183a 0x8f41858723061e)))) (q (q (q (w 0x189404380310012 0x3b4012841d01e2 0x2ba4479873d0d6e 0x8f2004c0370052) (w 0xa400480031436 0x3b457486b7131a 0x3c012800b006e 0x6fc0564003800e)) (q (w 0x1e543db852d0eea 0x28c5a087c70f92 0x16ac61d80450056 0x5a004c03704fa) (w 0x23ba005c02501e2 0x5e44d88d30116 0x2234447807d1131 0x22c4624029903e))) (q (q (w 0xf6c3cd402b9176 0x1c4225844d081e 0xa2c1858a9a8063 0xa401584630062) (w 0x1f7a00bc0ed002e 0x1e8423187090346 0x18c2078055111a 0x2400580170896)) (q (w 0x94c00c803701da 0xc038807704b2 0xe003800f004a 0xa004c1f90ca5) (w 0x54c01240038022 0x1d5c5cd400b8006 0xda40fc8cb30b0e 0x244433686530592))))))) (q (q (q (q (q (w 0x14f44d1890517ba 0x3dc3eb873f0e82 0x282c407808709b2 0x1143128801100a) (w 0x1fcc20e8ba901e2 0xc0038811100e 0x2442007c00b0bda 0x133c505880f0e72)) (q (w 0x220c00888050536 0xc00380691942 0x1ed200bc00f0016 0x201414d80ad0282) (w 0x5c40080070fe6 0x66001800f1006 0x9f45058247101d 0x200c00b88010032))) (q (q (w 0xc003800b001e 0xc7a005c0130007 0xd9c48285970012 0x1d0429e836506d2) (w 0x3dc3ed803f01be 0x30644cf808701d6 0x1074022862510de 0xdc4388867102e)) (q (w 0x26432801f1942 0x2194004801d10c5 0x328401b8871102e 0x2bd43de4009803e) (w 0x3c443787db10c6 0x21c4004827d1082 0x2c00f8ca1006e 0x8400380030ff2)))) (q (q (q (w 0x7a003cc8f0007 0x1cc44c683450042 0x1124231840f0a1a 0x149c2a3840108fa) (w 0x15e469e8503099e 0x5c4003857b01d2 0x4400180a1004e 0x1ed411387f48013)) (q (w 0x14440880e1101e 0x6d45018b550a4e 0x34f460581b31006 0x2840b887fd000e) (w 0xb400880090006 0x440485748007 0xe40b88d3d0a8e 0x17c32c40018006))) (q (q (w 0x264c374877905da 0x35041ed83410e56 0x5ea003c4db0b02 0x4941f08be903c6) (w 0x16044108721006a 0x260018021004a 0x6c17d83eb0475 0x240198bb7006a)) (q (w 0x92004c0030b02 0x2e001802103f6 0xc00485810359 0x8f437f88ca801f) (w 0xa044608309001a 0x19c3e788d51062 0xe40248b310bd2 0x3c20580250096))))) (q (q (q (w 0x3600180210016 0x3400180230049 0xf8439b8038801b 0x1a2450a888f0ae6) (w 0x17a444a8581000e 0x94005803709c2 0x3740068899046a 0x1f04001802110ba)) (q (w 0x2f5c01d40078ffa 0x160420e82b7005e 0x182007c3cd0006 0x9400d817b0e42) (w 0xbea009c0030042 0x1b5c0fa80150406 0x4c00283eb1116 0x3c5db803d12ee))) (q (w 0x17a40c4800b0b02 0x840068009004a 0xc0258003000e 0xc0008c8e8007) (w 0x11005a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u39 := (R u103 Z1958 103)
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
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3970,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u98 Z1827 98),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z331,Z4061,Z331,Z331⟩,Z1199,Z2106,(R Z3229 u128 128)⟩,⟨Z584,Z1394,(R Z2272 u76 76),Z3619⟩,⟨Z785,Z1542,(R u117 (R u115 Z2525 115) 117),Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u117 Z1069 117),(R u117 (R u103 Z1894 103) 117),Z2965⟩,⟨⟨(R Z404 u104 104),Z4085,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1229,(R u98 Z2148 98),Z3417⟩,⟨Z634,Z1424,(R (R Z2326 u111 111) u125 125),Z3697⟩,⟨Z817,(R u127 (R u95 Z1599 95) 127),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3903⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4017,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1114 82),(R u98 Z1949 98),Z3007⟩,⟨⟨(R u65 Z446 65),Z4129,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2200,Z3491⟩,⟨Z671,(R u95 Z1476 95),Z2356,Z3760⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1666 1) 34),(R u117 Z2736 117),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4039,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,Z2070,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z522,Z4151,Z522,Z522⟩,Z1337,Z2233,Z3572⟩,⟨(R (R Z748 u31 31) u47 47),Z1513,Z2377,Z3820⟩,⟨(R u115 Z952 115),(R u115 (R u103 Z1778 103) 115),Z2793,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u98 Z1840 98),Z2912⟩,⟨⟨(R u103 Z341 103),Z4065,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1211,(R Z2115 u97 97),Z3321⟩,⟨Z591,Z1400,Z2276,Z3635⟩,⟨Z789,Z1549,(R u34 (R u18 Z2561 18) 34),Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),(R u34 Z1910 34),Z2978⟩,⟨⟨(R u1 Z411 1),Z4101,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1251,(R u98 Z2157 98),Z3437⟩,⟨Z648,Z1438,Z2330,Z3722⟩,⟨(R Z824 u76 76),(R Z1627 u31 31),(R Z2670 u51 51),Z3909⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4023,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3015⟩,⟨⟨(R u65 Z452 65),Z4133,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3500⟩,⟨Z695,(R u95 Z1487 95),Z2361,Z3765⟩,⟨(R u82 Z906 82),(R u34 Z1720 34),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R u95 Z1166 95),Z2083,Z3177⟩,⟨⟨Z529,Z4164,Z529,Z529⟩,(R (R Z1363 u31 31) u59 59),Z2241,Z3579⟩,⟨(R u95 Z758 95),Z1520,(R (R Z2456 u47 47) u64 64),Z3835⟩,⟨(R u115 Z963 115),(R u103 Z1790 103),(R u63 (R u55 Z2815 55) 63),Z3954⟩⟩⟩,⟨⟨⟨⟨Z88,Z3980,Z88,Z88⟩,Z1025,(R (R Z1873 u39 39) u53 53),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u103 Z346 103),Z4071,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1218,(R u34 Z2125 34),Z3328⟩,⟨Z624,Z1404,(R (R Z2300 u47 47) u61 61),Z3642⟩,⟨Z793,(R u127 (R u95 Z1586 95) 127),(R u98 (R u82 Z2587 82) 98),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),(R u34 Z1918 34),Z2992⟩,⟨⟨(R u1 Z421 1),Z4117,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,Z2166,Z3456⟩,⟨Z653,Z1453,Z2335,Z3737⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1631 u31 31) u64 64),(R u115 Z2681 115),Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4027,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u55 Z1136 55),Z2025,Z3087⟩,⟨⟨(R Z484 u2 2),Z4139,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1306 18),Z2224,Z3524⟩,⟨Z711,Z1501,Z2365,Z3774⟩,⟨(R u82 Z912 82),(R u98 Z1737 98),Z2773,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,(R Z1178 u119 119),Z2091,(R (R Z3200 u61 61) u64 64)⟩,⟨Z551,(R u95 Z1368 95),Z2252,Z3593⟩,⟨Z777,Z1533,Z2474,Z3847⟩,⟨(R u18 Z972 18),(R u34 Z1800 34),(R u55 Z2862 55),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u117 Z1058 117),(R u117 Z1886 117),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z384,Z4077,Z384,Z384⟩,Z1225,(R u34 Z2134 34),Z3341⟩,⟨Z630,Z1412,Z2320,Z3661⟩,⟨Z797,(R u127 (R u95 Z1594 95) 127),(R u115 Z2636 115),Z3897⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4013,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u82 Z1107 82),(R u98 Z1936 98),Z2998⟩,⟨⟨(R u65 Z437 65),Z4123,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,(R (R Z2193 u47 47) u59 59),Z3465⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),Z2341,Z3746⟩,⟨(R u82 (R u65 Z864 65) 82),(R u95 Z1638 95),Z2692,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u55 Z1148 55),Z2031,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,(R u82 Z1325 82),Z2229,Z3553⟩,⟨Z722,Z1507,Z2370,Z3810⟩,⟨Z922,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2783 117),Z3943⟩⟩,⟨⟨⟨Z314,Z4055,Z314,Z314⟩,Z1190,Z2097,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z559 u76 76),(R u95 Z1379 95),Z2261,Z3614⟩,⟨Z781,Z1538,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3858⟩,⟨(R u18 Z985 18),(R u34 Z1810 34),(R u55 Z2869 55),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3971,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u98 Z1828 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u103 Z333 103),Z4062,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1200,Z2109,Z3317⟩,⟨Z588,Z1395,(R Z2273 u76 76),Z3620⟩,⟨Z786,Z1545,(R u34 (R u18 Z2551 18) 34),Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1070,(R u117 Z1898 117),Z2966⟩,⟨⟨(R Z405 u104 104),Z4095,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1235,(R u98 Z2151 98),Z3420⟩,⟨Z637,Z1427,(R Z2327 u125 125),Z3716⟩,⟨Z818,(R u95 Z1600 95),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3904⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4018,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u98 Z1950 98),Z3010⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),Z2211,Z3493⟩,⟨Z678,Z1478,Z2357,Z3762⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1668 1) 34),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z262,Z4040,Z262,Z262⟩,(R u95 Z1160 95),Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z524,Z4152,Z524,Z524⟩,Z1341,Z2235,Z3574⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,Z2380,Z3821⟩,⟨(R u115 Z953 115),(R u103 Z1779 103),Z2794,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3977,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R u98 Z1841 98),Z2922⟩,⟨⟨(R u103 Z342 103),Z4068,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1212,Z2117,Z3323⟩,⟨Z618,Z1401,Z2283,Z3637⟩,⟨Z790,Z1550,(R u98 (R u82 Z2577 82) 98),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1082 18),(R u34 Z1911 34),Z2989⟩,⟨⟨(R u1 Z414 1),Z4114,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1256,(R u98 Z2158 98),Z3439⟩,⟨Z650,(R Z1441 u76 76),Z2331,Z3724⟩,⟨(R Z828 u76 76),(R (R Z1628 u31 31) u64 64),(R u115 Z2678 115),Z3914⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4024,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3016⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R u18 Z1302 18),(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z701,Z1490,Z2362,Z3767⟩,⟨(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2751 117) u125 125),(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,Z1167,Z2086,Z3196⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,(R (R Z1364 u31 31) u59 59),Z2242,Z3582⟩,⟨(R u95 Z764 95),Z1529,(R (R Z2458 u47 47) u64 64),Z3837⟩,⟨Z964,(R u115 (R u103 Z1791 103) 115),(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3981,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1037,(R (R Z1875 u39 39) u53 53),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z347,Z4072,Z347,Z347⟩,Z1222,(R u34 Z2128 34),Z3333⟩,⟨Z625,Z1406,(R (R Z2302 u47 47) u61 61),Z3644⟩,⟨Z794,(R u127 (R u95 Z1588 95) 127),(R u115 Z2623 115),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),(R u34 Z1922 34),Z2994⟩,⟨⟨(R u1 Z423 1),Z4120,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,Z2170,Z3460⟩,⟨Z654,Z1455,Z2337,Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u95 Z1634 95),(R u115 Z2682 115),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u55 Z1139 55),Z2026,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z491,Z4140,Z491,Z491⟩,(R u82 Z1316 82),Z2226,Z3525⟩,⟨Z719,Z1502,Z2367,Z3794⟩,⟨(R u82 Z914 82),(R u98 Z1739 98),(R Z2776 u53 53),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z302,Z4050,Z302,Z302⟩,Z1182,Z2093,(R (R Z3201 u61 61) u64 64)⟩,⟨Z554,Z1370,Z2254,Z3595⟩,⟨Z778,Z1534,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3848⟩,⟨(R u18 Z981 18),(R u34 Z1801 34),(R u55 Z2863 55),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u117 Z1059 117),(R u117 Z1888 117),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z387,Z4078,Z387,Z387⟩,Z1226,(R u34 Z2135 34),Z3385⟩,⟨Z631,Z1413,(R (R Z2323 u111 111) u125 125),Z3666⟩,⟨Z807,(R u127 (R u95 Z1595 95) 127),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4014,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1108 82),(R u98 Z1937 98),Z3001⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,(R (R Z2195 u47 47) u59 59),Z3467⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2343,Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),(R u95 Z1640 95),Z2699,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1150 u31 31),Z2064,Z3111⟩,⟨⟨Z513,Z4148,Z513,Z513⟩,(R u82 Z1329 82),Z2230,Z3559⟩,⟨Z723,Z1508,Z2371,Z3813⟩,⟨Z934,Z1746,(R u117 Z2787 117),Z3944⟩⟩,⟨⟨⟨Z317,Z4056,Z317,Z317⟩,Z1191,Z2100,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z560 u76 76),Z1381,Z2266,Z3615⟩,⟨Z782,Z1539,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3859⟩,⟨Z995,(R u34 Z1811 34),Z2898,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),(R u98 Z1829 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u103 Z335 103),Z4063,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1202,(R Z2112 u97 97),Z3318⟩,⟨Z589,Z1398,(R Z2274 u76 76),Z3632⟩,⟨Z787,Z1546,(R u34 (R u18 Z2557 18) 34),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,Z1905,Z2968⟩,⟨⟨Z406,Z4097,Z406,Z406⟩,Z1242,(R u98 Z2152 98),Z3432⟩,⟨Z638,Z1429,(R (R Z2328 u111 111) u125 125),Z3718⟩,⟨Z819,Z1606,Z2647,Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4019,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R Z1955 u104 104),Z3012⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨Z685,(R u95 Z1484 95),Z2358,Z3763⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1669 1) 34),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z275,Z4041,Z275,Z275⟩,Z1161,Z2077,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z525,Z4162,Z525,Z525⟩,Z1349,Z2236,Z3575⟩,⟨(R (R Z750 u31 31) u47 47),Z1516,Z2381,Z3823⟩,⟨(R u115 Z961 115),(R u115 Z1780 115),Z2795,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),(R Z1850 u104 104),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u103 Z344 103),Z4069,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1215,(R u34 Z2119 34),Z3325⟩,⟨Z621,Z1402,(R (R Z2297 u47 47) u61 61),Z3639⟩,⟨Z791,Z1552,(R u98 (R u82 Z2583 82) 98),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R u34 Z1916 34),Z2990⟩,⟨⟨(R u1 Z417 1),Z4115,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1259,(R u98 Z2160 98),Z3445⟩,⟨Z651,Z1447,Z2332,Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1629 u31 31) u64 64),(R u115 Z2679 115),Z3915⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4025,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3017⟩,⟨⟨Z460,Z4137,Z460,Z460⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3509⟩,⟨Z703,(R Z1498 u125 125),Z2363,Z3769⟩,⟨(R u82 Z909 82),(R u98 Z1735 98),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u95 Z1169 95),Z2088,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z531,Z4166,Z531,Z531⟩,(R (R Z1366 u31 31) u59 59),Z2243,Z3589⟩,⟨(R u95 Z767 95),Z1530,(R (R Z2459 u47 47) u64 64),Z3840⟩,⟨Z970,(R u115 Z1792 115),Z2859,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1046 u53 53),(R u103 Z1880 103),Z2948⟩,⟨⟨Z363,Z4075,Z363,Z363⟩,Z1223,(R u34 Z2131 34),Z3337⟩,⟨Z626,Z1407,Z2307,Z3649⟩,⟨Z795,(R u127 (R u95 Z1589 95) 127),(R u115 Z2624 115),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z158,Z4011,Z158,Z158⟩,(R u18 Z1094 18),(R u34 Z1924 34),Z2995⟩,⟨⟨(R u1 Z424 1),Z4121,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1271,Z2174,Z3462⟩,⟨Z657,(R (R Z1469 u31 31) u61 61),Z2338,Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),(R u95 Z1635 95),Z2690,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4031,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u55 Z1142 55),Z2028,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z492,Z4145,Z492,Z492⟩,(R u82 Z1319 82),Z2227,Z3539⟩,⟨Z720,Z1503,Z2368,Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1740 98),(R u117 Z2781 117),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z305,Z4051,Z305,Z305⟩,Z1184,Z2094,Z3220⟩,⟨Z556,(R u95 Z1372 95),Z2255,Z3596⟩,⟨Z779,Z1535,(R (R Z2483 u104 104) u111 111),Z3849⟩,⟨(R u18 Z982 18),(R u34 Z1802 34),(R u55 Z2865 55),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u117 Z1064 117),(R u117 (R u103 Z1892 103) 117),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z401 u104 104),Z4081,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1227,(R u34 Z2137 34),Z3412⟩,⟨Z632,Z1414,(R Z2324 u111 111),Z3670⟩,⟨Z812,(R u127 (R u95 Z1597 95) 127),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨Z194,Z4015,Z194,Z194⟩,(R u82 Z1109 82),(R u98 Z1938 98),Z3003⟩,⟨⟨(R u65 Z441 65),Z4125,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1282,(R (R Z2196 u47 47) u59 59),Z3488⟩,⟨Z665,(R u95 Z1474 95),Z2345,Z3758⟩,⟨(R u18 Z890 18),(R Z1658 u128 128),(R u117 Z2732 117),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2065,Z3112⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,(R u82 Z1332 82),Z2231,Z3560⟩,⟨Z724,Z1509,Z2374,Z3816⟩,⟨(R Z940 u51 51),(R (R Z1769 u39 39) u51 51),(R u117 Z2788 117),Z3945⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4057,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1192,Z2102,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z562 u76 76),(R u95 Z1384 95),Z2270,Z3616⟩,⟨Z783,Z1540,Z2488,Z3860⟩,⟨(R u82 Z997 82),(R u34 Z1812 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1008 82),(R u98 Z1839 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u103 Z336 103),Z4064,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1210,(R Z2114 u97 97),Z3319⟩,⟨Z590,Z1399,(R Z2275 u76 76),Z3633⟩,⟨Z788,Z1547,(R u34 (R u18 Z2560 18) 34),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),(R u34 Z1906 34),Z2972⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1248,(R u98 Z2154 98),Z3434⟩,⟨Z643,Z1433,Z2329,Z3719⟩,⟨Z823,Z1617,Z2664,Z3908⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4020,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R u103 Z1997 103),Z3013⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),(R Z2218 u111 111),Z3496⟩,⟨Z694,(R u95 Z1485 95),Z2359,Z3764⟩,⟨(R u82 Z903 82),(R u34 Z1719 34),(R (R u117 Z2749 117) u119 119),(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z282,Z4042,Z282,Z282⟩,(R u95 Z1163 95),Z2080,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z528,Z4163,Z528,Z528⟩,(R Z1362 u31 31),Z2240,Z3578⟩,⟨(R u95 Z753 95),Z1519,Z2435,Z3833⟩,⟨(R u115 Z962 115),(R u115 (R u103 Z1789 103) 115),Z2805,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3979,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1023,Z1852,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u103 Z345 103),Z4070,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1216,(R u34 Z2122 34),Z3327⟩,⟨Z622,Z1403,(R (R Z2299 u47 47) u61 61),Z3641⟩,⟨Z792,(R u127 (R u95 Z1583 95) 127),(R u98 (R u82 Z2586 82) 98),Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),(R u34 Z1917 34),Z2991⟩,⟨⟨(R u1 Z420 1),Z4116,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1260,(R u98 Z2163 98),Z3452⟩,⟨Z652,Z1452,Z2333,Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1630 u31 31) u64 64),(R u115 Z2680 115),Z3916⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4026,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u55 Z1133 55),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3071⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,(R u18 Z1305 18),Z2223,Z3521⟩,⟨Z706,Z1500,Z2364,Z3773⟩,⟨(R u82 Z910 82),(R u98 Z1736 98),Z2753,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u95 Z1172 95),Z2089,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,(R (R Z1367 u31 31) u59 59),Z2250,Z3591⟩,⟨(R Z772 u111 111),Z1532,(R (R Z2460 u47 47) u64 64),Z3841⟩,⟨(R u18 Z971 18),Z1799,(R u55 Z2860 55),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u117 Z1053 117),(R u117 (R u103 Z1881 103) 117),Z2958⟩,⟨⟨Z382,Z4076,Z382,Z382⟩,Z1224,(R u34 Z2132 34),Z3339⟩,⟨Z628,Z1411,Z2309,Z3651⟩,⟨Z796,(R u127 (R u95 Z1592 95) 127),(R u115 Z2630 115),Z3896⟩⟩,⟨⟨⟨Z161,Z4012,Z161,Z161⟩,(R u82 Z1103 82),Z1929,Z2997⟩,⟨⟨(R u1 Z426 1),Z4122,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R (R Z2191 u47 47) u59 59),Z3463⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),Z2339,Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),(R u95 Z1637 95),Z2691,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u55 Z1145 55),Z2029,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z504,Z4146,Z504,Z504⟩,(R u82 Z1323 82),Z2228,Z3543⟩,⟨Z721,Z1504,Z2369,Z3800⟩,⟨Z917,(R u98 Z1742 98),(R u117 Z2782 117),Z3940⟩⟩,⟨⟨⟨Z308,Z4054,Z308,Z308⟩,Z1187,Z2096,Z3221⟩,⟨Z558,(R u95 Z1378 95),Z2257,Z3613⟩,⟨Z780,Z1536,(R (R Z2484 u111 111) u128 128),Z3854⟩,⟨(R u18 Z983 18),(R u34 Z1803 34),(R u55 Z2866 55),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u117 Z1065 117),(R u103 Z1893 103),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z403 u104 104),Z4083,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1228,(R u98 Z2145 98),Z3415⟩,⟨Z633,Z1415,(R (R Z2325 u111 111) u125 125),Z3671⟩,⟨Z813,(R u127 (R u95 Z1598 95) 127),(R (R u115 Z2643 115) u119 119),Z3902⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4016,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1113 82),(R u98 Z1948 98),Z3004⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,Z2198,Z3489⟩,⟨Z670,(R u95 Z1475 95),Z2355,Z3759⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1663 1) 34),(R u117 Z2733 117),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1157 95),Z2067,Z3117⟩,⟨⟨Z519,Z4150,Z519,Z519⟩,(R u82 Z1334 82),Z2232,Z3561⟩,⟨(R (R Z747 u31 31) u47 47),Z1510,Z2375,Z3818⟩,⟨(R u115 Z950 115),(R u103 Z1777 103),(R u117 Z2789 117),Z3946⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4058,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1197,Z2103,(R (R Z3227 u125 125) u128 128)⟩,⟨Z571,(R Z1391 u123 123),(R Z2271 u76 76),Z3618⟩,⟨Z784,Z1541,(R (R Z2511 u51 51) u53 53),Z3861⟩,⟨(R u82 Z998 82),(R u34 Z1815 34),(R (R Z2907 u119 119) u128 128),Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
