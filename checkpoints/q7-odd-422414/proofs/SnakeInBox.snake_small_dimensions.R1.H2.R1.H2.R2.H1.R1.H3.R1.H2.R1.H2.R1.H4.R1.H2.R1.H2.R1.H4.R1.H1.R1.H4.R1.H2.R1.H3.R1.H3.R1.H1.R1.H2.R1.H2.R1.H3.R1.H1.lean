import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2532761 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131956428636256) (lf 155655) (lf 155655)) (lf 3288670247) (lf 14564368595) (lf 3277107)) (node (lf 12013756563) (lf 35737416572945) (lf 68725987057755) (lf 3449251)) (node (lf 1269787) (lf 35737953558553) (lf 8855486620552901755048) (lf 138548935098396)) (node (lf 53328528793625) (lf 1876169) (lf 1693419988130267192) (lf 123157516910646))) (node (node (node (lf 11208417415) (lf 15435907174) (lf 11208417415) (lf 11208417415)) (lf 58827831877675) (lf 188022327492630) (lf 3408193)) (node (lf 30238650343447) (lf 92487031319405306755432466) (lf 123709890928797) (lf 95667175669776)) (node (lf 102815008792731) (lf 136901614182553) (lf 925743) (lf 133051511095326)) (node (lf 88521357631633) (lf 1908937) (lf 138554707230906) (lf 12483117114))) (node (node (lf 1269899) (lf 11879686315) (lf 66526963769369) (lf 3490135)) (node (lf 100615582834823) (lf 7852171315) (lf 123709823844512) (lf 10939990040)) (node (lf 8043618171440365453450) (lf 12550758555) (lf 16175136944) (lf 15435874339)) (node (lf 811043) (lf 1679501) (lf 3260675) (lf 16912449600))) (node (node (lf 87970662154376) (lf 3154468879) (lf 136904298930329) (lf 3342691)) (node (lf 84628054144109948558278664) (lf 31339772698647) (lf 1892455) (lf 86871887822876)) (node (lf 1288047087694594070) (lf 103916399599773) (lf 112434676543674628493180980) (lf 117659421818926)) (node (lf 1368103) (lf 133605092925651) (lf 3359007) (lf 131955757547606)))) (node (node (node (node (lf 1335431) (lf 15435874405) (lf 1335431) (lf 1335431)) (lf 3288670217) (lf 14832836821) (lf 3424567)) (node (lf 1220629) (lf 132503030849709) (lf 68725718605853) (lf 3219847)) (node (lf 50029859676187) (lf 35737953542169) (lf 7315742763) (lf 100066161770526)) (node (lf 18143888220177) (lf 1892553) (lf 136905641238713) (lf 12214681654))) (node (node (node (lf 84122371432583) (lf 138553901154406) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 14430134423) (lf 3547567)) (node (lf 30238650327059) (lf 102816485367955) (lf 139103053717661) (lf 117657408552976)) (node (lf 102814874558603) (lf 1116994424628641944) (lf 1974385) (lf 11678277678)) (node (lf 123705863954577) (lf 1794253) (lf 1711436585663037500) (lf 138550948364346))) (node (node (lf 95118293049483) (lf 12685025453) (lf 119311441764505) (lf 3391835)) (node (lf 118209782145171) (lf 12685058227) (lf 1859683) (lf 10201071640)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 1666395641519816754) (lf 16107044899)) (node (lf 1859747) (lf 53331750395921) (lf 3350935) (lf 15435874371))) (node (node (lf 1812111379) (lf 96768768688294) (lf 9150562459341049888920) (lf 3359091)) (node (lf 119307817394327) (lf 1396146124410372118) (lf 15638257891) (lf 102265050841116)) (node (lf 87971601793174) (lf 851282596235411612) (lf 136905641320629) (lf 15369355310)) (node (lf 96218610196615) (lf 120410953375891) (lf 3522847) (lf 123159932829786)))) (node (node (node (node (lf 89070240874630) (lf 16107044965) (lf 89070240874630) (lf 89070240874630)) (lf 12416524455) (lf 14832803989) (lf 3359035)) (node (lf 99516339626131) (lf 132503030833297) (lf 123709890978005) (lf 3441021)) (node (lf 32437673615371) (lf 66524816023577) (lf 68726792478797) (lf 117658348077086)) (node (lf 53328528777233) (lf 1892487) (lf 136905573990584) (lf 138550679928886))) (node (node (node (lf 1138699) (lf 16912449642) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 48934106603545) (lf 3342661)) (node (lf 47832447049751) (lf 133602945163411) (lf 9298167940976811278492) (lf 126453501706256)) (node (lf 102815008776331) (lf 33539064422427) (lf 7584161841) (lf 524323)) (node (lf 123705863905425) (lf 1679437) (lf 16980549853) (lf 15033172032))) (node (node (lf 918828891648401546) (lf 15906349229) (lf 136903762043081) (lf 3318163)) (node (lf 118209782145159) (lf 12416622741) (lf 133056209641634) (lf 123155503644696)) (node (lf 121506572230797) (lf 68723570860077) (lf 1099011914909499570) (lf 16643981347)) (node (lf 1482915) (lf 1728595) (lf 3383707) (lf 16643981379))) (node (node (lf 5570453523) (lf 1450033) (lf 190221686366234) (lf 3539315)) (node (lf 119309428072601) (lf 101167352135846) (lf 1908841) (lf 119857237147676)) (node (lf 10671571094) (lf 1441187618913452064) (lf 136905641074869) (lf 133052584837166)) (node (lf 100617059360903) (lf 1089988771796639890) (lf 3227941) (lf 14630600794)))) (node (node (node (node (lf 2617434119) (lf 16643981413) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 188022394642514) (lf 3522875)) (node (lf 117110136348821) (lf 1466419) (lf 121510733455517) (lf 83572547584016)) (node (lf 50031738707979) (lf 101717107875993) (lf 132507057627309) (lf 15369224222)) (node (lf 53330676293657) (lf 7047094345) (lf 2072763) (lf 119859250413626))) (node (node (node (lf 2885902347) (lf 136355683172466) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 66526426882121) (lf 3342675)) (node (lf 118207768879251) (lf 8929061901273685835922) (lf 1585320401323098144) (lf 136349106503696)) (node (lf 120409073868939) (lf 1414163272302936090) (lf 16175169768) (lf 14630469667)) (node (lf 1008894837687255184) (lf 7315628109) (lf 1139544861982818492) (lf 868416))) (node (node (lf 25840603766799) (lf 3288719403) (lf 123709622493337) (lf 3490145)) (node (lf 7896026205551489900678) (lf 16443154581) (lf 1876195) (lf 131951596797976)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 66528306159669) (lf 100067235512366)) (node (lf 1482925) (lf 50033618214931) (lf 3244315) (lf 14362124374))) (node (node (lf 14161191059) (lf 62126769446959) (lf 1794203) (lf 3252619)) (node (lf 7969822190145161576596) (lf 1515577) (lf 132506789404841) (lf 10469851164)) (node (lf 35736342749213) (lf 811075) (lf 9298262528114529304756) (lf 12214337590)) (node (lf 6715398561535624495238) (lf 6241820755) (lf 3162407) (lf 138553095848026))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055940280416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 14832804051) (lf 3309875)) (node (lf 14161240211) (lf 62126769446953) (lf 53332555816989) (lf 3506553)) (node (lf 17044376608787) (lf 66524816023607) (lf 9150634525732254580904) (lf 10603487262)) (node (lf 35736342749201) (lf 1745101) (lf 1693419988130136120) (lf 12214640694))) (node (node (node (lf 1237127) (lf 131956831289446) (lf 1237127) (lf 1237127)) (lf 58827831894059) (lf 14564384979) (lf 3440961)) (node (lf 47830836387863) (lf 102816619602099) (lf 139103322218701) (lf 100065222246416)) (node (lf 120407194837147) (lf 833265998702641304) (lf 876647) (lf 136350046027806)) (node (lf 123705863954589) (lf 1646729) (lf 2072701) (lf 131953878499386))) (node (node (lf 1400971) (lf 12684992683) (lf 103972048106303450790821912) (lf 3539287)) (node (lf 118209782161559) (lf 3825639445) (lf 123709823844512) (lf 95667712540696)) (node (lf 8043618172539877081226) (lf 846779546229620890) (lf 1990771) (lf 15436374118)) (node (lf 1368227) (lf 15906611405) (lf 3285391) (lf 14362001475))) (node (node (lf 96767761850508) (lf 97318524510375) (lf 136903761928345) (lf 3211625)) (node (lf 84628054252200188107210772) (lf 1396146674501828646) (lf 7047274595) (lf 10940022812)) (node (lf 1288047087694594062) (lf 139100906021021) (lf 112434676557187076642734132) (lf 119858445107246)) (node (lf 56628540203047) (lf 118211795902611) (lf 3408159) (lf 133055269191766)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 16443449557) (lf 3506487)) (node (lf 10182981059645284720658) (lf 97318524493969) (lf 68725987057749) (lf 3375485)) (node (lf 50031738724379) (lf 66524816023605) (lf 7181459499) (lf 102265185058846)) (node (lf 35736342732825) (lf 1646727) (lf 136905641107641) (lf 131953610063926))) (node (node (node (lf 110511187435657) (lf 16107044970) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664843) (lf 118761685926038) (lf 3178821)) (node (lf 47832446984211) (lf 133602810945683) (lf 139103053652125) (lf 119856431841296)) (node (lf 120407060603019) (lf 1116994424494424216) (lf 7584194641) (lf 12215148598)) (node (lf 88521223381137) (lf 1679499) (lf 1711436585662906428) (lf 548928))) (node (node (lf 95118293082253) (lf 11879686285) (lf 123709622509769) (lf 3440987)) (node (lf 100615985488007) (lf 12148170901) (lf 63229100089443) (lf 10201096216)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 1666395641519685682) (lf 16107462768)) (node (lf 10773348927599370633250) (lf 53331750363153) (lf 3449251) (lf 868419))) (node (node (lf 5570207763) (lf 11812593834) (lf 1794139) (lf 3391859)) (node (lf 119307280507017) (lf 101717107957911) (lf 15638257831) (lf 10469507100)) (node (lf 87971601793174) (lf 1135011022429913260) (lf 134706483601589) (lf 126455514972206)) (node (lf 127005338443943) (lf 133605092909203) (lf 3244321) (lf 14630559834)))) (node (node (node (node (lf 1105927) (lf 16108003440) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 16443416725) (lf 3391803)) (node (lf 117108525670547) (lf 132503030800529) (lf 123709890977997) (lf 3506557)) (node (lf 50029859659787) (lf 94300641436780481642561560) (lf 68726792478765) (lf 119857371365406)) (node (lf 53330676293661) (lf 126458200129670) (lf 136904768684216) (lf 12482773050))) (node (node (node (lf 1006739467) (lf 133057014022256) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 53332287348809) (lf 3211601)) (node (lf 47832446984199) (lf 8929061901273753084066) (lf 9298154428528259072156) (lf 9664544784)) (node (lf 120407194820747) (lf 32439015923739) (lf 7583965233) (lf 1335360)) (node (lf 725166411895472272) (lf 6241787981) (lf 16980484317) (lf 827456))) (node (node (lf 918828892453707914) (lf 15906218125) (lf 119311441666201) (lf 3375457)) (node (lf 7895918115861830975622) (lf 16443187381) (lf 827491) (lf 15369175064)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 2007157) (lf 16644333688)) (node (lf 1417385) (lf 50033618231379) (lf 3277077) (lf 16912449603))) (node (node (lf 10134659219) (lf 35737416622125) (lf 190221619183642) (lf 3178869)) (node (lf 119309428007049) (lf 101167352135830) (lf 108807456308923179341512744) (lf 123155772080156)) (node (lf 1318945) (lf 1441187618913386528) (lf 139104664330421) (lf 136351119769646)) (node (lf 127005875364007) (lf 1089990970819895442) (lf 3260709) (lf 131956025983066)))) (node (node (node (node (lf 10134560903) (lf 16644874360) (lf 10134560903) (lf 10134560903)) (lf 15637815465) (lf 1540279456911474710) (lf 3244349)) (node (lf 954862087519248530) (lf 32439284441139) (lf 121510733389981) (lf 85771570872336)) (node (lf 85232590957988797898440714) (lf 136901614297257) (lf 1135037413527748780) (lf 126454441230366)) (node (lf 53330676293649) (lf 5436416009) (lf 1990875) (lf 123157785346106))) (node (node (node (lf 10403029131) (lf 138554706460786) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 48934106505241) (lf 3359063)) (node (lf 87421443301511) (lf 1482805) (lf 1585320401323032608) (lf 138548129792016)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 132506990739632) (lf 14631067738)) (node (lf 319523) (lf 7315496973) (lf 3162371) (lf 16107044928))) (node (node (lf 1187857) (lf 26941189316623) (lf 136903762026649) (lf 3514795)) (node (lf 7896026205551422750854) (lf 9002857885867424759956) (lf 1908965) (lf 133051108442136)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 68727329415253) (lf 102266258800686)) (node (lf 1876141) (lf 102157552558725185994768402) (lf 3375389) (lf 15369683030))) (node (node (lf 10403111059) (lf 62125695688721) (lf 1810525) (lf 3375481)) (node (lf 7969822186296669536392) (lf 35737953558581) (lf 136904835915945) (lf 131951865233436)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 9298276040562678857908) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 7852433491) (lf 3309863) (lf 15369764960))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 16443416787) (lf 3359031)) (node (lf 14161436819) (lf 62126769446929) (lf 68725718605909) (lf 3539321)) (node (lf 17044376608779) (lf 66524279136297) (lf 9150666052578913616040) (lf 10940039198)) (node (lf 53328528793617) (lf 125358554317000) (lf 1693419987324829752) (lf 15369420854))) (node (node (node (lf 1368199) (lf 133056342933606) (lf 1368199) (lf 1368199)) (lf 58827831861259) (lf 119311441748119) (lf 3506497)) (node (lf 47830433718279) (lf 100617462112403) (lf 123709890863261) (lf 102264245534736)) (node (lf 102814874558611) (lf 1116994424628740264) (lf 876591) (lf 138549069316126)) (node (lf 88521357598865) (lf 15638143177) (lf 68727329235005) (lf 133053390143546))) (node (node (lf 86321394720907) (lf 11611234445) (lf 123709622509781) (lf 3293529)) (node (lf 100615985488019) (lf 4094074901) (lf 15101296800) (lf 100065759117336)) (node (lf 1286173) (lf 1548349) (lf 64329148424243) (lf 868387)) (node (lf 1400995) (lf 14832738445) (lf 3293443) (lf 14630469699))) (node (node (lf 96767761850504) (lf 96768768688294) (lf 9150593986187843240136) (lf 3309929)) (node (lf 84628054252200188107210760) (lf 1396146674501828630) (lf 7047274535) (lf 95667980976156)) (node (lf 1288047087694561294) (lf 139100905971869) (lf 139104933028083) (lf 123156980039726)) (node (lf 88859811084653856798556166) (lf 120410819158163) (lf 3440927) (lf 136353804124246)))) (node (node (node (node (lf 1335435) (lf 868453) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 14564368533) (lf 3522871)) (node (lf 86321931657363) (lf 132503030849705) (lf 68725987057741) (lf 3391869)) (node (lf 32437673615379) (lf 35737953443865) (lf 1941613) (lf 10603724830)) (node (lf 53328528777241) (lf 1892567) (lf 136905574121688) (lf 133053121708086))) (node (node (node (lf 900812294115631238) (lf 16241279082) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 1777753) (lf 3195205)) (node (lf 30238650327047) (lf 102816619585683) (lf 9298167940976811344076) (lf 123154966773776)) (node (lf 102815008776339) (lf 1531963) (lf 7584194609) (lf 12482723875)) (node (lf 123705863938201) (lf 1794187) (lf 1711436585126035516) (lf 14362001472))) (node (node (lf 112710479126669) (lf 15906250925) (lf 136904298930391) (lf 3490139)) (node (lf 118208171532423) (lf 16443154611) (lf 106993846205060452603936802) (lf 117657945423896)) (node (lf 86322065875085) (lf 68723839311931) (lf 1666395090623021106) (lf 16241279011)) (node (lf 1384611) (lf 62128917192721) (lf 3514795) (lf 16107044931))) (node (node (lf 3422773267) (lf 11812593830) (lf 190221686366290) (lf 3424627)) (node (lf 119307817394325) (lf 101717107859607) (lf 15504007335) (lf 10469531676)) (node (lf 10738720922) (lf 35738222010417) (lf 139104933028053) (lf 11677810734)) (node (lf 100616656707719) (lf 1089990970954121427) (lf 3178789) (lf 15369715802)))) (node (node (node (node (lf 1006706695) (lf 16241279077) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 9003002018649834406036) (lf 3440955)) (node (lf 99516339658901) (lf 797232803100295312) (lf 139103322218715) (lf 3539325)) (node (lf 50031738740763) (lf 101717107974297) (lf 139104396091597) (lf 123155906297886)) (node (lf 35736342700049) (lf 1646665) (lf 2072819) (lf 12482797626))) (node (node (node (lf 1812062219) (lf 136355548954736) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 66526963769431) (lf 3162451)) (node (lf 87421443301523) (lf 8929043885775664726162) (lf 1843297) (lf 131951059927056)) (node (lf 120409073901723) (lf 1414163272303001642) (lf 62129722695729) (lf 14362001443)) (node (lf 1008894837821505680) (lf 7315529805) (lf 16980484285) (lf 1876032))) (node (node (lf 17043571204107) (lf 8707709976289488486540) (lf 136903762043033) (lf 3408225)) (node (lf 7896026205551489900690) (lf 12685058197) (lf 860261) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 68727597867123) (lf 16912449571)) (node (lf 1482921) (lf 63228026200147) (lf 3490073) (lf 119861129461846))) (node (node (lf 10403094675) (lf 35737416622121) (lf 121510733439131) (lf 3309941)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 136905372803303) (lf 15369207836)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 9298276040563618513108) (lf 138550143057966)) (node (lf 127005338427527) (lf 1089990970954113170) (lf 3309861) (lf 133055537627226)))) (node (node (node (node (lf 11208302727) (lf 16912449637) (lf 11208302727) (lf 11208302727)) (lf 15637881001) (lf 1540279456911474710) (lf 3350935)) (node (lf 1237015) (lf 63225878470707) (lf 139103053766813) (lf 86871082516496)) (node (lf 87421711769747) (lf 136901614297241) (lf 925803) (lf 10604068894)) (node (lf 87045020344130017658339344) (lf 7047159881) (lf 1990843) (lf 12483076154))) (node (node (node (lf 1155211) (lf 138555109113976) (lf 1155211) (lf 1155211)) (lf 7315365933) (lf 66526426882073) (lf 3408215)) (node (lf 100615985504407) (lf 3825639475) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 8043618172539944263826) (lf 12685107371) (lf 132506990739632) (lf 15033720928)) (node (lf 352291) (lf 1810637) (lf 3187075) (lf 16241279040))) (node (node (lf 44533509398543) (lf 3288719399) (lf 136904298930377) (lf 3539297)) (node (lf 1253401) (lf 1499191) (lf 1941733) (lf 136349643374616)) (node (lf 8117414157133615890572) (lf 95509714830349899516968988) (lf 68727597867061) (lf 11677466670)) (node (lf 1876149) (lf 102158438002440724053245970) (lf 3490077) (lf 126458199326806))) (node (node (lf 12013723795) (lf 35737416605713) (lf 53332555817045) (lf 3408249)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 136905372803273) (lf 133051376877596)) (node (lf 18144022437905) (lf 1679561) (lf 2039929) (lf 117659958689846)) (node (lf 8486322021408760414342) (lf 5973385237) (lf 3244331) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 3825606697) (lf 14295916693) (lf 3408183)) (node (lf 7748434236364146507923) (lf 97318524526737) (lf 68725718605901) (lf 3187075)) (node (lf 32437673631771) (lf 66524279136281) (lf 7315742819) (lf 95668115193886)) (node (lf 53330676293663) (lf 1761481) (lf 136905641238745) (lf 126456051843126))) (node (node (node (lf 13745036271623) (lf 136354877866086) (lf 13745036271623) (lf 13745036271623)) (lf 90068884478223274941366282) (lf 14564384919) (lf 3522881)) (node (lf 47832447000599) (lf 133602945179827) (lf 139103322218653) (lf 9664200720)) (node (lf 120407060603027) (lf 1116994424628740248) (lf 843823) (lf 11677319203)) (node (lf 123705863954585) (lf 14564270217) (lf 1711436585663037532) (lf 136351925076026))) (node (node (lf 95117487743115) (lf 15906218155) (lf 136903762043093) (lf 3359067)) (node (lf 118208171532435) (lf 12416622771) (lf 15101264032) (lf 102264782405656)) (node (lf 51131384569877) (lf 35738222026805) (lf 1666395641519816786) (lf 1335402)) (node (lf 1466531) (lf 15906480269) (lf 3326211) (lf 15033172035))) (node (node (lf 1204243) (lf 96768768688294) (lf 8265118743802991411352) (lf 3285391)) (node (lf 101715631349911) (lf 1396146674501730326) (lf 6913024039) (lf 100066027552796)) (node (lf 87971601793174) (lf 139100905906333) (lf 136905641320661) (lf 11677769774)) (node (lf 100617059377319) (lf 133604958691475) (lf 3490079) (lf 138552827412566)))) (node (node (node (node (lf 1335443) (lf 1876074) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 16443482325) (lf 3211577)) (node (lf 99516071190675) (lf 132503030849681) (lf 68725987057693) (lf 3416479)) (node (lf 50029859659795) (lf 66524816023593) (lf 68727060930667) (lf 10603749406)) (node (lf 35736342732817) (lf 1761415) (lf 136905574121656) (lf 136351656640566))) (node (node (node (lf 900812294652502150) (lf 16643981418) (lf 900812294652502150) (lf 900812294652502150)) (lf 837764100167843978) (lf 53332287348821) (lf 3293509)) (node (lf 47830836371463) (lf 133603213631667) (lf 9298167940976811344028) (lf 15369109520)) (node (lf 120407194820755) (lf 33539064487963) (lf 7584161873) (lf 12483584058)) (node (lf 123705863938193) (lf 14631403658) (lf 16980549869) (lf 14630469696))) (node (node (lf 112711552966797) (lf 12684992653) (lf 123709622509721) (lf 3539291)) (node (lf 118209782210711) (lf 12685090997) (lf 126459139874978) (lf 119856968712216)) (node (lf 121506572230805) (lf 68723570860085) (lf 16443662563) (lf 16241680498)) (node (lf 1417379) (lf 12396716473473078755400) (lf 3547567) (lf 16241279043))) (node (node (lf 5570256915) (lf 11745444006) (lf 1558296054712647706) (lf 3506547)) (node (lf 119309428007061) (lf 100617327796375) (lf 127558852821158) (lf 117658213859356)) (node (lf 10738720918) (lf 1441187618913452080) (lf 139104933028021) (lf 131953073193006)) (node (lf 127005875314855) (lf 981902380739747986) (lf 3195173) (lf 126458467762266)))) (node (node (node (node (lf 2617368583) (lf 16242221170) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 1761367) (lf 3506491)) (node (lf 117108525703317) (lf 1080961228892078224) (lf 123709890977949) (lf 3383707)) (node (lf 50031738707987) (lf 136901614297269) (lf 139104396091565) (lf 10604027934)) (node (lf 53328528744465) (lf 5973352521) (lf 2072795) (lf 117660227125306))) (node (node (node (lf 2885804043) (lf 138554572243056) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 53332287348761) (lf 3277139)) (node (lf 100615582834835) (lf 8929061900174174208146) (lf 53332555800657) (lf 133050571571216)) (node (lf 120409073868947) (lf 1414163272303001626) (lf 132507057856689) (lf 14362632278)) (node (lf 1008894837821472912) (lf 5436448781) (lf 139104664527069) (lf 15435874368))) (node (node (lf 17043571204103) (lf 1433647) (lf 136904298930389) (lf 3440993)) (node (lf 7896026202252887867526) (lf 16443220149) (lf 958565) (lf 10201415704)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 66528306159701) (lf 16912769148)) (node (lf 1876137) (lf 63228026216531) (lf 3522841) (lf 123159664394326))) (node (node (lf 12013707411) (lf 35737416622097) (lf 1810651) (lf 3342709)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 132506789404873) (lf 126454307012636)) (node (lf 18144022470673) (lf 680003) (lf 9150688575524852891828) (lf 102266795671606)) (node (lf 127005875298439) (lf 5973385299) (lf 3326245) (lf 136354072559706)))) (node (node (node (node (lf 1122439) (lf 16913309820) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 188022394642454) (lf 3375425)) (node (lf 17044108140563) (lf 92487031301390908245950482) (lf 139103322218709) (lf 10939924496)) (node (lf 87421711769739) (lf 136901614280857) (lf 925799) (lf 131951999451166)) (node (lf 88521357631641) (lf 1777865) (lf 1794235) (lf 126456320278586))) (node (node (lf 11476885643) (lf 7315234829) (lf 66526963769417) (lf 3424599)) (node (lf 118208171548823) (lf 4094074931) (lf 15101296856) (lf 86871619387416)) (node (lf 8043618172539944263818) (lf 12550824107) (lf 16175169712) (lf 1876131)) (node (lf 417827) (lf 1941709) (lf 3227907) (lf 16643981376))) (node (node (lf 44533509398537) (lf 3288719375) (lf 123709622395033) (lf 3162467)) (node (lf 48932092846101) (lf 31339772796951) (lf 2007269) (lf 138548666662936)) (node (lf 1302559) (lf 103916399665309) (lf 112434528969722038816768052) (lf 11677491246)) (node (lf 1026919682631073954) (lf 102158438020455122562727954) (lf 3522845) (lf 14362165334))) (node (node (lf 14161207443) (lf 62126769446957) (lf 53332555817037) (lf 3424633)) (node (lf 7969822190145161560200) (lf 35737953558569) (lf 136905372803241) (lf 136349911810076)) (node (lf 35736342749209) (lf 1745097) (lf 1693419988130267224) (lf 119858981978166)) (node (lf 1384489) (lf 7852433429) (lf 3162419) (lf 15033253984))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ee13d82850eb9 0x9ec35082790d4d 0x208c290876a84f3 0x147c293876e84f7) (w 0x1a5c2f0427b84f6 0x58441fc61f0bc3 0x210e22086d49083 0xdca422c6970c3d)) (q (w 0x4540b04847907e 0x189e2e786269093 0x210c3fe484b86ea 0x1a0433f4843904e) (w 0x1604427c623109b 0x147c3fe485186ea 0x2156229838490a7 0x19fc42bc6810cad))) (q (q (w 0x216e2c184bd10b3 0x21763f781150f3d 0x19ea42fc5e10ca5 0xc442c148618d2e) (w 0x184634b861090c7 0x19442fa48658ca6 0xdec433c1cb0c5e 0x214e429880090d3)) (q (w 0xbca430c8610c09 0x1734341486b85f2 0x17a62e785e88d07 0x21b63f984830df5) (w 0x61c437c0b11091 0x21ce1a586fa90e3 0x1eda43ac09d05e5 0x12f243bc7bb0a3e)))) (q (q (q (w 0x208a43cc3cd032e 0x58a411c51d0a46 0x21f60c3887b822a 0x21fe0c381830d59) (w 0x5ba440c51d0f45 0x1a1c2ff48838352 0xa7e0e5829f0bda 0xb8a2ffc0cf02e1)) (q (w 0x13ac28148858606 0xb4c2bd48878742 0x2226308861e8af7 0xd341b8888b866a) (w 0x12543e0488d830e 0x13ba447c7af0f62 0x1edc27a889183e6 0x1efc3dd875d0ef2))) (q (q (w 0xdcc41f81649127 0x225e22f84c6912b 0x2266346868f0ca9 0x4244dc0bf02dd) (w 0x196c32c489d8e6e 0x12ec450c625113f 0x18262e586089147 0x2296346868f0c41)) (q (w 0x1a5c32348a786e6 0x185a455c6531153 0x1a3c30948ad8b9a 0x1932457c5e30c27) (w 0x1cec00848ad915a 0x22c6454868a8e77 0x42451c8a306e5 0x1ccc00848b38eae))))) (q (q (q (q (w 0x1cf639e80108e67 0x47c397c72f0021 0x199c2f948b5823a 0x22e04581cb0ba6) (w 0x11641c284a30989 0xe122e9c4c708be 0x215245bc4a3093e 0x22841b948558892)) (q (w 0x4fc005813c9173 0xe1439f8010827b 0x1cfe34b8604827f 0x160a341c6830b05) (w 0x189c1b948bb909e 0x22fe39f861e917b 0x173430548c185ce 0x2316340863e9187))) (q (q (w 0x232620f88c78bca 0x19ec465c6970c75 0x233e30485e4919b 0x1902395c72b0021) (w 0xc0c3f246838d06 0xbda468c7ad0efa 0x10d43c748d383e6 0x194a46ac7810efa)) (q (w 0x1a3c34648d79196 0x17362e685e68d1b 0x18ea2f3c4550b21 0x236e1b988d9908a) (w 0x1e043d883031009 0x183c34485ee91bb 0x170c300460f8396 0x77a2e1c5f30542)))) (q (q (q (w 0xdea2f9c7db0e6e 0x1d5c0ef46018c56 0x149c2794737903e 0x17242fb47578a42) (w 0xb0c43345c98396 0x8b413745f786f6 0x18ee31d841e903f 0x4b4433c0b502d5)) (q (w 0x23862b2859091bf 0xbda471c3e90855 0x14e2472c1c3038e 0x4c40b848e78a2a) (w 0xcdc309860691d3 0x1a3c32448eb85d2 0x11ba477c63d11db 0x15942c648f187ae))) (q (q (w 0x1f8427a87dc91e7 0x23de28a853e91eb 0x23e638f851d0e39 0x10c47dc1f304dd) (w 0x1c0247fc39311fb 0x1bda480c34d0696 0x1e92481c79f0696 0x1ef2482c6fd0696)) (q (w 0x167c2ce87af07ae 0x242629287a0920f 0x242e372835b0ee9 0x243637c835b1061) (w 0x42394c7290021 0xb2c04d48e591ca 0x1bcc08487e88137 0x2446116826a921f)))))) (q (q (q (q (q (w 0x244e255836702b5 0x112448ac3e30855 0x7ee0e181fa922f 0x2466291851f1055) (w 0x246e26d84df0b1d 0x247605b82ad05e5 0x1dba48fc3a50a81 0x1db2490c82b0a4a)) (q (w 0x2484491c5210a3a 0x1d8421a87729243 0x249e29287fe924b 0x12243f449298eca) (w 0xc9a495c6f3100e 0xdd2193c32903aa 0x1a04336432984ee 0x1a5c334466d8c2a))) (q (q (w 0x1a060cf816a8cd3 0x16ac496c8a506e1 0x24c645285aa925f 0x19fc2d585cb0d21) (w 0x19fe26e851a8b97 0xcda499c61f06e1 0x24de1b889359112 0x17b449cc6870b75)) (q (w 0x160a49dc1cb0006 0x155439145578aae 0x19ae347866a927b 0x1ee249fc12f0e65) (w 0x1c924a0c82f0606 0x16ec001493d927a 0x181417245bb8b7a 0x15542a545bd8ba2)))) (q (q (q (w 0xb9c43085848ba3 0x250e120822e8c0b 0x9ba4a2c26f04da 0x25164a281c3038a) (w 0x251e18083030db9 0x1dca4a4c8890671 0x1862111c7a70446 0x15542d545cf8b9e)) (q (w 0x252e308868a8c33 0x9ba4a6c30306e9 0x1c324a7c1e1043e 0x102c2bb49518606) (w 0xdc445f82e492a7 0x90c124826a92ab 0x2566107826a92af 0x14e24adc29d066d))) (q (q (w 0x143429c495d89ee 0x2586138854092bf 0x1ad231ac6870c69 0x9e613c876f04ee) (w 0xbca4b1c1e105cd 0xc1c3df49658532 0x25a6010817092cf 0x25ae1c384450709)) (q (w 0x1baa4b6c4930709 0xfc0b6496f86a6 0x25ce204838492e3 0x140a4bac1d9052d) (w 0x25de29c853f0436 0x13121b4c24906d1 0x11741c249798346 0x25f60e9832a92f7))))) (q (q (q (q (w 0x15e24bfc4030709 0x26062c6859305a6 0x160a4b6c49112d9 0x26162aa8983887a) (w 0xbdc179821103f5 0x1b06360801083f7 0xdec00189390c55 0x7360e680108c57)) (q (w 0x24e63ea810b0ddd 0x261e3ac83010d85 0x133a4c4c1a902d9 0x22e425c44cf89b2) (w 0x12bc1c184b09173 0x12c61e684bc895f 0x36a46fc1a711bd 0x170c0e5498b871a))) (q (q (w 0x2636463841c8b87 0xffc1dd823f10d1 0x16ac2d6830b061e 0x1a2c1b881490296) (w 0x58211fc61f0bb6 0xa9417943bb8146 0x176e34785e287ff 0x60c19b88af02c5)) (q (w 0x42411f468f869a 0xce211fc17906b6 0x21a608383bb115e 0xdc24c7c44d0855) (w 0x22ec1b8499186b6 0x146e1e1851a9177 0x7e00f83a3005d 0x12f21d1c4f50a81)))) (q (q (q (w 0x19224c9c41f11ae 0x11c442485db8bb6 0x11641c24649822a 0x13c42a0499588be) (w 0x26662c2899784e2 0x25ea4cdc31106ea 0x93428d497b88ae 0x12f24cec5410a72)) (q (w 0x41c0b0499f90be 0x268e24084709343 0x12e24acc95904dd 0x19ba4d2c46f1156) (w 0x269e32685470cb6 0x1d724d4c1a502dd 0x6940b349ab830e 0x230e461864082cf))) (q (q (w 0x66c3ae49ad85ca 0x26c646782e4935f 0x215c25c49b382c2 0x231c0b2463f8c7e) (w 0x267c0b04857883a 0x2c44648160933f 0x7bc27c84ee936b 0x1dd41b186e4936f)) (q (w 0x18ea1b1c4810906 0x6643ae463b8d2e 0x18c6318837a8d2f 0x1d72452c8a50b59) (w 0x196c32049b9869a 0x197431389908c83 0x1836314860c9377 0x196432d86930b59))))))) (q (q (q (q (q (q (w 0x1a4e1a983368cb3 0x12fa4dec42d0971 0x68c38349bf889a 0x2c40b049c18dca) (w 0x18bc32886749387 0x10722b0c37b0ac2 0x164a4e2c657118a 0x271e27d84ef0422)) (q (w 0x13ec4e4c1ef09dd 0x273627a858c9397 0xdea4e7c11508e1 0x21642bf462f8c5e) (w 0x274e1b9875c93a3 0x19324eac45b0b21 0x2114323464d8cb6 0x211605882e48c8f))) (q (q (w 0xdc24ddc9bb0971 0x27662c289d7909e 0x276e2628409098d 0x26a4eec4f50a71) (w 0x724267409b80ee 0xade0e382b6899f 0x15d20fcc1c303f1 0x137c2bb457589be)) (q (w 0x15e626f85788aef 0xad2268c1c909a1 0x71411742b5838e 0x7f60e181fc845f) (w 0x221a15cc1c70571 0x71c159488789b6 0x15ee26f857a8567 0x1412280c4db0a01)))) (q (q (q (w 0x136c281450589b6 0x254e26f89528a07 0x89a4a1c1c51285 0x13542794227837a) (w 0x158e26b856289e7 0xa822afc4d70abd 0xddc1ef42a1837e 0xf6e1bb83da87bf)) (q (w 0x7921eec37707b9 0x70426641e58376 0x1d5e26a8756899b 0x244a48bc0b9122d) (w 0x6fc14f4913809e 0x17162e28002853f 0xa2e3c5c70005 0x170400145bf8b7e))) (q (q (w 0x17062f681ca8007 0x72a2f6c5ef0395 0x17d40e545ef8be2 0xdee316837a8397) (w 0x17722eac65b0ba9 0x18a42eb45dd8cb6 0x177e31485de8baf 0x17e22f8c6870cbd)) (q (w 0x1a242f645f58d0e 0xdee344837a8bdb 0x17ba2dfc6790b7d 0x199c00145ef8cf2) (w 0x17e632886448007 0x18ba2e2c6510b89 0x18742e346298ca2 0x70e0e180108b8f))))) (q (q (q (q (w 0x420e8c1d10021 0x71400841c98392 0x71e0e38010838b 0x420e7c1cf0021) (w 0x1d0c008461d8e0a 0x18be3a780108c5b 0x42322c74b0021 0x1d4c00846518dc6)) (q (w 0x197e3a380108cb7 0x77a008c69f0021 0x340ef40098012 0x3e00781de801b) (w 0x77e26983790999 0x221a266c4d909a1 0x1447f44d1842a 0x19e60ba88688ccf))) (q (q (w 0x1502343c613066d 0x19fc12681d30a06 0x1a4a34fc9770d13 0x240e346938216) (w 0x4541dd46e3801a 0x6b40d186c30e0e 0xd2c1b8470582e6 0x180e2e286028e87)) (q (w 0x10723a3c3ab0e51 0x1daa3a5c583119a 0x1d4e3b6874f8a46 0xb92343c6870bc5) (w 0x4244e148698c1a 0x23fe28a8976910f 0x14e42a0824d0cfd 0x27862ed847293bf)))) (q (q (q (w 0x11c24f1c3590b91 0x122408585ad1162 0x159c4e649e586a6 0x27a608f816c93cf) (w 0x14fc0b9827113a5 0x193c3b78627098e 0x2794238850d0a1e 0x128437283530216)) (q (w 0x12fc3ba876d08f6 0xd3418889d893a7 0x277c0b984f10eba 0x1b0c3b98921098a) (w 0x10b4204845912f6 0x1dd43b4838513a6 0x1d8c2ce875b0b2a 0x22941b949d38b36))) (q (q (w 0x27ae03f83ee93b3 0x12944f6c1af0989 0x27c6138837293df 0x27ce1ba884f0b09) (w 0x14fc29c827109e2 0x3c004872893eb 0x1c0a049f7801a 0x173c284833893f3)) (q (w 0x11ec4f284710c9e 0x129437283530216 0x16543ba876d13a6 0x22f24fdc59d0eb6) (w 0x143429f864f04e2 0x279449088bd88e2 0x1b9448581150912 0x69c0d6875d0e0e)))))) (q (q (q (q (q (w 0x27f60b9877508d2 0x1c1c001805702c5 0x27bc0d186370d42 0x122403886e507ba) (w 0x11c42398225090a 0x1c9c3af8339066e 0x42c4e0400382e6 0x18444548003022a)) (q (w 0xc441b8861f0bc2 0x113c361875d069a 0x13140b989fd082e 0x150c3b989fb097e) (w 0x1dd44e983830eda 0xe2ce875b0b2a 0x1312038c4f51339 0xa644354637877a))) (q (q (w 0x143413889d890d7 0x270627a85390a82 0x1b943b7850f13c9 0x1db43b484a500e2) (w 0x143c3b749d98eea 0xd3424489e51382 0xc24186829e8a1f 0xdc411083d90602)) (q (w 0x187c19c833708e6 0x178408a861311da 0x68c38287070bc6 0x1d741a6850f0dca) (w 0x26fc23087610d86 0x18dc0b989d9097e 0x16743ba875b0006 0x1db42a187670b2a)))) (q (q (q (w 0x1d8a001c9d30ea6 0x11ba001c0030b36 0x29c3a543d99162 0x176e2ed846e8a1f) (w 0xd4c08583d90b55 0x146c0e9850287b3 0xe1424f897713be 0x11b231bc9210ed2)) (q (w 0x11ba3a5c67b1152 0x1c1c11f81091152 0x10e436181a70eba 0x13c43a5857f087a) (w 0x1d841eb84c713be 0x11ec393875f0ece 0x1d8c25086e50812 0x1dc43b985550922))) (q (q (w 0xe1424f87750006 0x18dc1c689210ed2 0x127e0028392847f 0x27343a94637875e) (w 0x1024207823f1242 0xdc211fc769070a 0x23641ba474b907e 0x236614e89b28edf)) (q (w 0x12241ad88a70b55 0x274e0c788a78aaa 0x21d24ecc0a70839 0xc1c28748758532) (w 0xd6c2e585828a1f 0x10722e5c5550912 0x232c38389fb8146 0x17b433184f293fb))))) (q (q (q (q (w 0x264424489308bdb 0x27fe0be83ba9263 0x1784426861f1335 0x69c44d4a018bca) (w 0x280e11f84be9137 0x13121ecc48907b1 0x68c4fe423f847e 0x172c2c186e50cf6)) (q (w 0x172e18883d70aaa 0xdc430f88a908e5 0x1c14372834b0216 0x16643ad89211402) (w 0x1d7418885cb0eea 0x22ea2e5c17307ae 0x15543ae8311069a 0x167c2cb875b0eea))) (q (q (w 0x8fc0b985cb0ec6 0x111422c87610d86 0x1da41c28a03085a 0x8fe00187710ee6) (w 0x116617c85530b21 0x1da41c284571405 0x1224237423f847e 0x269c23644578212)) (q (w 0x1c1627885388b97 0x22e24d3c76913ed 0x83427949f78326 0x12a42558384841b) (w 0x280e0cc837093fb 0x15fc2d384f112bd 0x28160ef854892bf 0xdd2503c3a10a71)))) (q (q (q (w 0x8342c14a0984e2 0x8361bd86630afe 0x16ac331c8990971 0xdc445084b89417) (w 0x283e2fd81e4941b 0x27da508c3a109dd 0x20417949f78696 0xdf427b89de9427)) (q (w 0x1a34426895e942b 0x126c24c838492bf 0x17bc2fe82268933 0x126e32c84ba844f) (w 0x7e22fec48f06a6 0xada50bc4ef004a 0x286617b82f5058e 0xe120fbc0cb03ee))) (q (q (w 0x111c1c24a1b89fa 0x116c1c24a1d88a2 0x103c4c04a1f88c6 0x2602510c4f5139a) (w 0xdc24c0c37f09fa 0x11661a685ab08b2 0x1d74511c34d06e1 0xd341b94a2585f2)) (q (w 0x15bc18b858e944f 0x28ae15682f69453 0x164a516c3170b21 0xe0c11f4a2f8636) (w 0xd9c4d34a3186fe 0xd3445c4a3386ca 0x28de18b89a6946b 0x285a516c5691459)))))))) (q (q (q (q (q (q (q (w 0xd344e04a39938e 0x28f628c89a69477 0x164251fc0a102c1 0x6840b64a41863a) (w 0x42c38386e51487 0x1062522c101022a 0x13d43b54a479196 0x29263b685231242)) (q (w 0x118c22d83a90709 0x29361df89de9497 0x29244908a4f8a72 0x2924473892094a3) (w 0x239e5288769143a 0x14e43618515143d 0x194c25c89210d2e 0x29242168769148e))) (q (q (w 0x1d94473876107ae 0x1d8a473ca510ee2 0x239e52888e70b2e 0x1daa528c5710b21) (w 0x294e3b68523071a 0x276252ac2910a7d 0x93451b49d9886e 0x14e42a085931472)) (q (w 0x28de4e389211492 0x28e62c9831d1471 0x1d4c47384cd146d 0x28de1eb841891cf) (w 0x195a4dcc9b90b55 0x26e24afc65512be 0x14c41ba49b98d1a 0x25942a44a578b0a)))) (q (q (q (w 0x226644c85aa92cb 0x192e32588c50831 0x1d8c1eb8a5988da 0x15fc4dc867c94b7) (w 0x1dd44ef855509e2 0x24842cf85970eb6 0x1dc43b08a5b0752 0x1dcc3b2838d124a)) (q (w 0x216425c467d91ce 0x1db433e874e91cf 0x9fc14185c88cfb 0xa0e2a282e484ff) (w 0x291a4dcc0b102c9 0xaf414f4a5b87ae 0x18a433a855e857b 0x19d61de89728abf))) (q (q (w 0x29761f580c90855 0x13d452fc3bf0a71 0x29863b48a1d0ea6 0x119e233838313bd) (w 0x119c22d8a5f0709 0x13d45308769142a 0x10aa22dc7531242 0x85c51e446787d6)) (q (w 0x14e42a089df0ad2 0x1d3c27a89cd0b26 0x248433e845b0eda 0x212c32e445b8ee6) (w 0x28f610b85409097 0x116e33e859508b5 0x297e1be838308c9 0x5b2530c09d083d))))) (q (q (q (q (w 0x143429e4a638082 0x142419a4a658b5a 0x1a22533c34d0b5a 0x1a043834689877e) (w 0x1b94053886f0d86 0xac404086930eb2 0x1d8c2ce875b0532 0x289a534c09d0b36)) (q (w 0x1d742a08a6b84e2 0x1ca4534855109d2 0x1d6c1d58391083e 0x299c3ae47298b3a) (w 0x277c27485510532 0x232c34685530e52 0x257c31385e90b9e 0x12e432e86530caa))) (q (q (w 0x16743ad87750eda 0x5bc05a87468e53 0x1c1c3ae81990d86 0x1d1e0b983911356) (w 0x61c3838a63075d 0x1ca40b987470eba 0x166c2be89250ec2 0x1d1e476846c8e53)) (q (w 0x1d8c39483d114b1 0x15f449287610b36 0x1a2634489768e53 0x294c3b687290e9d) (w 0xdf41d089de8e53 0x19f4394876492bf 0x19f42ca845b1242 0x19f61de897e88b7)))) (q (q (q (w 0x12e4394ca5b0ca5 0x296614c854c92ff 0x1d82533c4350979 0xea44ef4a6994a6) (w 0x19ea537ca4914db 0x13c4536463b8c76 0xbd231dc63b0afe 0x1a1431384d1144a)) (q (w 0x167c3ad84f10afe 0x116c3ba84810ec6 0x1d6453687730eca 0x155431d809d0162) (w 0x1d8c4908a6f0ee6 0x1dd43b2845b0902 0x1daa31dc77114d2 0x1b0c2918a491472))) (q (q (w 0x18ec2168925086e 0x1db42668a69082e 0xe64106463b8eca 0x194c33d84bd0afe) (w 0xd3414e8954841b 0x1d743ac8987144b 0x5c40cf809d019e 0x167c3ad812302da)) (q (w 0x29b604e8170930f 0x83c14a4a6f883e 0x277c29c85410a32 0x248426684f509de) (w 0x18ec38381231486 0x12043b1848f0dca 0x29c63b2877508b6 0x155410688cb14dd)))))) (q (q (q (q (q (w 0x1d9c2708a710ee6 0x48c49085290ebe 0x18ec38389870ec2 0x1dc43b1848f0dca) (w 0x116c240848b091a 0x1db43a787650eea 0x29c60cf816c94df 0x1d8453784370d86)) (q (w 0x1c1c0918771130e 0x1b9424087630c76 0x1d9422d8775091e 0x1dd424087630b36) (w 0x12f231dc45b0eca 0x1904337498793a2 0x269c51481f893a3 0x150429c820f049a))) (q (q (w 0x7e627a84ef0722 0x11ca537ca470ca5 0x13e45194a45948a 0x382539c5390b72) (w 0x25c36180a5004e 0x56c08b85c70112 0x10401e84730062 0x14542da8385075e)) (q (w 0x1a841e5863114e6 0x23b41068553148a 0x190c31e88cb0bae 0x29bc25e83890832) (w 0x1d9c3b485990eb6 0x1b9423d87270ebe 0x7e43b985290906 0x11fc23e84e11242)))) (q (q (q (w 0x1d8c1eb84cd08b6 0x1d9431d8a690ee2 0x164a013c76d0e9e 0x2482052c4fb0642) (w 0x1d4c2668a3909ea 0x10b449284370d86 0x1d945348417004e 0x18ec2ca863b0b2e)) (q (w 0x13ec18d858e804f 0x144521870681c3 0x5540ab824f1356 0xeb41d48385012e) (w 0x1a5c36181730ed2 0x1b9423d8a1508f2 0x12043b18027091e 0x24843b2845b0eea))) (q (q (w 0x10720fcc76d0e9e 0x4740b4420d87ae 0x18410c8a32849f 0x104022815900c6) (w 0x16e416c815c88f3 0xa441498a33134e 0xebc28a83c10a7e 0x1b94490817308f2)) (q (w 0x11ec0fc87630906 0x1a843b2802708b6 0x165c3b28027135e 0x16743b8402783f2) (w 0x155445d41f987ae 0xe344fa827a8527 0x10b43b984690622 0xe7c11f83bf0d86))))) (q (q (q (q (w 0x14e222dc0271462 0x116c49084799492 0x9c1cf823f077e 0x28c1eb885688b7) (w 0x6b422d875c8c77 0x9c25f84c502e6 0x1a5e062816a88b7 0x129411f839f098d)) (q (w 0x1082350c02708b6 0x7e4393c46d11de 0x1d8405186490eb6 0x1b0c013823f070e) (w 0x5cc0d181ad0e0e 0x129424b87630d42 0x7e6013845b08f6 0x131422dc3bd0965))) (q (q (w 0x1a860fc80271462 0x9c4286853f1241 0x1a2c48583730b5a 0xf5c523875d0c3e) (w 0x12242168a530ec2 0x7e437287750ec6 0xce2350c6a102e6 0x116c25f46e5915a)) (q (w 0x7e40138a310d42 0x8fc1d289de8d43 0x1a8401389210752 0x1db450a874e8ea7) (w 0x12fc249823f1242 0x1a8601386a10ea6 0x28c4259839f097d 0x1dc4001837d03f2)))) (q (q (q (w 0x1dc42cd80270d42 0x145423c40038d42 0x9c001876912f6 0x1d7418889f483f3) (w 0x5cc216844f0d86 0x9242bb85b888f3 0x11a40d8829503b2 0x14fc29c821b08f2)) (q (w 0x8fc45b8515098a 0x9c00187691462 0x24841cf81f90ee6 0x1db41c4874e83f3) (w 0x1da40fc84bf116e 0xc2ca80270006 0x131422e88b68007 0xf0c29c4027898e))) (q (q (w 0x161c29c41f9870a 0x11762058578847f 0x123c50544798b1e 0x1d3e05e816e8d43) (w 0x11ba3a9c3c100a1 0x1fc0e1475b8216 0x5b438447658042 0x28d23b3c17302f2)) (q (w 0x1ac04547698902 0x8e406f83fd0586 0x52c0a4846f040e 0x177c454837106e6) (w 0xd2c32e86530c4e 0xedc1fe85f680d7 0x52c0a482070472 0x37e08e872a8117))))))) (q (q (q (q (q (q (w 0x22e2161c48f1375 0x5aa1dbc35b091e 0xc443c743fd8346 0x1dce01f81c48bef) (w 0x9aa3bac35b0f21 0x249619c890b843e 0x289a06fc11f01bd 0x6543bc48a5914a)) (q (w 0x1b9c0c78778934f 0x26be28e87889357 0x26ee22083111419 0x171a505c5250f11) (w 0xdc2518c10d0222 0x1702519c30b06aa 0x289a51ac27304ea 0x171251cc34d1292))) (q (q (w 0xe12522c10f0226 0x12fc250c4a50942 0x27de24189f694a7 0x29a61a3830906e1) (w 0x29be3c485230f0d 0x1e14007800d0e55 0x1dd63ba86e694e7 0x269253ac5550a8d)) (q (w 0x6643bc4a778906 0x29ee240897e94f3 0x11ca53ec28f04d5 0x26344244a7f87ae) (w 0xa24135498d87ae 0x2a0e05a81709503 0x26bc3c54a85825e 0x2a1e20083ee935f)))) (q (q (q (w 0x2a264ac81fd04dd 0x28dc3b3834b11b5 0x56c3bb878d0dce 0x277c2da85990b2a) (w 0x9c427587790a72 0xe343be826b04de 0x1474291878b0f0e 0xe143c48409081a)) (q (w 0x104021803d0efe 0x10b43c283ad0756 0x282c3ac4767873e 0x14242d447678ece) (w 0x277c275894491b7 0x1d9c2cb859f0752 0x14743c585250eb2 0x282e3c485230f0e))) (q (q (w 0x19d244cc5551131 0x1542545c39f0f0a 0x1e341e885530556 0x213451b84190afe) (w 0xaae30f86231196 0xd2c3c885990eed 0x29cc155837306b6 0x13e427482710512)) (q (w 0xefc29c853f09e2 0x5cc0d687790dce 0xe0c52f8469098a 0x14943ac839f085a) (w 0xe343be851d0f16 0x148c3c383910e56 0x282c3bf87670f12 0xeba155c78f1516))))) (q (q (q (q (w 0xaac274ca0b0ece 0x277428a84e88557 0x1e2c15585230f0e 0x277452687890a3a) (w 0xaac291878709ea 0xaae3c4851d0f16 0x13ba274c28f04d9 0xd3414944f983d6)) (q (w 0x5b23b3c3110eb3 0x29360908a0b8346 0x11b24f5c40113d5 0x29ce25c88ab9156) (w 0x2652325c64b08e5 0x4940ab4a8b93de 0x18c10c801e951b 0x2445464a8f80c2))) (q (q (w 0x56403a815c951b 0x2a4e10a81fc9523 0x14fa54ac1eb04cd 0xe241c24a978492) (w 0x2a6e16682b49533 0x5c254ec2890a7d 0x2a860638a9f825e 0xdd24a4c94906e5)) (q (w 0x1f40e348c19182 0x7f40e9822e9547 0x2a2401f89451512 0x2a9e01f8944954b) (w 0x9ba554c1f305e9 0x2a22555c1c50386 0x2302556c38d0086 0x66436748c18602)))) (q (q (q (w 0xd2c0c78372955f 0x2ace063816a9563 0xb8a2a5c29d0a95 0x134c49d42e3853a) (w 0x31444e4ab586f2 0x2c06b4ab78196 0x10f44314ab9800a 0xbc40658aa290c7)) (q (w 0x13d42774abb85ea 0xa6c1a78334957b 0x2afe33a84c48537 0xdee1bd8633079d) (w 0xeba1e7c389116d 0xe841c94633877a 0x2b0e1cf83929583 0x1072562c4fd0a71))) (q (q (w 0x6143534ac78162 0x27620c2c7b10e1a 0x41c37d49ad935a 0x12e2564c7a30e3e) (w 0x85c2c74acb891e 0x34004862e959b 0x2ec0b74acf902e 0x7140e1826695a3)) (q (w 0x2692569c00d0012 0x167415a4ad587ae 0x3c56942b58686 0x11d420183f295a7) (w 0x24006861c88eb 0x2b5e38c800f0e32 0x8b4004800f0e65 0x5c256cc7b50452)))))) (q (q (q (q (q (w 0x2b7605a8adb825a 0x1cca473c8e70b05 0x9ba56fc12d0262 0x100c1f74aa7954e) (w 0x2b8e28b8a9c95c3 0x2b9624084830e01 0x1e6c098812d0e79 0x2ba60d3816e95cf)) (q (w 0x2bae37f84410d79 0x1ba2576c3a10a05 0x2aca577c79b0906 0x15544734ab3823a) (w 0x2bce0f882f695e3 0x6e257ac4eb0b19 0x123c3fc4af782b6 0xad2572cae50de2))) (q (q (w 0x83257cc34300fa 0xd04137463f8c7e 0xf161e2805095f7 0x12ce1be837f0965) (w 0x1312495cae51255 0x7d413644b38966 0x2b5c0f4826c95fb 0x9ac114822d038a)) (q (w 0x167426684ee83d3 0x2c06010826c95ff 0x2c0e146828915ad 0x148c00181f30e35) (w 0x8441364b058a4a 0x13d429d4b07842e 0x2c2e291871a9613 0x1c340cc884b0971)))) (q (q (q (w 0x10b450f82f90d7e 0x15bc38c858d0b1e 0x13fc51e484b88f6 0x163c2db8538947b) (w 0x1c722dbc4ff147a 0x13bc5854b0d8a46 0x164c38e84cd0422 0x1c6a108c56509fe)) (q (w 0x2c364e68b0b961a 0x15bc58642118422 0x2c2a108c21115ae 0x9c44254b0d89ea) (w 0x14544bd87150a82 0x2b5a425c5390e32 0x2c34108884b0b6e 0x15042d78acc8b6f))) (q (q (w 0x149438e484b8a72 0x2b5a383c707159b 0x163a425cb0d1096 0x2c3e2b785b9059e) (w 0xf5c053829d1359 0x1c84389870905f2 0x16542cb8a290b1e 0x1afc38a856f0e16)) (q (w 0x287450f897b0e22 0x16dc4258b0f0a2a 0x1c642cc8211161a 0x13ee27d84ee8423) (w 0x50a287c43d0a1d 0xd9c2dc45b78082 0xf5c393484b93fa 0x1e9c21e86c6935b))))) (q (q (q (q (w 0x1e3c21e86c4961b 0x10d421e86d09623 0x1b7421b88049627 0x11043664b139626) (w 0x4cc0e14b158fae 0x2c543f24b17825e 0xb341784b159626 0x1ffc21b86d69633)) (q (w 0x1b6c21b88029637 0xbc403e82b6963b 0xf1c0284b1f85ea 0x8344e8854c878f) (w 0x85413649d187ae 0xeba590c21b042b 0x13fc2a04b2386fa 0x28fe0ba8a3e964b))) (q (q (w 0x21fc34e819b0e29 0x2c9e4b584c690ff 0x228e1a581931145 0x2ca605a80bb0e55) (w 0x11d2212c42513d5 0xf43a944758106 0x146e26e851a8ea7 0x6124f5c0cf156d)) (q (w 0x2f4594418590fe 0x2a361af8a8c90ff 0x26a2371c00f0dc5 0x3445794ab78176) (w 0xe061c0898081a3 0x7da0e0c1c11569 0x135c2af41f7800e 0x26060028aac8abf)))) (q (q (q (w 0x212a1dbc193076d 0x1c06c484b83b6 0x6644dd40d581aa 0x1ae085806a81b3) (w 0x1a0a4ddc35b125d 0x5ba341ca370aaa 0x42c56a4aad8042 0x144fc4ab58906)) (q (w 0x942758a9293f3 0x10c123822e95ab 0x136c26e853a95e7 0x154c1e885509653) (w 0x2cb608e86969657 0x2cbe06282b105ed 0x1baa598cb230725 0xfc1354b33831a))) (q (q (w 0x13bc5088504966b 0x2cde05e816a8a0b 0x2aee55d81f10385 0x2ce606280cb1555) (w 0x186216bc2d70b1d 0x3c5554b3b86a6 0x34007865a967b 0x284a59fc81b0012)) (q (w 0x2aec59c8171018a 0x2aee06281709427 0x2d063f4820d0fad 0x1f9a5a1c4cd0a09) (w 0x15425a2c7e30aaa 0x12043e0456b8ad6 0x4ee03d813a968f 0x115e22b88b10b55))))))))) (q (q (q (q (q (q (q (q (w 0xbca458c4d104d9 0x12944b54b498186 0x3400781c89697 0x141226cc4d90012) (w 0xa8c3714b4d83e6 0x2d4600781c2969f 0x2d4e41b85551065 0x2d5637f84890fed)) (q (w 0x1df25abc5550f1d 0x40c2e34b599622 0xd6c3864105820a 0xd7c151834296b7) (w 0x7b45a782f296bb 0x3741954b5f8042 0x2d8e21e820c96c3 0x15e615782a30af1))) (q (q (w 0xbca5aec12916b9 0x7cc1784b658192 0x226644c84b896cf 0xc1c21e80a70c09) (w 0x2da602189448c0b 0x2db60f98b6b91f6 0x1b025b7c29d05c9 0x1b025b8c0c50196)) (q (w 0x24369800d001e 0x2432f4b738da6 0x2dd6407800f001a 0x2dde00780090389) (w 0x20825bcc2a505e1 0x1bc25bdc5270a4a 0x13d450b4b7d820e 0x15962b2858e942f)))) (q (q (q (w 0x1b325bec11516f9 0x1cf25bfc0b10142 0x2e06006800f0012 0x5740ab803b00a1) (w 0x14117826a80a3 0x42c08a86e09707 0x2e1e08486e8970b 0x2dfc36280a30ef9)) (q (w 0x2e063fd8b809713 0x3400780090c59 0x3c5674b8b9016 0x2e3605882e6959f) (w 0x15ea51fc107147d 0x5fc1b84b8f8816 0x14744004b918602 0x12b25cac7ff1727))) (q (q (w 0x12b60ab8153009a 0x131a2a5c3d70a95 0x2e660d38b9788c2 0x2e6e36a817f0e35) (w 0x115e1ad848908ad 0x25f25cec1a7112d 0x1b94238497d83b2 0x2e7e28e87e08dcb)) (q (w 0x2e8e28b8ba18fbe 0x58a5d2c9590005 0x18a25d3c11500b2 0xd544f14ba98916) (w 0x2eae08f889c93c7 0x2eac0b64bad95a2 0x123424586309757 0x2ea62468ba8975f))))) (q (q (q (q (w 0x290a5d8c543163d 0x14743ef4bb38242 0x2ede092889c976b 0xcea433c11d10cd) (w 0x17d40f24bb9843e 0x227200cc0190b82 0x148c3ee4bbb8082 0x25125dfc7df177b)) (q (w 0x4442dd4bc183ea 0x2f1627a858e9787 0x13ea5e3c4610b21 0x23d42a044fb83d6) (w 0x2f2e27087e11793 0x285455fcabf098d 0x1f6c0b981870fae 0x2a2e54584c6979b))) (q (q (w 0xf6a5e7c6a90dde 0x15242a686390ab6 0x2b428581151462 0x2dbc19a83370152) (w 0x187c39f86110cd2 0x156e14e834d06e2 0x11cc31c848507b9 0x2b401b85c708e2)) (q (w 0x212443d83390152 0x4542f086111152 0x23441388bc887bb 0xf7430f837106e6) (w 0x148c3f087dd179a 0x1df439a87c30a3a 0x150c3d6834d0b46 0x2f3c3eb43dd8fbe)))) (q (q (q (w 0x5cc0c3818302f2 0xf743ea44858fb6 0x1b321eec7110b36 0x1f7a242c17f090a) (w 0x1f8c39a87c30ab6 0x1eb438884850efa 0x23d452585928ab7 0x1f7c2d0851d0a46)) (q (w 0x234417c85a30fb6 0xf742ad83010d9a 0xf763be87ad0f2e 0x156e0808a0b1271) (w 0x292e04e810102e1 0x1cfc3088b6f066e 0x29c449c4bc9853a 0x19344d14a718202))) (q (q (w 0x1f5453883370c2e 0x2f3e0d384c6979b 0x1b325e8c03f1139 0x9c45e54bd395a2) (w 0x9ac5808bd09797 0x29c419c4b0180f6 0x16b44e08b150a12 0xd343eb84810972)) (q (w 0x184428e87e10faa 0x227c310868d0c3e 0x13b45954a718c4a 0x142413784730b52) (w 0x29c42ad8339043e 0x188430888a90d1a 0x13b63ea834d0c3e 0xdc41b98bcb11a1)))))) (q (q (q (q (q (w 0x1eb41a6851d09da 0x13b65df859b0fbe 0x63c3668bad0ddd 0x5bc0b6807b032a) (w 0xa3c5cf455b82e6 0x5b4580855b0d52 0x1f7c276817302de 0x13b61ee87970f5a)) (q (w 0x29c61b88bc90c3d 0x2f263f18bad869a 0x70a5e5c34d1799 0x13bc5428391075a) (w 0x147429188f50fba 0x1f5c5e587df099a 0x234418086cd1732 0x1f8c14e87ad1792))) (q (q (w 0x2f4c44e4bc98efa 0x9bc5b7803f0602 0x23ac30a81e10c12 0x274080807b066e) (w 0x2f240b9816f02da 0xf7427687e3053a 0x1e5c3be87ad069a 0x78404e88ea89db)) (q (w 0x2f2629188f491d7 0x16ea5e6c1e11109 0x2f2c3d64bd1815a 0x27045df4bcb8b36) (w 0x2f2c36680d90fca 0x1f843d6834d0902 0x2f2e2cd87d5176a 0x2b440b680811775)))) (q (q (q (w 0xff449c4bbb834e 0xb9419b809d0202 0xdc430f873f0c22 0x1f5c5dd86cd0602) (w 0xd3414c877d1796 0x2c021fec59b0f5a 0x5b40b786a9051e 0x1f841fe81730ab6)) (q (w 0x1eb42768797176a 0x2040b843fd87ba 0x13b41fe82b900fa 0x184449243dd87ba) (w 0x148c0f587dc87fb 0x1f9a276c7df04da 0x2eee1ee855b8b2a 0x1925e5c1eb177d))) (q (q (w 0x120c3ad4bd38056 0x2f5e2cb87d497ab 0x184419b8bd9822a 0xa743d683730c3e) (w 0x1c44138877d0fc6 0x158e1fd856297b7 0x15242a68673110a 0xdc28585bb03c2)) (q (w 0x2a4056853709de 0x21ec3f087dd0676 0x147429181151092 0x165c3ef84cd0faa) (w 0x1f9c39a87c30b72 0xd1c1a287e3053a 0x19a4308873f0bc2 0x139410280188ce7))))) (q (q (q (q (w 0x23442c0888516de 0xa7439a87d90fca 0xd1c1a4877d0fc6 0x2ed447a40198f5a) (w 0x78427387dd09de 0xdc0b144c98992 0x2b40e081110676 0xba417f81c18152)) (q (w 0x152400c84c905c6 0x19a442686730aa6 0x188c2f0873f0c22 0x1df43f1829d0c3e) (w 0x663d683470692 0x163c3ef8537173d 0x70417444e78b72 0x184433485490992))) (q (q (w 0x1f8c14e85e10e7e 0x1aa421684b08383 0x86c14587e10b26 0x2e82258c7d7051a) (w 0x12c42f944c98512 0x15bc0e086530992 0x234417f84e70aa6 0x1df400c837505f2)) (q (w 0xd1413887e704ae 0x663d683470692 0x1f6c00c81ad0ba5 0x1f9c5ed87110fce) (w 0x1f9c5ec83fc8033 0x1f7c28e8bc88383 0x2c245de44b18b1e 0x2ed43f085af0fbe)))) (q (q (q (w 0xbe446884b18962 0x187c273c3710993 0xf743f387970382 0x25416d41c18f5a) (w 0x2f2c17185f305f2 0x16e45d1826d03c2 0x242c19d45af8f2e 0x181c3ea8613022a)) (q (w 0x1e5c14e85af0b2e 0x19ce27b85408b5f 0x15cc29183850fba 0x13b428a85f30fbe) (w 0x1f9c5d18ba10fb6 0x14fc3f044ed87ba 0x16bc27687df0a3a 0x1df43f183dd0fce))) (q (q (w 0x1e5c00c81c1068a 0x13b65dd871107ba 0x1f9a2b9c9f10f59 0x187c2b983dd09ce) (w 0x1f8c14e83370c22 0x1bbc1a581070efa 0x1c4427687970f5a 0x165400c44e79776)) (q (w 0x184419b81070dde 0x1f9c13883730c3e 0x1e5c0e087110f5a 0x139c14c871107ba) (w 0x16e40d583c68033 0x764166815702b6 0xacc005808100ee 0xd2c37785950572))))))) (q (q (q (q (q (q (w 0x1e5c2738019068a 0x663d683dd0fce 0x1e5c14e8bbb0fc5 0x1a1c51f41c18efa) (w 0x21245eb42b9820e 0x1f8c5b7860b0b9a 0x1b345c483011776 0x1f9c3be87970032)) (q (w 0x6638887ad07ba 0xf1e30b864d139d 0x12743ea8115066e 0x24d2273c47b0e22) (w 0xcc2dd44ed820e 0x26840b180a9015a 0x52c11c85c1020e 0xcdc30b85dd0b9a))) (q (q (w 0xdcc1b882ff05f6 0x1df439a87d90f86 0xce083847b0f5a 0xca0a5c4fd0a81) (w 0x1c4427386ef09da 0x8e645489ce8067 0xf1c19d44e78c3e 0x2a405685bb006e)) (q (w 0xde08a816102c6 0x11bc25c83d50885 0x178c2f088ed0ca6 0x17e447087e3006e) (w 0xbfc23185c10396 0x1f0c17c88d10606 0x3743be87350fb2 0xe563d68115072a)))) (q (q (q (w 0xa0435481ab17a5 0x1f643e180370b82 0x273a01bc2710e6a 0xdd401b85e311da) (w 0x1f543eb84e7072a 0x1bbc24e89fd094e 0xcc1a4834b068e 0x1c443d6877d0fb6)) (q (w 0x19243ea403388f6 0xae201bc47b093a 0x2e2401b86ef0696 0x70400c80330d9a) (w 0xf743f3877d0f2e 0x1c4424287110f5a 0x16543f140198f5a 0x1f9c2648a708067))) (q (q (w 0x165453887e2806f 0xc0400c83dd0fce 0x219c5688baa8383 0xe56580816c8573) (w 0x6415cc19f0571 0x9bc0808bb8878f 0xb8c04e81e102e2 0x156c3f1829d16de)) (q (w 0xdd430f873f0c22 0xf56366830104e2 0x19ec43c899b0fc1 0x182c39f889f0c3e) (w 0x2c5413681e105c6 0x1f5c36683010fca 0x2c245d1822e8887 0x25a43f08ab903fa))))) (q (q (q (q (w 0xdd4080828502e2 0x1cfc309861f0676 0x7845e582e30c0e 0xa74135826d043e) (w 0x68c0d086a90886 0x1b341808bbb0fc6 0x1eb400c83c707aa 0x1e5c3be83dd0fce)) (q (w 0x110c1ca816e8887 0xf1c3cb83dd07aa 0xe563be80190f5a 0x6641e3c4c50fad) (w 0xe540b982b90d9a 0x24e21cac0190f5a 0x1f8c14e83370b2e 0xd2c3be83d58b2a))) (q (q (w 0x1aa4558861f0c22 0x1bbc3d68271034a 0x1e5c00c83dd0fce 0x256c0194443872a) (w 0x1f9c3be816d0202 0x1844221801907ba 0x1bbc1a583730c3e 0x9c43d68797072a)) (q (w 0x5cc0c983c68067 0x1bbc3d68033078f 0x7043be4033872a 0xd2c01986cd0316) (w 0x1eb43cb83950dde 0x641ee80368067 0x1eb41ca86ef0696 0x1e5c3f1877d0066)))) (q (q (q (w 0x1bbc3d683c71776 0x2ae40a04033872a 0x220c0b6807b173a 0x1f6c45b84950352) (w 0x6401983dd0fce 0x1f7c4e68bbc806f 0xa2414685f30ade 0x290c0a88a8e8383)) (q (w 0x1f841e686a90342 0x12ec2168b150382 0xdd4312889f0972 0x1f5c0cc847b04e2) (w 0x54615c86cd094e 0xc040a885b30a7d 0xcc3be82b90d9a 0xf743f387ad0032))) (q (q (w 0x24e423841519742 0x1f9c3cb85970faa 0x22a4019847b07ba 0x1f5c0c983730c3e) (w 0x1e5c0a886ef0696 0xf520e0c2710f5a 0xdcc15cc61f0c22 0x1aa415c8ab0872b)) (q (w 0x1df413881c1006e 0x1bbc1a583dd0fce 0x7063d6879702a2 0x1f5c0c982b906e1) (w 0xd2c1ee87e70efa 0x1eb43cb81510dde 0xff430f42b991a2 0x24e4354818f06e2)))))) (q (q (q (q (q (w 0x234415c8495006e 0xd2c01983dd0fce 0x1eb43cb81510dde 0xbe425842b98382) (w 0xd2c2ca87e314e2 0x1df437787d70326 0x54400c83dd0fce 0xae40e087ad0f2e)) (q (w 0x1f8414283948033 0x1bbc0c7834b0296 0x6445b80370d52 0x1f6c0a881c10572) (w 0xf743f3877d0f2e 0x256a00cc0330f5a 0x256a019c61f0c22 0x14943ef40378c26))) (q (q (w 0x640e0c76102a3 0x247c1e183848033 0x4345e142b98a7e 0x2a60548bd0872b) (w 0xf1e252897b098d 0x158c2a643cd898a 0x17c433b81df0a92 0x1c420efc5c10b92)) (q (w 0x102415c43d59712 0xf7621684be8573 0x9b4138821f1471 0xff608a81f311f6) (w 0x14fc2a085191435 0xcd403682bc8887 0x2db45de42bd8672 0x12963b087df0032)))) (q (q (q (w 0x1292258c1f304d9 0x21d419b415182a2 0x187c2f086111092 0x2272252c11506e6) (w 0x8744e444c9816e 0xb2416782f089cf 0x2854333894489db 0x156e0f38b1e8a33)) (q (w 0x1822b1c1b10989 0x2464410457381d6 0xc0c1b845af9046 0x17e618186e68be3) (w 0xa8233bc3d70ba1 0x12043fb42a18c06 0x16942c14603907a 0x209a343c67b06e2))) (q (q (w 0x148c32f47358a46 0x147437d47d98c5a 0x176408d47db8df2 0x1494417411b8b7e) (w 0x1766291882e8b7f 0x1082411c5251061 0x9b4001487586ee 0x9c40f0825b10f3)) (q (w 0x6fc03682a084b7 0x6fe28e87f280db 0xdd2150c26b0005 0x23d617f88e18502) (w 0xa485c5270005 0x26c44e149198a4a 0x2c42de491f8162 0x10b445c45bd8c3e))))) (q (q (q (q (w 0x24e64888002926b 0x1eea4d8c4810b55 0x14743ff49c98a3a 0x3b607682da939f) (w 0x9aa4f8c5250f71 0x1b1250dc229050e 0x1b222fbc9470bee 0x1afa4b3c94712ce)) (q (w 0x28fe20b8b89014e 0x9b2538c8fb0005 0x345bb4a8f83ce 0x2dde18f85909603) (w 0xa445cfc5170a7d 0x2b3e40b8ace9743 0x2e8e35c83030d45 0x1aaa5d5c1c305e1))) (q (q (w 0x20da35dc6bb0902 0x1fca5dcc6fb06b6 0xdca5ddc6fb0212 0x184c30f833904b2) (w 0x152a5dec5e30bc2 0x2832336c95b0cda 0x2c7a506c4350606 0x98451c4b1f83de)) (q (w 0x4545de887b04be 0x9844a44a39869a 0x13542bf426184be 0xd2c5de494989ae) (w 0x26f624089bc9787 0x1dfa5e4c4f50b25 0x2e325e5c7d50162 0x4a45db4bd1917e)))) (q (q (q (w 0x2f4e4f18bae976f 0x20ba5d5c1c71755 0x187c50442238446 0x2f5e02280609413) (w 0x1a6a2bcc5790b21 0x18725ecc1930336 0x15a42c84bdb816e 0x10d42c24bdd863e)) (q (w 0xd7c56b4bdf8606 0xd7c2f94be186c2 0x17e62fc86fe97c7 0x19120b3c11f02cd) (w 0x2f960068009001e 0x2f9e41884810fe1 0x45e08b81190b89 0xc4a5f4c5270f6d))) (q (q (w 0x5ec37543138c1e 0x2fae24186ea8c1f 0x27725f6c42d146d 0x4a43994bef8a2a) (w 0x9061208b0097e3 0x1e8438e8ba70d65 0x6643dd4ba78fe2 0x6043644bf38db2)) (q (w 0x66435f4bf5830e 0x2439d4bf7830e 0x1af239dc00f001a 0x1b820c0c18102f6) (w 0x6060c086bf031a 0x1cea5f2c81317c9 0x110441e473b8fda 0x123c37f47ed8dbe)))))))) (q (q (q (q (q (q (q (w 0x20dc24786fa97f3 0x1b7c21b87e697f7 0x2fe65fc883c97fb 0x1bea5ffc4370da9) (w 0x2092600c6d9031a 0x300e3f7882914f6 0x16435581150d49 0x2c7a602c16502c2)) (q (w 0x245a84b1f83aa 0x2bbc3cc4b51801a 0xffe05b83fe95df 0x10ac07c84070135) (w 0x1bc204dc0c31692 0x13ba603c9a11092 0x7be0f78c098436 0x1f82605c3ad1755))) (q (q (w 0x1f7a606c6d9086e 0x10dc3cb4c0f9636 0x32c0b74c118d8e 0x3056292865e9827) (w 0x2dc260bc59512bd 0xb7451f4b71817a 0x30660d089e8947f 0x110a545c1ab1515)) (q (w 0x2ca415c444383b6 0x2ca614884428573 0x712161c1930585 0x1f0a60dc0cb018a) (w 0x42c53b4c1d946e 0x193c2e7833694ef 0x308605189a0983f 0xd0a611cc190e79)))) (q (q (q (w 0x276c2344c258532 0x2c343cb49db898e 0x1c7c0ba86fa961b 0x131c1cf89da984f) (w 0x30ae43a87c29853 0x30b63ef843d0dad 0x30be37b810b0fdd 0x1e6a618c2ad038d)) (q (w 0x1bea3cbc797086a 0x308636c871f1842 0x30ce41885231051 0x209641685231049) (w 0x30863f08c210f45 0x30d640384350fcd 0x30de3d085230f3d 0x30e637b85230df1))) (q (q (w 0x30ee3f785230fe1 0x1b6261ec0590d65 0x5d43794c27984e 0x2bae57586f2987f) (w 0xcda2adc1d50ab5 0x310e1a98c41820e 0xe1259dc4891675 0x12462488493142a)) (q (w 0x17cc59f84351701 0x1f8421a88008927 0x1e5c3d34b3f906a 0x2e0624187f68f2f) (w 0x2d92622c1e11289 0x8a45804c47855a 0x312e58b816c9893 0x238a626c2b116c9))))) (q (q (q (q (w 0x2fdc38648e38192 0x65c3534c4f97ea 0x1e4c0cc86c6832f 0x1a5e0d0869698a3) (w 0xab615680c903f5 0x26c2629c0c311c9 0x2862331c4810cc6 0x2fc262ac2f7010a)) (q (w 0x1c340bd86eb024a 0x30c264417b95be 0x2b7e05e8bda8993 0x2f6e09681210ca1) (w 0x1b22481c9031171 0x5cc0b64bf1832e 0x2f40c686c898af 0x5cc08f816f0dd6))) (q (q (w 0x183e307870c831b 0x10b421a842b02a1 0x1ec26486c098b3 0x47c05e86bc8993) (w 0x1ec56f86c098b7 0x314e62986c098bb 0x295a62fc1ab02a5 0x197432b8627109a)) (q (w 0x14cc29789f294af 0x2d82297ca57097a 0x314c5d581cd03a2 0x295e5f587ae93e7) (w 0x183c0c981870dc1 0x1edc0c3871a8c1f 0x27ae4f5816e96c3 0x4945f5c1870c39)))) (q (q (q (w 0x1cca630c60f02f6 0x173c4924beb97d6 0x318e4548470924b 0x319e25c8c658ca6) (w 0xe1c1c24c69822a 0xe1248bc91718d7 0x10ac1f083870756 0xb44077832a87c3)) (q (w 0x297417b808703ce 0x32415883eb189a 0x15442ca8b8e81df 0x4b4098865a971f) (w 0x1edc29187b898db 0x107c4cd86cc98df 0x195c31388cb109a 0x2c5425c865d0ca6))) (q (q (w 0x12d40b8809d017a 0x30ec2418c3898e3 0xd8c6124c7198e2 0x1d84265863f13a2) (w 0x2dec3b587710eda 0x10c0cf809d162a 0xd8e25a89e902e2 0x1cda265c19f166d)) (q (w 0x2b3c31f84810b32 0xa2404e8b5d0be6 0x24440b8804312b2 0x31c42658b1506c6) (w 0x12d42d7859d18de 0x17ce5bd800286c7 0x25645ae82890e75 0x1d8a39bc22d1222)))))) (q (q (q (q (q (w 0xd8c3f787370a4e 0x2c2c2d78c6f18e2 0xd8c2ff8b0a86c7 0x12042cc8c3286c7) (w 0x20945df843512fe 0x1cee61d859d0e6f 0x1d86084848318cd 0x9c42cc88a71061)) (q (w 0x3da3b1c5231222 0x29f40168407036a 0x10ac4ac838707e6 0x31bc3b188430186) (w 0x209461c8761085a 0x16bc25a85f3045a 0x1cec1b1815f0016 0x1cee2918b7486c7))) (q (q (w 0x24444ac82890019 0x1d861168523101e 0x24444ac82891715 0x17cc1168b5d0ec2) (w 0x30ec2ce83630b5e 0x1d8615689f286c7 0x1f7421a85991805 0xd8c00187610a4e)) (q (w 0x30cc53d88248ec3 0x10d45df4763977e 0x2bc23b1c7630ed7 0x1db661988250902) (w 0x1d1a3b8c96106e9 0x1dc43108c330902 0x10b421583d118de 0x311c17c80c90eda)))) (q (q (q (w 0x28ac0f38aed0b32 0x1d8439b89f30192 0x30ec2ce83630b5e 0x1c7426586d686c7) (w 0x1c6c26586d48e6f 0x21244cd87370a46 0x232c31385e90cf6 0x1cde21a820d0c86)) (q (w 0x1c743a3c1150c95 0x1c6a4b0c5230ec3 0x5c44b087478e8e 0x120c61c8737013a) (w 0x31bc412897f07ae 0x1cde0a88435186e 0x2122470c30f11c1 0x1c7436b89619402))) (q (q (w 0x1c6c4b086d493a3 0x27406189d10a46 0x12a40ad496198de 0x30e461983650132) (w 0xe144fb8769001a 0xf41d582710512 0x203c04cc04304d6 0x2624e8c3870a46)) (q (w 0xe1c0f389d11016 0x17fc00589611432 0x30dc2f985af0e6e 0x3204ccc6f06c6) (w 0xb414480fb062a 0x79c0218a7d04d6 0x316450c83f3080e 0x1b5c4b0c0c3070e))))) (q (q (q (q (w 0x10b40058523101e 0x258442149d18882 0x26421689d11016 0xd8c00584b50e6e) (w 0xe1204cc5af0be6 0x1424113473791fe 0xc3c11d82bd037a 0xdc42d68a331292)) (q (w 0x189c2e7868d109a 0x195432b8769069a 0x120425c8c6f0cba 0xb7421a86559866) (w 0x95c01886549293 0x258629186d68cab 0x202c1f048439086 0x203c1f049d18a46))) (q (q (w 0x12d442180c313a2 0x54432a8441085a 0xc416e8c371292 0x17cc2ca82570a86) (w 0x2a3a04cc09906c6 0xd3433143e1851a 0x1d8232acc330aaa 0x30dc21a85231576)) (q (w 0x5441eb80990fb2 0x2aec3a3476186c6 0x20943ec83d70ec2 0x54421a8099186e) (w 0xbe44b2474786c6 0x21342bf858309c6 0x12e432986570cd2 0x1e943d484810aaa)))) (q (q (q (w 0x195463744e38f3e 0x138e41280c909c6 0x21c4ac82a50dc5 0x120c1f18c390126) (w 0x1c7447f8c69070a 0x148c4078abb070e 0x156a049cae30192 0x21c1528b8b160e)) (q (w 0xe141f1842b081a 0x24c405838711fe 0x138c571822f186e 0x27cc06485af06c6) (w 0x24e3a385f30132 0x12042aa834d125d 0xf8e17c8c3318de 0x1884144868d14c9))) (q (q (w 0xd3418a8371159e 0x1ef441d86db0902 0xbe422085af07c6 0xc5439d8b8a87c7) (w 0x30dc1f18ae31086 0x31545b281e709a2 0x24c2208c59010a 0x12d43a389f30192)) (q (w 0x16bc2f9809906c6 0x194c11c870c8127 0x1f0424084b91576 0x198c59589a48473) (w 0x25245f3834d0232 0xf8e2a184cf1866 0x8e40a882570a46 0x26461b87d90562))))))) (q (q (q (q (q (q (w 0x17cc049859506c6 0x4641128338881b 0x19744a483e30b9e 0x20a4240834d0972) (w 0x1f641588239081a 0x16542a1825702a2 0x2642f98093186e 0x3bc4f9411986c6)) (q (w 0x54421a811881df 0x2642f9809301de 0xb242dc409386c6 0x99a04cc2b7059a) (w 0x30ea077c28d03ce 0x226461940938126 0x167c0494119904a 0x94c128815a844b))) (q (q (w 0xffc5ba8239953a 0x148c36b8c0b011a 0xffc11c800e84a3 0x202c36a8c0b011a) (w 0xc4461c855b04a2 0xa4c23d848f05f2 0x30dc412834d0232 0x24c11285f318de)) (q (w 0x27ca11ccc330b5e 0x10d40a888e3075a 0x8940498239085a 0x24c2cd80930b2e) (w 0x31bc1ad8c388127 0x4a457281191866 0x1d8c61d41198126 0xbe43b68c3a844b)))) (q (q (q (w 0x46411289f3188e 0x2bac45386c88233 0x30c36787ed0db6 0x9ac138876b0856) (w 0x24c25a803f0252 0x464220842d0be6 0x894264842a8187 0x10d421680930186)) (q (w 0x30e2061c1190882 0x30ec4128c33114e 0x4a4135827118de 0x20c1fa8c53007e) (w 0x24c08c84410186 0x1f62061c5a10be6 0x30e208cc1370272 0x9c46198c6f076e))) (q (q (w 0x4ac5bd800304d6 0x24043504225807e 0x30dc6378c390aaa 0x1f6409388251866) (w 0x26a112c119044a 0x29f449781b505f2 0xc2aa834d091e 0x30dc6378c391086)) (q (w 0x4ac5bd88251866 0x110425a803f0266 0x1f64216843502a2 0x10b421a815111c6) (w 0x16bc0618119044a 0xd4c44c409b8126 0x4662cc809a8187 0x9aa095c9f31139))))) (q (q (q (q (w 0x30e400189f704e2 0x31bc61d8b7b186e 0x4640498141007e 0x50408f87d88283) (w 0x46404985b70126 0x10d4020812a8283 0x6e2095c0930282 0x2b8c078822f14fa)) (q (w 0x2d940fd89eb0856 0x1ec040800b082e 0x30e20a0c11d0106 0x30ec4128c37156a) (w 0x12d408e814102a2 0x20c62c809b0b5e 0x464049812b00f6 0x6e61eb864a8283))) (q (q (w 0x4040a88c3b104a 0x1ec08c808318b2 0x1420fdc0930256 0x16d41478917036e) (w 0x150426e85150b66 0xbdc17c84d113ea 0x31bc0018ae316ca 0x50409e81fb16f6)) (q (w 0x1ec03a808318b2 0x16bc25a812b0102 0x165c08c809b0126 0x1043ec40518136) (w 0xdfc1c1869e80eb 0x154417984df0af6 0x1d4040807b0106 0x14404985af0b2a)))) (q (q (q (w 0x2e3c5b24051899e 0x66c0cc869880eb 0x26e2938b608127 0x466028800318ae) (w 0x5ec098819317b5 0x64c0cc8c5a8257 0x5060b9818d02de 0x1ccc0cc8c5d02dd)) (q (w 0x5060a0815f02e6 0x5040c6c07b02dd 0x464028814182e6 0x183c0948c608233) (w 0x46404d800283f7 0x61c585409b80a2 0x4660288c5718de 0x2f6437581910d4d))) (q (q (w 0x8e659a8bea844b 0x2d9421580f300c9 0xac1c940f3851e 0x313c0b9806504a3) (w 0x3cc25a8185051e 0x8e4040807b0106 0x5046278185051e 0x1440b984b50232)) (q (w 0x209a028c5af0136 0x3ce028809b8bb2 0x185c1b8886b066d 0xea44bd41198c4a) (w 0x8e60f889448283 0x9b413782171891 0xade153856a84a7 0x2eac17b80bd0655)))))) (q (q (q (q (q (w 0x7440e681c3038e 0x11142258736838f 0x1a2426d8a4e86c7 0xd8e226836287c7) (w 0x103626d84dd0a71 0x16a2220c4e7163d 0x28fc1ea4445925a 0x13264308b6e87ab)) (q (w 0x5ba26ec18f0d31 0x65434d44e3819a 0x31c233456b8316 0x137626e86bc88cf) (w 0x14122bdc005075d 0x27d22dac1c3039a 0x92c02945b7887a 0x246a029c06100ca))) (q (q (w 0x75e0ee81d70646 0x13d4277820f1649 0x103c2a841dd942e 0x4c4322420f8806) (w 0x8b4544440f825a 0x195609889888bb3 0x2f920dfc1bf0fe1 0x15ac26e46638a3a)) (q (w 0x15ae4b3877889bb 0x1b62344c9c90f71 0x1a7e18086d70a3a 0x1a6e0c181790d35) (w 0x11ba350c51d0e3d 0x61c3dc4737822a 0x66c3d7473b8ffe 0x66c35947478d56)))) (q (q (q (w 0x1d8e39d871c8ec3 0x1bac36481750e19 0x1dae0bf86bc82eb 0x1b5a3b6caaf0f5d) (w 0x21023f6c7b90332 0x1ffa414cb910142 0x15a44e647618ec2 0x1b440ca86ac9087)) (q (w 0x173c15e40938126 0x229e1a687ba90d7 0x1daa471c31d1691 0x6c4263476b82f2) (w 0x1fb63f687fe91ff 0x1c5248bc34b1265 0x183c3d886f302f2 0x19ce14786728c1f))) (q (q (w 0x24b604680b901ed 0x1d2e1a5874b1341 0x24ce0498bf10f61 0x252629085251055) (w 0x27d24b2c44b116d 0x21cc3dd49a58606 0x27462fb837490e7 0x1dac35f818b0dc1)) (q (w 0x22043d0417582ea 0x220611681c48ed7 0x1a724f5c1a9098d 0x20024f9c6e1031e) (w 0x1c2250cc6fb0326 0x230251fc781030e 0x10941794a6584e2 0x1a6e34d89f2953b))))) (q (q (q (q (w 0x1a4a4f9c173098d 0x9a2349cb3b1296 0xdd4173827103c2 0x712134c6270c1a) (w 0x34617b80d10192 0xbdc17c8299126d 0x107a49bc1f31552 0xf54384494b8c82)) (q (w 0x10340a043d59712 0x2a7654e8550955f 0x2b961c980050c65 0x1082372c10b0dc9) (w 0x25b425f4aeb918e 0x5844248b8695e3 0x5560228154960f 0x289a191c2d30645))) (q (q (w 0x12c40014b1f8c3e 0xa961528b649657 0x18ba064c0c91229 0x58a48ac391075a) (w 0x2c645e24b37820e 0x2c0694b19862e 0x1bc3154b3b800a 0x145c54b406f87f2)) (q (w 0x18ae2b689cc87f3 0x9364ee824d0745 0x27c071806902c1 0x5ac08e862e80d3) (w 0x1adc0b38ab7013f 0x1b6c0c986fd0336 0x5cc0c387210332 0x2ec60c862e82cf)))) (q (q (q (w 0x1bf435b8167016a 0x64c0cd87210db6 0x18ba0b3c1870332 0x1ef25a4c0bb016a) (w 0x2e74390416782ce 0x63c37e84a10306 0x1ef40b38803102e 0x15cc2634b5d8d6e)) (q (w 0x5b40b78b490076 0x2d740b3880302e6 0x5e454586fc8ae7 0x2d743de85730e42) (w 0x15ce0b38803102e 0x188c42687050b09 0x2d960b984c496bb 0x15ce2b981671006))) (q (q (w 0x12845c3c39f13d5 0x1c840b38803102e 0x1bf40ca86b702fe 0x1ef42b986db0316) (w 0x2e2601089448ae7 0x59c40185730989 0xc54567416782e6 0x2e3e292882c8ae7)) (q (w 0x11b2100c20113c5 0x8343d74bd98902 0x2fc60be86c897b7 0x2d8c2aa88cd1305) (w 0x2d8e46b841e9307 0x247a601cafb02e1 0x190451b4c0b853a 0x311e1468002984b)))))))))) (q (q (q (w 0x2cf600680091679 0x2c02624c043045d 0x18da190c321063e 0xe8c2a0851509fa) (w 0x2b942dc46378a7e 0x13f427a85370b12 0x9ac13c45898c6e 0x15ec561427984e2)) (q (w 0x161c2a0457b943a 0x29c3bc45878b72 0x8d419c46378d92 0x17dc2b54235847a) (w 0x129c0d784c2847b 0x2b9614e82e88ad7 0x314e25381a30985 0x13fc47984cd138d))) (q (w 0x212c2b68b2891e7 0xe2409f49c78a2e 0x3c00680090a2a 0x137c2b7824d13ba) (w 0x4fe4e6862b11e6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,117660227911766),(15,11275534473),(19,1139547610225057952),(25,11843327642267988451354),(27,15385102504420222361626),(40,9150620989088540336225),(41,7526992243785515221128),(52,708186330525489717430808944659),(53,58654213782778251633642296189116481565),(54,282270278373146871828672757766),(55,16617236416925606785221221818539524102),(56,9298280541963484430557),(58,5030639288877022623496438497558675),(69,212523165492200682788326650029407069528578917757329434),(73,1008889889078911009),(76,76473487377727441545355410),(77,16644882552),(79,599211341913680401271933157490),(82,1121523315305160857),(84,117570471175457090184601610),(97,2535600816706162261670368614023197),(100,972895731307700371),(104,64986515114354248252702858),(106,963870386419859607),(108,4464548965583463874585),(111,6715331001493094449206),(112,1121530463137489065),(118,604180330333784201347477020825),(119,1085468127255675049),(121,1117019163707097185),(130,123615100178952994481725446),(139,122407096840672632358789126),(140,1059731987518848873676346228762),(141,1825580289944514897476308764278790),(149,6899798441129268748321),(157,8043492070650799120522),(158,981886983952629915),(159,1139547611097522392),(160,1121521666642108633),(165,136905372541104),(168,14362820694),(170,66496823744058005491163275),(179,16241279009),(186,86871888822305),(189,6899780415183403876385),(192,711654513232846881),(194,123155906691105),(198,87971601801363),(203,648571676950536217),(220,517963990832963610),(223,16107913306),(224,14362722390),(225,91819019944070),(226,94018043199622),(227,9150409306712719835270),(228,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,99515601338502),(235,136904567079064),(238,9187564043226314096814),(239,4125806661722910743014263376384913609589063714),(242,10847144907794660253702),(244,56523923687580201645129758),(247,1040455771018895529),(251,8929264565456209174663),(252,8892375604000712196296),(253,6899793937529641377825),(254,1035927981128999046),(256,1012672734756945604285275889698),(262,12618090910408166268950),(263,1094498969097773234),(264,9335174030106943537182),(266,128104917229737),(273,1116994973847191595),(274,85771571437601),(275,2150183021712667094620374800023562),(279,102266125508746),(282,1414190210337841178),(284,837770147750035591),(286,136351656902713),(287,1121531013564825817),(288,1026919682966642856),(294,136905372786861),(295,720663362091008147),(296,8486466128349022462086),(297,8412557572458780418214),(301,3288653839),(304,19647258443764787920977935),(308,1072108970797933207916078432278),(316,1080957378721488945),(317,16108011694),(319,123616834470152191827386402),(321,93696068076206599713513494),(329,309521584070535900715876286496),(333,11585118260682304167978),(335,282280554095039643588122443794),(336,11812552750),(338,968375087236817043),(341,14564114486),(342,69521167570066619963170950),(345,1089973376620331187),(346,56826413423925238221193362),(347,8966135550450710536373),(348,132505983983792),(350,52174511276858908223245567086349860904),(353,4612122915974116999197),(363,1121523863249158325),(369,11437499272096421175334),(393,2434136759790973803798492227059736),(400,9187505471138766872729),(401,1103483625746530456),(403,136351858475160),(404,11806208971939372072977),(433,76473450457222097026097367),(436,851282596235452572),(445,277328795487568756363026300994),(448,9298280542513911234761),(458,117570471193471488694116358),(465,136905372786864),(475,4612122915974116933661),(477,10551929440923711389721),(482,995390085313699978),(483,9187505493132287672477),(486,1121521666641625245),(487,1139537714620408029),(490,963870386419859479),(492,4612208486017445355549),(493,12470404365078758055954),(494,15101296729),(495,12470512453668838203410),(496,132503433502889),(497,1135043461714329800),(508,139104395698349),(510,4685689757393031021134186086137887),(511,828762948898070675),(518,1974501),(519,8855279415932480438384),(530,119861331779735),(544,8929264587446643253417),(545,1121528812594921645),(546,37783211994006760236449824),(555,37783211917454912755327005),(556,7708108006276379231926934898696224),(557,1135028616763703452),(558,1135041812513890484),(563,1094493471136538771),(570,133055739748507),(572,76171514204269013099806900),(578,963817603619627039),(584,76171219006822039359824091),(585,74961665921321318558793817),(588,1026942225773822109),(589,37782916796576829731733536),(591,126458200129675),(592,1026944424931295389),(594,3732416480631746550397719739105311),(598,41875225666782005104206695762565955729),(599,1135030266232520860),(600,127005875372207),(601,9298172442926029996188),(612,13909362977973501091862),(613,824246153520562329),(614,1982691),(615,1884387),(616,16644907175),(620,124806650757288),(622,702645114417717281),(625,118208238706823),(627,1040455771153162409),(628,132502896558225),(630,103916131229862),(633,13282160193960348811304),(636,1044962122311000233),(637,1121523315976298665),(640,1080992019110232232),(641,1117020816129196200),(642,9150666051479267508390),(647,4464634531228745654297),(652,623994626103823074597868527782),(653,138554371711148),(663,36574175444400737622622240),(677,111829918476942290041921591),(683,13872496542212319518776),(685,8929061902373466005673),(687,297140974714950986839901093940),(688,2515308503280075497729613917339700),(689,123709823328401),(690,1139547611231748280),(693,1139534415279661201),(697,73146838206245638688153714),(698,1135043461982863572),(699,1117027414004367540),(700,623997043402050974995499638963),(701,9187514501980608995532),(707,626472924403067043765988851888),(708,626472924403053531867393786041),(727,1966310),(730,74962256293718157952106630),(731,596758430023414470365864525849),(733,14351864145614343323654),(734,11843201539279130345503),(735,16643981359),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,4280162592940008104018),(742,3514655),(743,3547451),(744,13651153631026661179442),(745,1139536065151107225),(746,3514649),(747,3547417),(748,8486344547104015343750),(749,1292583676697788442),(750,3514653),(751,3547421),(752,3383583),(755,1121530462063755417),(756,3547423),(758,2271889873848535090615370251567138),(759,14647165183078376472610),(760,11806461178467179749408),(761,1884334),(762,3186983),(763,1116992773347090489),(764,9150404801458388541468),(766,37782916796570231252451357),(767,118209782210714),(768,14315123807345938333762),(769,9298276025712023183453),(770,4464580488031405129753),(772,3449143),(774,3547447),(775,123155906789409),(776,3383611),(777,3416379),(780,14020088512500852293692),(782,711649014735487006),(787,3547457),(788,14942313105852063088706),(790,1035908187906162790),(791,1089951383434608754),(792,15052993570294320398402),(793,14832844938),(794,3187027),(795,819738700904136727),(797,284753715345052483775252078606),(799,284755528881373903497283764246),(800,3514711),(802,1080944184179867760),(803,2842945),(804,3394610769566388969494),(805,409875950441480218),(806,3514715),(808,702641815480746012),(810,1013412731167056011),(812,1589839395187032124),(813,1116972981198831736),(815,80273610948714),(817,1080962878159519851),(819,963880283702419595),(820,3383667),(821,3416435),(822,287236849089221411937397956634),(825,1085494517279613073),(826,125359158403272),(827,111830250545370408986271794),(828,26296350451642499535708185),(830,125359158354120),(831,138554371571884),(832,716158662750707862),(833,37783396492986990254022712),(835,8357145076113027251948350610014240),(836,1966144),(838,3416445),(839,309504657042854804172140847118),(841,37783396492986988307562525),(843,6752224489640446550161),(845,711654512695713825),(847,1080947477815173175),(848,131951999410206),(861,9298140877039728304144),(864,684627416971264024),(881,1026919683100868776),(882,3394610770117956812829),(898,16175169641),(899,11678236702),(915,414381199336292374),(916,1589833896488009815),(917,819735405792378934),(919,837749804301860922),(921,80273610948672),(922,136354877866091),(923,12765561280206010277919),(925,123152416120863),(926,1008886590141939808),(927,3383607),(929,11806208973589243494429),(931,981863890114265121),(933,19647221536757595215470614),(935,100616052662425),(937,11543904397),(939,1621353595046060072),(940,309521584070535900715809177632),(941,12765561280206010277917),(944,1008885488482263073),(945,123155906379809),(946,116009685147786),(947,309521584070535900715808981017),(948,309514329630174497402702397472),(949,16107651130),(950,981868288160776225),(951,1544770410074472480),(952,11807001702232020680736),(953,94018647244934),(954,9297978754048064987190),(971,9150593984536695742522),(1004,126453636219014),(1005,16107405340),(1014,123155503726625),(1039,102816082608267),(1041,16912449583),(1042,16242229362),(1044,19647258425742143007178777),(1055,2629919),(1056,1445673074652561430),(1057,9187573055923462799541),(1058,11437373169657520209951),(1059,1292568831210160160),(1060,10551947470165694996502),(1061,9335151509361906786461),(1062,3449209),(1063,3088705),(1064,36574286156377732283760672),(1065,131956832206944),(1066,1026940026482163865),(1067,26599578134303431016497166),(1068,3088737),(1069,36574286124865180886564896),(1070,8486484160886587252763),(1071,2892063),(1072,3088695),(1073,13872496542762008059929),(1074,2892091),(1075,720663362091032723),(1076,1950089428668399638),(1077,71946777714159531832689697108019986472),(1078,8855419025868775497821),(1079,86441553801713007995387935),(1080,708131022280062442320593084447),(1081,1080949679992578107),(1082,188022327369750),(1083,16108011584),(1084,11812519982),(1085,10551947470165694996494),(1086,86441775180659589822799886),(1087,716156463526002742),(1088,842269349062525062),(1089,123705729663121),(1090,11437526296992653131814),(1091,86441553801710807428620317),(1092,2629947),(1093,1445688469694595114),(1094,309514328670813196232205615135),(1095,995363693812990016),(1096,1044962122311065775),(1097,68308736531263476317208622),(1098,19647258394216945615552526),(1099,123708548317337),(1100,309521584070576447957808676896),(1101,123709487833241),(1102,963850593868234838),(1103,3514721),(1104,2892097),(1105,29319845686888028321480733),(1106,309517654212968340240143351840),(1107,1080932637562347579),(1108,3383643),(1109,194069977063506),(1110,2842939),(1111,2580767),(1112,136355079651503),(1113,1134987379708313724),(1114,6862904954082770862138),(1115,1139536065151606984),(1116,29319845722916825407553568),(1117,36574286084320138514333728),(1118,596720045558748564013191528474),(1119,2629943),(1120,19647073926779507122053142),(1121,2810167),(1122,3449175),(1123,2810143),(1124,157785824878614),(1125,3383639),(1126,3088727),(1127,2547999),(1128,1117010367546572857),(1129,1040432131183337622),(1130,9150593984536427307062),(1131,2892119),(1132,284744042757759830836367278102),(1133,14020088509751536091179),(1134,1117015865104793657),(1135,1013412731167121555),(1136,11806461178465904492561),(1137,1121514516997619865),(1138,824241204979908742),(1139,36574286124867380446691360),(1140,102815008735371),(1141,50478224155869445255217178),(1142,3416411),(1143,2842967),(1144,12765664863547799822362),(1145,9335174030110903435433),(1146,11806208971389213605905),(1147,139104395829424),(1148,16107421726),(1149,127005875364010),(1150,127005875363979),(1151,123709554892945),(1152,1134992872366907451),(1153,38219077793270734001204855832526061600),(1154,8929061886975671803965),(1155,102810176348224),(1156,12482723887),(1157,1425511),(1158,1134992875118403645),(1159,8265123215508995563547),(1160,102816149790859),(1161,9334975834338937225364),(1162,1089998118114705522),(1163,15200409883151800991773),(1164,1425515),(1165,16711983288),(1166,842274297670213779),(1167,26296202859679909463449626),(1168,1966254),(1169,1425521),(1170,15975673097578183352346),(1171,15033172015),(1172,15033811040),(1173,1135030266030686301),(1174,65289927079803932852248712),(1175,37783211921949166198521888),(1176,309520072027714081350872203293),(1177,123155504037921),(1178,65587804796810836253736992),(1179,4685689757393953241241532473016346),(1180,102816149495854),(1181,2028404384168011861222355525255174),(1182,9298275992726473170974),(1183,8080390061846948790336),(1184,136346555850807),(1185,102266461053066),(1186,102266326794378),(1187,1116976274834137143),(1188,1966127),(1189,235851150450710),(1190,11806461178466844147744),(1191,11744403495),(1192,711635265403674654),(1193,1117027414004408500),(1194,19647258430258388293386262),(1195,12685009069),(1196,11745444009),(1197,11585073225236054728730),(1198,132506990731465),(1199,16913408201),(1200,10201391128),(1201,1396207697464320022),(1202,9335079445721964552407),(1203,136349642858551),(1204,91819892490375),(1205,1026944424662982860),(1206,1026944424931451080),(1207,702630265642000443),(1208,94018982895755),(1209,1026942225639637192),(1210,1080963428250878096),(1211,9150670557827942875336),(1212,123709823377565),(1213,1121521666642092236),(1214,136351858401432),(1215,34760196396652087829258272),(1216,118209715232907),(1217,309521584070549423609117614102),(1218,113643639274792352479641625),(1219,36574286156395326617550880),(1220,123705729695889),(1221,8523215504057547505798),(1222,284753715345052498618726211606),(1223,1121520016703504534),(1224,11806479192865420607517),(1225,3579064714900986396694),(1226,1026944424662892697),(1227,16174096433),(1228,13873036977466138624049),(1229,931027632500050764523907579929),(1230,1135039612819636445),(1231,29319698112917294823981078),(1232,10551803340134145040406),(1233,1558314197057232922),(1234,72846488039968136470388768),(1235,819684821210177553),(1236,87421443293329),(1237,819740897712545809),(1238,517964540790104086),(1239,16107618358),(1240,14020088509750865256508),(1241,16926990841650492131721238),(1242,3247018800379179819034),(1243,1085494518957400233),(1244,10551929453568162258958),(1245,37783211921949165929889821),(1246,12987485177736650776608),(1247,136904298954967),(1248,616566985867709920896671514656),(1249,10551929453568162258970),(1250,1589819052812550166),(1251,76473745654651475627057297),(1252,16107003968),(1253,1121523315976364201),(1254,1121530463808970968),(1255,15033311328),(1256,96723215973969593341706272),(1257,309521584070549411513952870417),(1258,1121530461929537689),(1259,1697892797673570336),(1260,12618009843415447429145),(1261,9150598488137263218840),(1263,138554640236748),(1264,157786026164250),(1265,123617277192009961460531234),(1266,563009333156601885),(1267,9187573055923462799573),(1268,87971601817739),(1269,123709554942097),(1270,123709823361169),(1271,123708816728209),(1272,524335),(1273,15101263905),(1274,72846488039968136470396960),(1275,29319808829428677921341469),(1276,981886983818403975),(1277,12617969311018800898073),(1278,1139536064882999453),(1279,10551929440373620023313),(1280,86749319432977109074837529),(1281,11806353092076122865689),(1282,111838699131638170830815282),(1283,16175169737),(1284,1855580357618237472),(1285,123705729720474),(1286,299610809352780439751368302624),(1287,14905428604010761609222),(1288,127008761258150),(1289,828762948495466634),(1290,138554640228553),(1291,75264524642109965081100456),(1292,8855446047466539458593),(1293,102816082665617),(1294,1121521666105204940),(1295,1121521666105114777),(1296,623997044361412295409798979800),(1297,11806479192865622130720),(1298,309519768837001462063827255318),(1299,11806479192865622065184),(1300,1139547610493149365),(1301,842273746773524627),(1302,1121529912375042229),(1303,1121523865061089449),(1304,123615100291544634567647238),(1305,11806479223652350337056),(1306,117269494144196338226946082),(1307,1540294300586934359),(1308,37782289463144991374442527),(1309,616566985867709920896671506464),(1310,136905372410025),(1311,8264961087019841667105),(1312,1121530462130856089),(1313,87421711761553),(1314,122407096840658888262115334),(1315,227055057428562),(1316,136904835448878),(1317,10670530583),(1318,123707608785053),(1319,16913408232),(1320,1121515068766748853),(1321,1026944424595751069),(1322,132506990256273),(1323,981870487184056384),(1324,1666430276136091730),(1325,1860049874130239575),(1326,1094493471136735379),(1327,1117015867454570701),(1328,188026622509143),(1329,10738720907),(1330,53497365842395795596451862),(1331,12987052816778589241376),(1332,11806208973589042167833),(1333,11806713413031996907552),(1334,10671570967),(1335,15436529718),(1336,127005875322926),(1337,3579082731499056414752),(1338,13651153631026661310546),(1339,29319808829438023770046493),(1340,819708462119526425),(1341,37783175050993312446734368),(1342,132502896590993),(1343,1558308699096408090),(1344,132502896615594),(1345,87421510426771),(1346,120407194804371),(1347,981904030141407378),(1348,1035927981598785670),(1349,1026944420635943057),(1350,8117409665079062012051),(1351,100617126535337),(1352,8117414157133615882380),(1353,1049465169229701254),(1354,1040428282691272873),(1355,132506990387373),(1356,127008895566028),(1357,1103514961828012178),(1358,604188189753717388217981264050),(1359,120407194779795),(1360,120410952949907),(1361,98416425255046),(1362,8486340043504388104326),(1363,102266326794395),(1364,1040432681274695830),(1365,96217066455174),(1366,91819959640199),(1367,1121528813467689177),(1368,11806208973588706598929),(1369,968361891486474387),(1370,284755528844466903999347687453),(1371,87421443252359),(1372,963870386017198219),(1373,100615985512595),(1374,1121528813870399654),(1375,125359426699424),(1376,128108541427846),(1377,126458401570950),(1378,136905372827849),(1379,12617969311018801094687),(1380,8855274911783164182555),(1381,12987070831177165439005),(1382,10603585566),(1383,1089970077414260850),(1384,87971601784967),(1385,8412526042313250930856),(1386,15637856423),(1387,810742502202261534),(1388,6899893027719043416128),(1389,102815008735379),(1390,102815008759955),(1391,6752197464743073595422),(1392,995415378779332754),(1393,139104395583661),(1394,11437499272096353927190),(1395,8264857502583775559738),(1396,123705729687702),(1397,157785757728790),(1398,136355080093864),(1399,8265123232005697019962),(1400,1026944424797208776),(1401,15906324651),(1402,1121530463137759399),(1403,4543804501660713809402361021595788),(1404,56826413423925238221193367),(1405,102816082608283),(1406,127005405601927),(1407,127558852501670),(1408,1026919682631098536),(1409,8892141388779454971934),(1410,824250551633797150),(1411,86445058993852977741291542),(1412,1121528814205984944),(1413,15436333086),(1414,9150548933144977547322),(1415,9335174027362191507637),(1416,9150404799260976144438),(1417,1117015863091470423),(1418,1117015867252736089),(1419,986380138286637190),(1420,9187564043223428407462),(1421,1008889886528970839),(1422,8929233021562488823895),(1423,15200680102428179562528),(1424,15637799081),(1425,14631379082),(1426,136905372336297),(1427,1026944424528674976),(1429,127005875372078),(1430,824246703410618515),(1431,1094475325906346131),(1432,1035947775425069190),(1433,702614872478982169),(1434,96768768565387),(1435,10551803340134145040398),(1436,824254949747777674),(1437,963857191877664907),(1438,1026919682832433320),(1439,9150666047630171045977),(1440,846818694760842776950768074774),(1441,9150675063626660118694),(1442,9298249001915302977622),(1443,1134960438653182016),(1444,8928940288138948984946),(1445,8412728729038313152669),(1446,74962256293718160435437736),(1447,8412557571359201657000),(1448,1026919682631073959),(1449,9298249016208954138736),(1450,9150566931049000927325),(1451,9150404784419448447030),(1452,9150548930945954291766),(1453,711637464695160861),(1454,11843895192582221398072),(1455,68915671629080378624761991),(1456,1035914782559707169),(1457,194069708595222),(1458,15101296673),(1459,1040432681274720431),(1460,102266326835366),(1461,1040433780786323622),(1462,127006076756143),(1463,11437499272096421175318),(1464,824246153117777944),(1465,810742502202212376),(1466,98967590600810),(1467,1121530462130839705),(1468,828762948898177171),(1469,1884207),(1470,981870484633411611),(1471,963853886832238615),(1472,9150566911255912357917),(1473,837766299459616903),(1474,711654509138894875),(1475,123708548309137),(1476,837765748092911751),(1477,1035926881885814886),(1478,11437373169657520111647),(1479,16241279023),(1480,11806208974138932191257),(1481,131956428595296),(1482,16107962464),(1483,136904298463385),(1484,136904298455193),(1485,8486213926217247629345),(1486,123708548309145),(1487,139104395591853),(1488,139104395567249),(1489,9150404794861318774800),(1490,11409891374),(1491,708167595791306957865349406752),(1492,122408351372412926619615298),(1493,828762946549137542),(1494,393702715667657787947958591520),(1495,123315045737123898500644930),(1496,6863017558368784269427),(1497,102815008792721),(1498,14362222678),(1499,7896048723000072126550),(1500,9298239962829606625341),(1501,8855419025868774957083),(1502,86742825904327641916506138),(1503,15436791894),(1504,1040433780249149575),(1505,86742825899817444212711450),(1506,1121530463808970936),(1507,1121530462734844057),(1508,1121528813870317752),(1509,8043744286519219970071),(1510,11437733493362508881970),(1511,123709554942105),(1512,11843201539279130247199),(1513,20771215915288153484462613428554760226),(1514,12765583798204147130397),(1515,720662261773983880),(1516,1558314197057232978),(1517,103371200875429273300107286),(1518,1121529912375025817),(1519,113643491624268673533354039),(1520,6973711525362110013470),(1521,64684505060910222651138134),(1522,1080962878159519856),(1523,1135026959979126877),(1524,15435563055),(1525,5829828728713110102049),(1526,1540350377290588247),(1527,1139547611097522381),(1528,684582329947250705),(1529,1080947480969617441),(1530,83569393541151),(1531,711652310518341665),(1532,9298275991627162722397),(1533,9298239962829606887517),(1534,9298122867041077305433),(1535,8486186877131357364311),(1536,8855139800492855271457),(1537,842269348727087254),(1538,708167595791243854139286085654),(1539,86446239585456102966550550),(1540,1040455770616176806),(1541,284752505349182113926925770778),(1542,8855401009271242760281),(1543,1008923974476578905),(1544,7896044216647773003834),(1545,100616052662407),(1546,80273610948655),(1547,16309428425),(1548,87421711687819),(1549,824252750724522122),(1550,12618536779965616816195),(1551,1562782060006227994),(1552,5801363422547628973613459480379424),(1553,67705712670180088998838368),(1554,1932107468168167511),(1555,8855148809893817745441),(1556,1117016417008615576),(1557,188030850195478),(1558,963853891262038105),(1559,8486484144393913065499),(1560,842273747645841542),(1561,16913318012),(1562,9298167937122211668057),(1563,15436562490),(1564,15436316700),(1565,15436824666),(1566,648576623611994127),(1567,8264843959342521901081),(1568,11584825526706189361181),(1569,11585118260681968443421),(1570,102266326564903),(1571,132503030800430),(1572,12483657899),(1573,986380138353778822),(1574,1094492919300546707),(1575,86871619936289),(1576,837753100084658209),(1577,1139534415279677597),(1579,10671570977),(1580,7748470262960195641433),(1583,56825306493165181198278796),(1585,227055325896730),(1586,194069977063450),(1589,125358755709132),(1590,9150427321111833264248),(1591,1884224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2532761,get4 s2532761 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2532761 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c00680090fb1 0x145c51e856f0013 0x103429c85930b1a 0x103428b800889bf) (w 0x22315c4df09fe 0x2626f84ff081a 0x14fc00482890be5 0x26044a240098c56)) (q (w 0xe3c0fe8b7b1492 0x165c18b84ff0b12 0x242b78591059e 0x2609f859909be) (w 0x4fe3fe85230ffd 0x137e6038b070f31 0x1e04368890f1051 0x5fc46044ff8f62))) (q (q (w 0x5fc41445898142 0x20a621e89fa8c57 0x192487c17f0775 0x195444e49dd8052) (w 0x1f5c38888df156e 0x1eb40a8819302f2 0x19563d6818b0d9a 0x1b3632a8a430ddd)) (q (w 0x1b34242c4850e21 0x48424246cd8f5a 0x195437786cd0f5a 0x66c3d6448582a2) (w 0x195624286a90fae 0x1b3644b84a10989 0x60c3778a4d0e21 0x19540a887ad031e)))) (q (q (q (w 0x12e2242c4850d52 0xd845f146558902 0x237e147853e8faf 0x164a16bc2cf05ad) (w 0x2a52191c58d0646 0x174a4fdc1eb1812 0xea454c4a3d834e 0x23fe22f88fe9493)) (q (w 0x62526c563116e 0x7d41374a998b32 0x17b610585ec9653 0x1f9427a8a99149d) (w 0x2f325f1cbb50fc2 0x13c41a18aff0532 0x21345948581176e 0x187c31187d70e7e))) (q (q (w 0x23444e983750dde 0xa3c14686a90f5a 0x167c3ea826b04e2 0x2ed43f0877d090a) (w 0x1aa63f3857d0032 0x21342c084f115fd 0x1eb446883750c46 0x121400c827104c6)) (q (w 0x6b436646ef8afa 0x15042be88b08d9b 0x1aa43778bb50fc2 0x2a643f18be3168a) (w 0x13c442846a9977e 0x1bbe29f853904e2 0x11765e2845d1791 0x642ce86a90381))))) (q (q (q (q (w 0x10bc21986308033 0x187c33d899a8383 0x1aa64b584be8c63 0x10dc25e88d70419) (w 0x1f5e15c84c48efb 0x5aa1ecc55507b1 0xb1449d47e781be 0x38c1048015046e)) (q (w 0x594072837500d2 0xf241e586008413 0xb161cf8674846f 0x21462628675898e) (w 0x1d0a468c1870f75 0x7cc2d748d782f2 0x49409486449337 0x2a6655485ae93a7))) (q (q (w 0xa8c129c81304a5 0x266c17b899b1532 0x82610483709533 0x94e54c82ed04a5) (w 0xbb42ce8b430b5d 0x2a6612981d51532 0x2a6418b831b17c9 0x210642083709533)) (q (w 0x94e54c81d904a5 0xbc254cc8fb0b5d 0x7bc2d74aff9336 0x204c13682f1169e) (w 0x94c2ce84cd0452 0x164a129c99b1532 0x2f2c389447988f2 0x1e4a4cdca37083e)))) (q (q (q (w 0x1eba54cc7a70606 0x59c4dc4b43935a 0x1e8a5a2c78d0e42 0x1ec25dac7f3022a) (w 0x33c4c04bb797ea 0x1a3446d8334979b 0x22bc62148db8c26 0x2a561468a9497c7)) (q (w 0x107c5f2c8c316dd 0x10f4603c0a717eb 0x1042ff8ac09813 0x284e18b8a13000a) (w 0x2b0411780c71805 0x310e0218a93038a 0x8c56a8c03045d 0x9ba621c0431886))) (q (q (w 0x13d45098c4315aa 0xfdc1ef4a1383b2 0xa1efc41f0842 0xe343f143f7971e) (w 0x310e28e882c971f 0x1b6c41c8a1f1791 0x205c17c83010606 0x316e0588b8e98ab)) (q (w 0x25ca62ec26f0005 0x25ce07a80f9074e 0x15e2630c12502a5 0x11e4280837f074a) (w 0x1b8a280c2a3055e 0x3bc13385798512 0xcfc13740ef8546 0x1c540bf8bb684cf)))))) (q (q (q (q (q (w 0x30c25dbcc4f0da2 0x2f6c3d64c4f8046 0x3be11680ee97b7 0xabc2cc845d0be5) (w 0xbac48d80ef0546 0x2002077c2ef189e 0x86c280445d981a 0xabc23c88fb04ca)) (q (w 0x3bc17782eb0546 0xdca132cc4f045a 0x2482151c7bb1772 0x3be2cc826501de) (w 0x99618b85691789 0xa9c2b48a9d1459 0x29c20f42af862e 0x5b2177c43705d7))) (q (q (w 0x2040e2418d831a 0x5c447d839111a6 0x15a64ab83428a03 0x2b4a213c4271585) (w 0x2f8c4d0491b951e 0x13141cf88b6945b 0x26c2547c40d098e 0x1a3419b87370a8a)) (q (w 0x4542f1861311da 0xbd22a2c48110f6 0x10d425c473781de 0x1cde39b82f09363) (w 0x220f6c1ed0636 0x5dc3534a9d943a 0x2b4e34d86eb0e1a 0xffa060c0c115bd)))) (q (q (q (w 0x1c15643ff862a 0x1a5e08e8696855b 0x2a0256fc4a712f1 0x6c44284be38456) (w 0x2676206899c989f 0x30824bbc40d12ed 0x12542484c21984e 0x6f60de82268923)) (q (w 0x17b2042c0850855 0xc1c604422789aa 0x135628a8586892b 0x266a037c37700dd) (w 0x8c2134587882e 0x1462be8050884f 0x58a042c07d0109 0x17b602c8277108e))) (q (q (w 0x1a02423c0bb02e1 0x9c415046818246 0x302621a88e69337 0x1b24a8c9510e11) (w 0x2e32036c035002e 0x9c4136425b84b6 0x31a608586f298cf 0x19de38986770e45)) (q (w 0x10dc5fe84810d9d 0x31c620b84bd0976 0x1b42628cc510f35 0x1ff20c0c181187e) (w 0xec0ae4c3f96c2 0xa09ec143027a 0x254439141439436 0x286e54c877692a3))))) (q (q (q (q (w 0x1e2c3dd83031069 0x31ce1818a229533 0x24b263ac34d0c55 0x2e4043485590aa) (w 0x1ba41ad87a8925b 0x4f40ab4c779202 0x15e61468578827b 0x1cca452c34d1149)) (q (w 0x12cc55f4c7993d2 0x4ce099893e8967 0x211e4238a850e65 0x24fe4a281f518dd) (w 0x25a455fc59f1289 0x25a409a893e92d3 0x1efc0a084be927f 0x236c3dd85550922))) (q (q (w 0xba43038c6f0a3a 0x1ef43e0829d06a6 0x68c375859b0b2e 0x5c404e816d0f6a) (w 0x1e4c3bc81330f72 0xba44a5860a8283 0x2742cd87bd053a 0x5043d8843702e2)) (q (w 0x2afc0f0859f0f26 0x2a8436487790f5a 0x4cc39988471576 0x1082099c3ad127e) (w 0x1b320a0c2e91186 0x3a40b64353881a 0x78c62e484782e2 0x10240fc41e383c2)))) (q (q (q (w 0x1ec40c786ac83f3 0x10aa112c2250de6 0x31dc3c946ad88aa 0x252e1458184927f) (w 0x6f24b4c28d1649 0xcdc19a80390466 0x1afc1888722837b 0x22e1cb808a8467)) (q (w 0xc1405980ab1275 0xa1c1458ad68157 0x9b40f58b0a872f 0x27bc1d7493b872e) (w 0x2edc00581750b3e 0x2c2c57e89110c3a 0xd0c16581529543 0x2afe094822d008a))) (q (q (w 0x2a8463dc28f11f1 0x24ee0ea893a9543 0x2a8438c8c4f0c1d 0x12c0468c6098fb) (w 0x2f841cb8ad703d2 0x146c29f86a08097 0x7a60ec871d151a 0x2afc0f489dd0c39)) (q (w 0x5cc550804b18f6 0x166449d8c7d17c2 0x7a64f78b268097 0x11c21cbc8e30365) (w 0x12fc529847b170a 0x2abc578461d8e32 0x187630e870a8d43 0x238e29c85b31339))))))) (q (q (q (q (q (q (w 0xac4626858b0aa1 0xe34267807514ba 0x1d652e82b107d6 0x1c3437081751321) (w 0x7e45178ad68b17 0x23e413284f5049a 0x7e4510493b8e32 0x24ec47c8a2189ea)) (q (w 0x11b249dc719116e 0x29763898a2f87ae 0x22a452e838d0e21 0xd6c39186190d16) (w 0x150438f47118e1a 0xdbc27882710a62 0x1c4437045318b02 0xa9c58147118e4a))) (q (q (w 0x246452ec4b116ce 0x1c8438e88f905f2 0x22dc250893b0e22 0x2a8623d871912da) (w 0x9b452e83151605 0x23e458285250006 0x24ec38887210e3a 0x1c644b688b70942)) (q (w 0x1b943854a5d88f6 0x1a342d685090b3a 0x2a8452e858b0c42 0x24ec38887210e3a) (w 0x1c4c23d870d06b6 0x1b8445b872512da 0x18722c5c7190942 0x26442ce861f1152)))) (q (q (q (w 0xef41c2840913e6 0x1b84389807112a2 0x23e445b87250942 0x1c3438c896d0b16) (w 0x1876456895a80e3 0x1c32349c29d0d25 0x1a54313893d0a62 0x1c8430c8691109a)) (q (w 0x1c4510872308f6 0x1c6445b872511f2 0x1c461eb850e8a63 0x28844a88b5b0a61) (w 0x1c942c5807111f2 0x1c6425086e1116e 0xc745e340719616 0x22dc2d98a068a63))) (q (q (w 0x1ed22c5c5af081a 0x1c6638c86f502f2 0x1ee43c4894d105d 0x24ee18186ee915b) (w 0x3f607e82d101ed 0x1ba252ec17906e9 0x22da550c109170a 0x2a843cc4abf8f6a)) (q (w 0x231c4144aa196fa 0x176e2ed81609053 0x18c2463c4611791 0x60c3514ad7887a) (w 0x60c3554af18ef2 0x218c36746ab8f5e 0x1f563ea87af0fee 0x218e38f81790df5))))) (q (q (q (q (w 0x2c0e391843d0d7d 0xf5c10688ef0eb5 0x1ae452688048eb7 0x62c0c781930dba) (w 0x66c35c481b9036 0x150c1c048ef900a 0x2c161148a808703 0x1b220a5c14b0709)) (q (w 0x1af635e86d10326 0x1c52593c18b0de5 0x2a225adc781123e 0x25e25bec26f004a) (w 0x1040b849798942 0x2b4405a8772970b 0x1dce4d4816d14fa 0x1e4c0b9817b02d9))) (q (q (w 0x2f1e47f896c82f7 0x2f860b5811d0e65 0x1eec35a81830e3d 0x2bc65788708989b) (w 0x1ed435386cd17e1 0x1a6435786cc8f6b 0x1abe3da817f0306 0x11ca3dac0bb02d1)) (q (w 0xc541204bf1822a 0x1ccc1c88c6e98c3 0x1b5c29186d498f7 0x31fe21a841898fb) (w 0xd4e37b83530da9 0x1c7a355c6ab0e25 0x17ca02cc6b500b2 0x99c17b4c818722)))) (q (q (q (w 0x99e64081f10046 0xbd417b821d169d 0x1674266421d89b6 0x7c4133894485eb) (w 0xe445bd41f1800a 0x288c41f884885ef 0x8e600282389907 0x1fba0f8c1f11901)) (q (w 0x142ec44a5894a 0x183c6278ad28bb3 0x214238cc71902ea 0x320630786f502e6) (w 0x7f24bac1d512e9 0x84e00e821300a2 0x18341ba825b1371 0x1a1a12dc6270bd2))) (q (q (w 0x1a1e32188cb0c4e 0x14d61b785350b51 0x194606280cb0ca1 0x126a642c17302dd) (w 0x5a224dc52d0a66 0x22845114169823e 0x1acc14287b88a5b 0x2d4426c8abc9143)) (q (w 0x321e22684c689b3 0x1be2644c1a102d1 0x2ffc3fe4c8b97aa 0x2ce411688fa97ff) (w 0x323e21b8a72991b 0x20ba648c1a71619 0x147441a4c938a3a 0xdcc45f82e8992b)))))) (q (q (q (q (q (w 0x5c40f08173013a 0x209a45fc26f02da 0x22fc291878f11f6 0x9ac3918271105e) (w 0x404111821f0f7e 0x88e3d383310666 0x5940b080570729 0x7a60d781e88663)) (q (w 0x18ba199c4a70989 0x10d45654827825a 0x2b2e1c8862e917f 0x225e44b896d0989) (w 0x131a02fc05f01c9 0x2d2404f47d78fae 0x27e0cf8ad113d2 0x325e3fa8b630ca9))) (q (q (w 0x325c64cc5991075 0x2c7404e81670b3e 0x12d40668c978fc6 0x31c64b4c9b9692) (w 0x326c31784b51692 0x325e5e488389693 0x1ef417c830301d2 0x1e345e682e71572)) (q (w 0x197464688330c1a 0x1fd432a88250a3a 0x16642cf882d1076 0xfdc04e881f03c2) (w 0x10d40738c969937 0x20cc5e687e31572 0x10b4412851d191a 0x5b464d83f7105a)))) (q (q (q (w 0x2d260b38b490262 0xfdc41288fb1315 0x8b400580051317 0x1ef2002cb4907ee) (w 0x9a432e4b4986e6 0x1f8c3c689b10606 0x36436d80b9016e 0x1ef424089c11072)) (q (w 0x167c1a2883b0fea 0x2a8c03d83430b32 0x147459488330c5e 0x20b404e83f7104a) (w 0x7ac146826c81b3 0x10d45b189b084d3 0x2af413185409383 0x1f8c4e0883909ea))) (q (q (w 0x167c3fa838d0902 0x147441985991076 0x20b4266809d104a 0x141fb816701b2) (w 0x36628e8832800b 0xfdc116800b1315 0x69c55c4b638262 0x262c47d816d071a)) (q (w 0x2c0028803104a 0x262e5b183f7045a 0x11a25b1c4eb149d 0x13d426284bf01d2) (w 0xebc5278383077a 0x14741c68833142a 0x20b40028803104a 0x162cf85991316))))) (q (q (q (q (w 0x1f3c0b2806d02c1 0x16011800480db 0x20ca4c5c30705cd 0x20b4567851d04d2) (w 0x2b3a646c3f70452 0x147441982690512 0x2d2264bc3f7105a 0x2d8c4124b4984e2)) (q (w 0x150427a88b09937 0x327e64d8832993b 0x327c650cb6904dd 0x23b42384c9f87ee) (w 0x327e6218c9e9947 0xb6a175c43d05d5 0x205c4284ca5863e 0x329e1968c9e90a3))) (q (q (w 0x1e3418183a31071 0x168c6534ca98962 0x316e62d8160994f 0x2092621cc431065) (w 0x1ef41fb83711952 0xce4308861f1692 0xfdc64e88249953 0x32ae05387e2993b)) (q (w 0x2d9c41c893b0f19 0x154c169856f059a 0xb361fb85b9104a 0xb344fe895d1049) (w 0xa2456787bd102e 0x1b6a166c3f7051a 0x2b7c04f880305de 0x17844658c5b0e42)))) (q (q (q (w 0x1f8c62a83750c3e 0x2094448838d0f1a 0xb3429b8515099a 0x327413887bd120a) (w 0xcb41fb8ca9068a 0x16e2166cca71076 0xb346214acf93fa 0xbce18e82f295bf)) (q (w 0x15ca036c06d05c9 0x323441243198632 0x1e3418c8aa88ae7 0x27405180b10db6) (w 0xc7c5e4431987ee 0x10b458e84351072 0xb1c4694b1d896a 0xe4c0218b229887))) (q (q (w 0x31561cc82269647 0x9b2515c1f31455 0x165c3fa4c8d95aa 0x1f8c58e89f71936) (w 0x20cc137838d0f7a 0x20b4412851d192e 0x230264dc27107ee 0x1e341c687bd1956)) (q (w 0x209413788fb03c2 0x3276138816707ee 0x191e51386471345 0x27c64ecc9d0db5) (w 0x2b7c10f8c9b0dfa 0x4b45654adf82ce 0x14474882502e2 0x27c5b68ab89597)))))))) (q (q (q (q (q (q (q (w 0x5c45e6810b0dfa 0x2b2c3d28adf0202 0x1fd204fc82507ee 0x2094317809f122a) (w 0x2b7c08081710046 0x327204fcacb0f4a 0x27c00580b51286 0x1e9456f810102e2)) (q (w 0x209c0b8409f9596 0x24566468540904f 0x14740f989439066 0xfdc136882d104a) (w 0xe2424c409f813e 0x234121824502b6 0x1fd4021862f045e 0xb3408381150dfa))) (q (q (w 0x59c40b80050f4a 0x209457e809f0e42 0x20b428e883307ee 0x13dc29e4acb843e) (w 0x4540ad87f50932 0xb341218247048a 0x59c40b87a5045e 0x2c44e04245843e)) (q (w 0xe3441c84810fc6 0x20ec1d1878d0fea 0xaa42cc88d30b3e 0x59c04682450ae6) (w 0x1474419809f0e42 0x2bf43178acb105a 0x22fa122c3f7104a 0x1f8c0588b1d138a)))) (q (q (q (w 0x1e341e88839071a 0x234c043883b0746 0x15cc154808f0b32 0x20cc04f872102ce) (w 0x18bc565882d0a3a 0x1bf41fb882515fa 0x41c16644f7848a 0x91437e84f70f4a)) (q (w 0x20cc04f872102ce 0x10c10f882d0a3a 0xbbc12d8642848b 0x7cc3de823d0f1a) (w 0x1c840b383f704da 0x20cc1d186db013e 0x2e3c412882d0a3a 0xfda122c825048a))) (q (q (w 0x916122825b84d6 0x1fd441d8b1d0ca9 0x1e9409b85990ae6 0x1f8c12d821f059a) (w 0x316c2f08653071a 0x1ec04088d30f1a 0xfdc59a8afd0c5e 0x2094122810102ce)) (q (w 0x1474419809f0e42 0x15c5224245905a 0x23d43f181cb168a 0xbe4554878d071a) (w 0xd6431385e906ea 0x1d3432a88b90cba 0x1c840b388150f9e 0x325c15d8271013e))))) (q (q (q (q (w 0xa3c35b87bd104a 0xfdc416851d1066 0x2e3a12dc481048a 0x9144128c97163a) (w 0xb36416851d1066 0x16643fa825b1075 0xc6446481610b3e 0x14166838d0fc6)) (q (w 0x76404f872102ce 0x96e1228825192e 0x227c24582370979 0x289c1a686251172) (w 0x8dc2cb883a846f 0x232442483310fea 0x59c40a87cf0e9a 0xa3c35b87bd04e2))) (q (q (w 0x2c7412d87a507ee 0xc64416851d1066 0x1c841228c9703b2 0x20945c78825013e) (w 0x9161df853e813f 0x289c12dcc630c3d 0xfdc28e8942859b 0x1b3437e448b905a)) (q (w 0x59c40b85e11342 0x122a27bc09f1006 0x209a245c3f70962 0x200a002c00511d2) (w 0x1e322b9c09f10a2 0x2740538b850a02 0x12fc465842d083e 0x327c55888b70c3e)))) (q (q (q (w 0xe441c480050f4a 0x9c45c783f7102e 0x68c37e87bd0916 0x69c36d81a90d6e) (w 0x1604f88030ae6 0x1bf43de835b1931 0xf7e31c83de8a03 0x5844438103020a)) (q (w 0x187c02b85e11196 0x1bf42808373112a 0x9c40b387cf0e9a 0x325c0ec83190f7a) (w 0x1adc0028721171e 0x20b428e8833051e 0x1b2081c48b07ee 0xdd430f85e10e7e))) (q (q (w 0x6b436d85890602 0x200c0b3832d0206 0xaec3de8271013e 0x122c64b81d90632) (w 0x1b60028721171e 0x40e2c481e11941 0x6b430f89051691 0x1e9408186db09ee)) (q (w 0x27c401816700da 0xc643de827107ee 0x2e3c2458c9703b2 0x1b6a002c0050e42) (w 0x2de41ff82f90b6e 0x14dc41c86670c5e 0x22441c88b191422 0x20cc002878d03e6)))))) (q (q (q (q (q (w 0xfdc0b3851d192e 0x20b42668b8f082e 0x276a002c7bd0916 0x27c40180d9157a) (w 0x144168b8f082e 0xfdc26681f31422 0xffc333862e80db 0x28441c8806d192e)) (q (w 0x2e3c20b83f703e6 0x20e2036c48b099a 0x2854510851b134a 0x131c54784c5085a) (w 0x147464b883303b2 0x27c4018167102e 0x143de848b105a 0x16412806d0f1a))) (q (q (w 0xdf4036c51512ed 0x36634187ae813f 0xb742be851d1125 0x40e26687b909c2) (w 0xcfc3ae81f316d1 0x10f406c87c0820b 0x1efc36485990b3e 0x34418b83150f5a)) (q (w 0x36617c822d15b2 0x8bc0e780b712f9 0x8c27380d90086 0x133408288d316ce) (w 0x40c3ae81f3000a 0x15e206cc75d11f6 0x40e5b384b1054e 0x2512082c8fd0eb9)))) (q (q (q (w 0x1d740f981050b3a 0x42c45e410581b2 0x59e1a6848913ca 0x83a153c62713a1) (w 0xe3463e420f899e 0xc5628e86d68577 0x1b5a18cc4a70985 0xffe36183f78a4a)) (q (w 0x1ec0908b890d81 0xffc4f4816d02de 0x5cc3688bf70d7a 0x122e2ca800487ff) (w 0x1b22261c59b0009 0x29c3c544e787fe 0x10f43fb44f78db2 0x107c21083d70d9e))) (q (q (w 0x131c4b284c4887b 0x146e2ce80048a03 0x16e22b9c0a10575 0x5022cac4a30a2a) (w 0x15cc5bf414187ae 0x113410680188ae7 0x293c64a459b885a 0x9bc39a81f315aa)) (q (w 0x2a322cec599105e 0xd7c0488153078a 0x13621e2c1d9024a 0x18da2dbc24d1086) (w 0x2dd21ffc0a707fe 0x60c3db462f8cc6 0x5fc34c46398d62 0x60c35f46638d3a))))) (q (q (q (q (w 0x115a331c663032a 0xd3419b469987ae 0xbec0de46b7822a 0x120dec207053a) (w 0x150c2ba45518aa2 0x15de2a185768aeb 0x12266c5430999 0x150c1f9454f8a9e)) (q (w 0xf9e1f3800487e7 0xfc21f6c54307d9 0x150c1fa43f18a86 0xfae1f5800487eb) (w 0xaca2d0c5430b41 0x159c00242b38a86 0xac615880048acf 0x1235ec54312a5))) (q (q (w 0x150c0fb46c393ce 0x1b6e60b800483ef 0x2d4a23ac54308e9 0x159400246fd8a86) (w 0x156e2a1855a8acb 0x110204cc5430131 0xadc00244418a86 0x119e2338004856f)) (q (w 0x12390c5431535 0x150c23c426584ca 0xabe157800488f3 0x1203ac0750009) (w 0x150c06c4735965e 0x40e081800481b3 0x12107c20f0009 0x2f7400245438b6e)))) (q (q (q (w 0x16de5d186a6800b 0x1e8a3a6cbc70ac5 0x6640cb475d90e6 0x3340128c02832f) (w 0x1e365c08804819b 0x4c4066812d1555 0x1eb60668aaa8f4b 0x1e943d680c702e1)) (q (w 0x3341c68a88818f 0x31c11687a50bfe 0x3362448470818f 0xa1c00647a58216) (w 0x2f0439942878516 0x1eb608f81708517 0x12e413889250cb9 0x1cfc5b747bd9172))) (q (q (w 0x1fda3f1c61f0f9f 0x56a3fac7e9086a 0x14dc27748038122 0x133c157481584da) (w 0xefc33f42af84ca 0x1ac25d4247848e 0x1efc37f848314ee 0x1e9c40c8751100a)) (q (w 0x10d439489b0877f 0x1664579467f8906 0x165c0df4247848e 0x205e176826c8e53) (w 0x1f9a412c4e31845 0x1f9e60c8ab710fe 0x209e1dd83d71051 0x1de2414c4a314bd))))))) (q (q (q (q (q (q (w 0x2934351482d8316 0x20e60d3823c9067 0x16e2091c1231415 0x104c2bb423f847e) (w 0x20b641686e69077 0x64c0c788330f01 0x1de2419c7790f0a 0x1f9c3c28a4d147e)) (q (w 0x20cc37347e782e6 0x20b436247e78fce 0xaac2b5482d8fce 0x1b143bc81990f02) (w 0x1de22b5c82d0fce 0x15ac57847e782fe 0x1e041558c52905b 0x1a8c41687790336))) (q (q (w 0x15ac35189ab0ad6 0x1b143a684b28ad7 0x1a8c0b9856b0316 0x1de40c98781031e) (w 0x1caa259c7850dce 0x3dc046814d0f6a 0x114155817310fe 0x2a2c51f40f78966)) (q (w 0x12cc3c2877901ee 0x3dc0b9806081ef 0x1e1454584b281ef 0x28fc06f816c829b) (w 0xa425981730ef2 0x1e02014c14d01ee 0x5cc3bc819b098a 0x128207bc0290d46)))) (q (q (q (w 0x2bc40cd8781173a 0x1a8c25987850ef2 0x12014c0f70052 0x269c351400588c2) (w 0xa43f386c481ef 0x1c244f580f6829b 0xaac01486c5029a 0x3dc53c878081ef)) (q (w 0x294a014c0290d8a 0x29bc15587850712 0x536148853c81ef 0x3fc00d8a550059) (w 0xb740ec832501f2 0x8343ea401b83a6 0x182c39f86410cf6 0x314458a83ff16de))) (q (q (w 0xb7400c81730036 0x3fe28b8a0681f3 0x131c2cb851701f2 0x53c0b640f982e6) (w 0x92411281850b72 0xdfc2bb853f0522 0x53e0b9851703b2 0x9264258a550449)) (q (w 0xc9628b81d90aee 0xffe3df881b0dfd 0x104c259ca970b71 0x3e40a783250822) (w 0x3e60b984c70a2e 0x5cc26385170491 0x3e607f80f90aa6 0xd9c1d288e30b71))))) (q (q (q (q (w 0x76435e85171096 0xe141d288e281ff 0x53e0ed84091052 0x12ca124cba10449) (w 0x76407c86bd029e 0x1efa07cc5990a2e 0x3e4245414f91de 0x5cc0ed850081f3)) (q (w 0x281c4fe40f981f2 0x16e441d815c864b 0xa441258225064a 0x122c0b981db03b2) (w 0x3e40aecb9f0a2e 0x14040ae40f987f2 0xffa0aec17303b6 0x1d6a192c17302d2))) (q (q (w 0x5ec0ce848b14ae 0x57c06e805b1912 0x17ac0b487af044a 0x1eac39885ef0156) (w 0xc1417e84350f66 0x73c01883250606 0x57400c89670462 0x5cc07c88dd0b2e)) (q (w 0x25cc0ab403185ba 0x894046811d1226 0x259c17c81db1742 0x122a055c17301f2) (w 0x145c2dc85530cda 0x5a41c589fc82d3 0x72c30d811706ba 0x1eac3988a1b0bde)))) (q (q (q (w 0x166418282fd0f66 0x53c3a381910336 0x76c2d185b7044a 0x165c0ae80190462) (w 0x3e416e801311ba 0x259c0558031156e 0x25c412a401381f2 0xc628b8291008e)) (q (w 0x5644fe895d17d1 0x8940cd811f0092 0x2f8c00180310b6e 0x4c05d80b5039e) (w 0x23744b3851703b6 0x4e16e817301f2 0x4c28b8a550309 0x5cc0ed89670ba6))) (q (q (w 0x1e6a009c3f901f2 0xc63c986e90326 0x532013c173004d 0x11e28b89c709fa) (w 0x56408f8ad1039d 0x13c0a540499522 0x16e42b680490496 0x6140b9851703b6)) (q (w 0x287c004404f808e 0x139c027c04f0956 0x9241fc81db0332 0x2b144fe40ab8026) (w 0x145c12481db01f3 0x92c58441178026 0x139c08b8c6f0092 0x61428b80ab032e)))))) (q (q (q (q (q (w 0x4c1fc8249008e 0x13c049404982e6 0x92402380490f62 0x9c00983f903b6) (w 0x8fa009c1db0026 0xa2450b40278a2e 0x22023c1d31612 0x76c07c8367004e)) (q (w 0x12607f80278a2e 0x145c50381db13f9 0x1e4c50d86ee809f 0x10d4382857e8157) (w 0x6a07cc6690cf6 0x12fc38a86d1033e 0x19c42f4886f01f2 0xb7438880ab0a96))) (q (q (w 0x281c02485990026 0x7642bb84130aa6 0xd9c02785b9004e 0x24ec3d7401b8a2e) (w 0x154c2cb80130036 0x145c1b3804f0b72 0x1261c680188037 0x14ea00dc2dd0036)) (q (w 0x13e48c82891162 0x9c28b801b105e 0x6c57185f28037 0x9e14480028037) (w 0x1c2a00dc01b0915 0xca055cb8d05c6 0x1e8408587430696 0x3e63f886f90f72)))) (q (q (q (w 0x2462027c517009d 0x8ac13540ff8512 0x13c4a080f8822f 0x166400d80130b2e) (w 0x90c26a404f8916 0xa241358a1f0572 0x1b5c5bd80030012 0x76c3dc80f90602)) (q (w 0x166400d80130b2e 0x122c266804f008e 0x2e7a009c2dd0a2e 0x1fa2009c01301fe) (w 0x42c3fb401b98d2 0xc0c4eb8580808f 0x11e02386fe809f 0xcdc30b864d08e1))) (q (q (w 0x3e614e810b0696 0x1bdc0c689e90c59 0x2a3c3fe819316c2 0x1b5207fc7b702e6) (w 0x1ff45b0819915a2 0x3fe0b980ff151e 0x23dc40585970af5 0x2a94536414b8012)) (q (w 0x28400c871b071e 0x122a0a6c2dd014e 0x208448c814d16de 0xd14252414d8f3e) (w 0x16e438d81598b2e 0x28a418b85371426 0x16643cf814d0f0e 0x1cfc44f84b908f6))))) (q (q (q (q (w 0x10b41ba861f0c4a 0x15bc13880ff0012 0x52c144828d1716 0x53641089190f6e) (w 0x1ff20acc1590b71 0x11ec2c589fd1206 0x166438d879f02b2 0x28a429b84fd1426)) (q (w 0x202c17c83010f0e 0x9c407f8009085a 0xa241468b8b0ade 0x24642d787b70296) (w 0x30bc53f41599042 0x1f74245879f06ca 0x11342cc85950fde 0x1ff4454897b155e))) (q (q (w 0x5641ba814d0c3e 0x9c407f80091016 0xa241468b8b0ade 0x24642d787b70296) (w 0xd9456740ff9042 0x1e7c3f789f70dee 0x16643fe85150752 0x1b542308463143e)) (q (w 0xa245c5856f01fe 0x10b40a58271051a 0x16bc40580090f6e 0x2d0207fc8211232) (w 0x290a0a5cbdb0332 0x16320a6c46f0202 0x1fec1c283a10b62 0x139c2168437162a)))) (q (q (q (w 0x129c25484ab090a 0xf5c0a6809282b3 0x23b45db87e90f62 0xf5c0a640938c7a) (w 0x23b404981970eda 0x139c0ac814b0c7a 0x2edc23d849d090a 0x2740b74093894e)) (q (w 0x129c5db81730126 0x306427187328127 0x139c3d881971566 0x24c2538173176e) (w 0x6643fd8c6a8297 0x12ac04984e70296 0x2c9a049c4a70952 0x2ccc3d8414b8332))) (q (q (w 0x1a9a0a5c4e70296 0x1b2455f8189170e 0x24c0a581750dd6 0x1b4c0c586f4829b) (w 0x18401d816c82b3 0x27ac1d3817300a6 0x22dc26e814b02ea 0x52c251814d02b2)) (q (w 0x2c8459e403b8126 0x24e20083ec80a7 0x143a0a6c2c90565 0x100c1f641598aaa) (w 0x1e8c53b86fa82bb 0x1d7430e8bd482d3 0x5ee3d186fb0f16 0x13620c8c3a308c9))))))))) (q (q (q (q (q (q (q (q (w 0xa245e489cd05a6 0x23cc191419d851a 0x76e30188048397 0x190a115c39118d9) (w 0x22042108add054e 0x2743fb839107ae 0x562115c22b02e2 0x1ebc36487c107ae)) (q (w 0x10f432186270be2 0x303c28e845c8463 0xdcc30f88cb083e 0x243428e8bb8847f) (w 0x24ac5a1423f847e 0x6a4521823f0266 0x6a60b98271052e 0x13d43df859f0455))) (q (q (w 0x5c40b9809d0352 0x86c0968add031a 0x9b42778aab04e2 0x13341c8881f04de) (w 0x19042cf843c8353 0x27411e82e70c16 0x31b4440817115ba 0xb9a10dc78f0b3a)) (q (w 0x107c321860d0d3e 0xe8c191842d0556 0x8ae0f581e104c6 0xd0c16b81d716a1) (w 0x8ac1d1868883af 0x27455181d704c6 0x2c0968add02e2 0x75e27581eb0722)))) (q (q (q (w 0x5b442380e70b25 0x2aac47481311572 0xe44275821b03ae 0x1ffa0d4c1a903c2) (w 0x75e28e88310936 0x207c60d8a2b1101 0x86e0f9826711f6 0xebc16d83830ae9)) (q (w 0x136c029859f067a 0x26ba029c4cd09de 0x10f4321860d05ce 0x167c12388b10a76) (w 0xc9c02981e104c6 0x2742be8add047a 0x1cc00580071546 0x1a0a029c12d02e2))) (q (q (w 0x8c43bf879116b2 0x14c1a1859f068a 0x8f40b9809d1546 0x4b456e818d02e2) (w 0x6a42be80070016 0x277a029c21b0032 0x69414b83ab09d6 0x4c44ac8ab902da)) (q (w 0x220440f891111d2 0x86c02983911556 0x1ce00180538b32 0x6a663b896f0f81) (w 0x204a10dc48911e1 0x8ae407840d0a3a 0x142118c42d0afd 0x10d4297423f8472))))) (q (q (q (q (w 0x8ac52642438606 0x9565f5873c8493 0x99e28d859f07e9 0x1074144c8cd0b09) (w 0x1fc1c880d2851b 0x23f438342919616 0x10a414880c11616 0x212408a89e08183)) (q (w 0x3ce079813e8523 0x1fc2153c2390be5 0x2f0c37c42b99232 0xb2648c87b90f42) (w 0xb4e00189191879 0x552192c4411699 0x146c26f41558356 0xc9e0b0810102aa))) (q (q (w 0x13021aec51b02a1 0x246439d41b18362 0x1c640aa803f11f6 0x108432185e9064e) (w 0x2a1c1e8835d0362 0xe4c1fa840715c2 0x4120aac3ef06fe 0x2a1c25f41b193e2)) (q (w 0x199c491432795c2 0x2cfc02c885686bb 0xf44333835d0006 0x1660a8818506fe) (w 0x5440018aeb1809 0xf84630810286bb 0xd7447d81f304da 0x8ac0c283d100b2)))) (q (q (q (w 0x554193851b1482 0xfd41bf84050726 0x2741d68a8707de 0x1fc01180d30182) (w 0x232426f40598852 0x12fc09e84930e32 0x29045d5836b01ce 0x101c202851b0916)) (q (w 0x2a1c57083ef07ea 0x73406980c1013a 0x7440e78429113a 0x30603f802300b2) (w 0x23ec09ec9190cbd 0x1cf40e2865b00a2 0x55418e8baa82ab 0x12fc07484c482ab))) (q (q (w 0x1f64115838912da 0x34c02c80c102aa 0x16603f84290046 0x24fa060cc351079) (w 0x8c06d40d38352 0x29ca02cc05900fe 0xc0451240db886a 0x166214805882ab)) (q (w 0x19140d4c51d0cbd 0x13144b68a86864f 0x35c0d38b9d098e 0x10a4011822b00fe) (w 0xfc4261435d80b2 0x12fc2018ae106cb 0x1641ae80cf00fe 0x2a1c200836486cf)))))) (q (q (q (q (q (w 0xd74067807f06ce 0x99c0a8435d80b2 0xd9e02c80cf00fe 0x199a1b2c36507dd) (w 0x2aac1b2c36506fe 0x16406780cb00fe 0xbe4178436b9242 0x1940d0865085e3)) (q (w 0x38c1388011028e 0x12e41ba8a030652 0x232c31385d70ca6 0x27400f841b0c86) (w 0xc0e680bd07a2 0x6641b384371556 0x2dc463d8aa305e2 0x1fc02c80cb0eca))) (q (q (w 0x304425b8a3a803f 0x31c45fe849f162a 0xfbc245837f0836 0x232c44f83ad07ea) (w 0x99c1e8861f0c4a 0x101c57b40e38336 0xfbc570816d007a 0xdcc1a283ad0082)) (q (w 0x16c0cd827701c6 0x24ac52186ba81c7 0x106c46586530972 0x5cc24f89cd1626) (w 0x5b4245837f080a 0x10421283f507de 0x1fc1e8809d075a 0xd9c06780bd06ba)))) (q (q (q (w 0x51e02c801f06d6 0x27407183650005 0xdac1b380bd06ba 0x1fc02c80cf003e) (w 0x2d1c64740e3828e 0xeb41fa87af0916 0x38c49986c907a2 0x1fc00f814700b6)) (q (w 0x16406780bd06ba 0x199c494401f86ce 0x33c1d683ef06fe 0x32c03f801f0e7a) (w 0x35a00fc35d00b2 0x7c03f84170046 0x16c214801880b7 0x78462e405b803e))) (q (q (w 0x33e1c685ae817b 0x38e1c183a907dd 0xebc0218a890be5 0x1c9c4ef81be828f) (w 0xf44245892b15aa 0x7361d7804304de 0x1be4417848301b5 0x24a448c86c30fe2)) (q (w 0x67c0a381cd1242 0xd741e8809d02da 0x109400f80190176 0xebc02083ef07ea) (w 0x16402d80bf01c6 0x2aac09e401f80fe 0x2ec00f83ad01b7 0x7e02c807f00b6))))) (q (q (q (q (w 0x36a02dc19f13d1 0x164531802300fe 0x154200fc01f02e6 0x15540604059899e) (w 0xe1203fc5810b0a 0x8ac2e940db8456 0x4f611588b681c7 0x25ea0a3c22b12d5)) (q (w 0x8ac4ca41cd8456 0x3e115800e84cf 0x2872006c22b0019 0x8ac24c42778456) (w 0xd761158a1e85e3 0x27f21b2c22b14a5 0x8ac37143678456 0xdfe115867c86d7))) (q (q (w 0x2d7a1c2c22b169d 0x8ac1e3438b8456 0xe9611583cc8743 0x2c021d3c22b1515) (w 0x8ac24843c78456 0xd8e1158362879b 0x2d2a1e8c22b12d9 0x8ac25043ef8456)) (q (w 0xc86115832087e3 0x1b321fcc22b1679 0x8ac16243ff8456 0x10061158c4e858b) (w 0x902202c22b1479 0x8ac48d42418456 0x10261158b50880f 0x1a82206c22b1539)))) (q (q (q (w 0x8ac0fc44118456 0x104e115857883f3 0x7a220dc22b1491 0x8ac33a41e98456) (w 0x10a611584d8884b 0x225a231c22b12f1 0x8ac08144658456 0x11be11585428207)) (q (w 0xa1a1e7c22b079d 0x8ac35442878456 0x1246115885488e3 0x54a0cec22b0339) (w 0x29c4c5422b812a 0x5e4058874a8927 0x19ec29a85808933 0x12e025869a893b))) (q (q (w 0x76418b838b0e6d 0xddc1bc8a748717 0x16945c886ca8943 0x1bb43e3854707fe) (w 0x122424086270cd6 0x21d439386430c7a 0x128e1bb83790162 0x128c3878b0500e5)) (q (w 0x95c28d87ab082e 0x167c3e285990fa6 0x12961c687c28947 0x1bb2251c9190946) (w 0x4040cf895b0696 0x1c3c365817102de 0x21d404e80b1014e 0x19c433785cf0c82))))))) (q (q (q (q (q (q (w 0xddc1bc829d0a9a 0x10b423787d08953 0x1f1c3e28a77086a 0x7d40f58b170dda) (w 0x2a9c0b9819f034e 0x29c0b8816f0d96 0x1e542548377013a 0x11be25189190f56)) (q (w 0x11cc0fa8b170f89 0x12ae1bb8101154e 0x67c18187430dd9 0x211c0738bc90fa2) (w 0x5cc0b887950f56 0xc044b140e782da 0x39c55c86cb128a 0x183447684ab02e2))) (q (q (w 0x21d4321863d0c4e 0x24643d582dd08de 0x2112073c4170946 0xc045c8890f065e) (w 0x270c197837088df 0x1bb41ff87c7030e 0x11bc3658499108a 0x29ac0c8432f8f56)) (q (w 0x102c50a87d3030e 0x2f145e485650f8e 0xc0c3e884f5118e 0x11bc365832f05f2) (w 0x190c31385e90c1a 0x39c38780b110ea 0x1e543d584170952 0x55a073c4a50946)))) (q (q (q (w 0x2fc20c8c2f1024e 0x10b460e42f186ee 0x39e07387ca865f 0x1f2a205c37717b1) (w 0xdd43d544178a46 0x1614278854104e2 0x190c46586270cf6 0x11be1bb84350832)) (q (w 0xbac251c8cb15ad 0x12a620b87c8894b 0xddc63f40e781ce 0x1f34290875e8957) (w 0x1f3428e87ca8967 0x42c50586ec89ab 0xbc4239870f0202 0x39c26a44d986ee))) (q (q (w 0x136e48c87ca81cf 0x12fa26fc51d0f99 0x118c38744e3879e 0x1e9417887c70dda) (w 0xdbc30f88a90816 0x40c13682f904e2 0x1e541a684db03e6 0x1dec3d5851b142a)) (q (w 0x130c3e287d301ce 0x1162081c4a90916 0x40c26a42f1937a 0x23ec0218b388207) (w 0x39c3bd84db11a6 0x12ca1b7c4170f92 0x1b2c18e8aa91792 0x27421684370fa2))))) (q (q (q (q (w 0x1f0c61584190956 0x102e073877b06ee 0x19bc32084a9071a 0xde41b782990a9a) (w 0xdbe3e3810306ee 0x136a20bc34b1881 0x29645b3441984ae 0x11bc31e82f90cd6)) (q (w 0xe343e887c30816 0x224428e87cd09ea 0x40c1bb8379099a 0x1eac1b7870f030e) (w 0x12a420c875f0f8e 0xdd21b7c0e70ef6 0x1f2a205c62718ce 0xcbc25f436f86de))) (q (q (w 0x19bc23d8641071a 0x1f4c2aa84a10b96 0xde42cf85990f8a 0x40c3e8836f06ee) (w 0x8c425f432f8952 0x11ec266889109e2 0x19a433d868b0b56 0x1eac2aa84a1069a)) (q (w 0x1dec26d810306de 0x193426c423181ce 0xdbc2cb87c50cde 0xcac1ff83688833) (w 0x234c5b384ed102e 0x15342a982990b72 0x2d3440a84190a8e 0x13345088441027a)))) (q (q (q (w 0xcbc3ca82310fa6 0xde43e884a903e6 0x136c1b7810306ee 0x137a09ec0e70ef6) (w 0x40c3e584cd157a 0x39c3bd84db03e6 0xf1a073c4a9027a 0x36a081c38b03da)) (q (w 0x1564113413d8712 0x1f020f6c5850b06 0x5f43864231830e 0x5f633186c90d4e) (w 0x1582195cc95105d 0xcbe073847f08fa 0xca20c5c18b0e85 0x6841274329832a))) (q (q (w 0xda62458836849f 0x30a1b7cbff0fb9 0x2de45d840c3891e 0x61c1d3880086ef) (w 0xde63dd871f189a 0xe2e3dd875d0c55 0x1ab454c44198e3e 0x187c4e188d70fc2)) (q (w 0x105c30b86110b9a 0x106436c87bb10c6 0x1c7c041807b0202 0xa7409386fb025e) (w 0x10663c581370f46 0x2cda220c9c30fc1 0x1c7c0808bbd04c2 0x4dc3ae86fb0f46)))))) (q (q (q (q (q (w 0x49c09787bb10c6 0x234c20c412f8006 0x4bc2d7808100f6 0x218c3dd412f8986) (w 0xdc410382bc84c3 0x81e31385cf06e6 0x160a15ec85f1361 0x160a20cc84510c2)) (q (w 0x13462f446f9532 0x6ac51686fa88fb 0x984516447f82e6 0x3d401581910df6) (w 0x2a8c03b829908fe 0x3d638f80070016 0x11fe2cb88a7106d 0x2c250c1f31289))) (q (q (w 0x149400184a98b5e 0x3d436c44ab9056 0x78413882970b12 0xb1c117894504d6) (w 0xacc05881d503b2 0x1c7c255878b029a 0x1eec292800302e2 0x1c0058aa30986)) (q (w 0x1f84097882b0f46 0x11ac3948837019e 0x53650c87ba81eb 0x16ba0eac8d10e3d) (w 0x16ba14bc3e50836 0xdcc3dd42b391a6 0xcd410f826b04e2 0x184c30f847f02e6)))) (q (q (q (w 0x78417486070e7e 0x5b40b8809d128a 0xa74490812f0016 0xba2135c4c30f46) (w 0x24840058607188a 0x27426187a3053a 0xea41ae859087cb 0xbe454c88db0aa6)) (q (w 0x1eec1a682dd1056 0x106e3d18597106e 0xa7420d83791449 0x1e8c2cb88370f76) (w 0x1b640bf815486f3 0x130c04e83e506f2 0x20dc3dd826b0e3e 0x28920aac7a30b2e))) (q (q (w 0xde618080a102fe 0x554043808d0db2 0x1c7c3d184c30f76 0x165c41b80f504d6) (w 0x110207ac12f052e 0x16bc30b838d0b9a 0x98456487bb082e 0x9ac38f80f50df6)) (q (w 0x3d63d184c3053a 0x248407a84a90f15 0x1f8c3a140f58b3e 0x12e444f8118825f) (w 0x1e8c436819318b2 0x20d43ae87bb0df6 0x9ae0d3818c82ab 0x20417981551002))))) (q (q (q (q (w 0x404041840f023a 0x2d400380f51506 0x20dc20288008103 0x3d43f9848910da) (w 0x20e541811d0df6 0x1fcc21680f908cd 0x1e2c37d80f50f46 0x9ea07cc7bb0fc2)) (q (w 0x1eec3ae80f90f7a 0x1c20787a30202 0x9ac0a688010106 0x1f84541838d023a) (w 0xf5c0bd40f98102 0x5ee10f827882ab 0x20dc4d486e50c8e 0x1eec3ae81550916))) (q (q (w 0x103c3d181010fe6 0x3e437d80f5000e 0x200405a811d029a 0x2a0c040808304d6) (w 0x20e0f987348103 0x3e63f08c0d1325 0x10ec21885110abd 0x107c17585ad0582)) (q (w 0x1cfc465868d05ca 0x26444dd861f0c42 0x1eec2448bb90602 0x68c24586fb106e) (w 0x1f8427b80f91002 0x20ac0c6838d02e6 0x20436c80f50fe6 0x3e607380830f16)))) (q (q (q (w 0x232c329865506d1 0xe343f08c0d05de 0x3d43f9818d02e6 0x20c3c580810db2) (w 0x232c21d841e829b 0x26441e9861f06f6 0x13dc24483010e4e 0x1f8437d87bb0762)) (q (w 0xe340b981a3075e 0x20042458837031a 0x20c3c580f9029a 0x3d43f988110016) (w 0x16bc07380810db2 0x17c1ba40839242 0x190c18086270bae 0x1e2c106877d0f76))) (q (q (w 0x1fcc0b88abb013a 0x47404086d901ea 0x2fcc3f08c0d0d6a 0x21a202fc0810106) (w 0x1eec14e86430602 0x1e2c27b87a313b2 0x1b6402f86971766 0x20c3f083d70102)) (q (w 0xca202fc0f50fe6 0x68c0c640f98602 0x220a02fc05f1002 0x2b6a0a6c98900f6) (w 0x300431f8169013a 0x534400845d10da 0x20c3f083d70102 0x53602f80f50fe6)))))))) (q (q (q (q (q (q (q (w 0x4ba0aac2531241 0x6243dd82798602 0x15a213dc78b0d6a 0x1f459880730452) (w 0x1e8c490825702e2 0x1c55d84f704f6 0x1f8404086d90016 0x17c0a686fb01ea)) (q (w 0x5ec19c407d8106 0x5ee31385cf06e6 0x1d740bd864f08e5 0x40420787a30f76) (w 0x53435a818900fa 0x1f841eb805f0df6 0x1b6407a87f3000e 0x1e06780830102))) (q (q (w 0x10aa02fc3010315 0x1f8405c83eb089e 0x17c441f89b880fb 0x20e21284c48103) (w 0x210405180750fc1 0xda4003871f069a 0x3d428d87a3176a 0x1b640b980070e3e)) (q (w 0xbe404187bb035a 0x1e8c5da8c74829b 0x122c41b851b02f7 0x3d40a6818b8f16) (w 0x6b436c80070e3e 0xda20a6c0830f76 0x2bfc001427b869a 0x1e8c5da827b0bda)))) (q (q (q (w 0x5cc003871f01ea 0x20c0d786b50f76 0x62c28d82b1029a 0x20c0d686d90f76) (w 0x536003871f01ea 0x2ed408c864d14fd 0x5343f980070e3e 0x1eec3d1834d01ea)) (q (w 0xa4208cc0cf0fc2 0x1f841eb8119013a 0x1c38f814d019e 0x55407a87f30f46) (w 0xf5c05182908233 0x1b643d1871f0fe6 0x62e06787e082ab 0x53400380f502aa))) (q (q (w 0x55608c88370b32 0x20dc0aa81ad01c5 0xe9c62641198232 0x1c7c08c817f0db2) (w 0x11ba08cc7bb000e 0x232c33d80e30dfa 0x1f8441a83d7158e 0x1fcc216844f08c2)) (q (w 0x1e2c003871f01ea 0x131c0d6814d0232 0xfbc26240e3835a 0xe8441a4155898e) (w 0x1e2c253883702b2 0xf5c07186d90232 0x1fcc0a681550fc2 0x23620aac4c501ea))))) (q (q (q (q (w 0x8220acc7a3176a 0x15431385e90bae 0x39c106863b0c86 0x180424389ac835b) (w 0x26e408980570b76 0x20443a4806713fe 0x1c38f80f50fe6 0x10c41eb8aeb01ce)) (q (w 0x1ad418081ad0876 0x5540b987bb035e 0x53408c878b0ae6 0x3d43f980070e3e) (w 0x38c36c87491022 0x20da02bc0cf0fc2 0xc040ac80570b32 0x15cc0aa81730f76))) (q (q (w 0x4643c580e30db2 0x1c38f80f5029a 0x1e8c439895a80af 0x1c7c02b8bbb0b32) (w 0x178c30980f5000e 0x3d402b8bbb02c2 0x20da071c0070e3e 0x1bec3f980e3019a)) (q (w 0x2eec0b085e311da 0x1c38f80f500ae 0x336003805704c2 0x1c7c06680b10315) (w 0xe3415640cd800e 0x3d42d040e384a6 0x38e066878b01c6 0x1bf436c85311069)))) (q (q (q (w 0x176c22b80a30aa6 0x122407187e107ae 0x2eec37d87f3106e 0x1eec43180f50e3e) (w 0x1c02b80cd0f16 0xc49b85ae81c7 0x218c3d1875d0bda 0x2eec066878b0f76)) (q (w 0x1ad404e80f500ae 0x1c7c05186d90492 0x38c2cc80e3000e 0x178c4768a7e81c7) (w 0x2eec3f980e302c2 0x1eec43180f50e3e 0x38e0c5800700ae 0x23d42e141198916))) (q (q (w 0x178415f83570c3e 0x221c24c89b31082 0x1d243c58a990162 0x5363dd81771022) (w 0x20dc51c82b30005 0x2dc28d81190f46 0x5dc3dd814d0562 0x11843f085630d6a)) (q (w 0x1fcc03384bf089e 0x1c7c02b8bbb0df6 0x46607180f5000e 0x2a620a6cca30bc5) (w 0xa8c4c882710962 0x1bec2d78ca30c42 0x2eec3f987bb106e 0x162a0aac7190e3e)))))) (q (q (q (q (q (w 0x11ec4908155079e 0x15c003811901ea 0x566058884082ab 0x14c42c8878b05f2) (w 0x5dc2b3845a82ef 0x122c1628bbb1772 0x1f43dd871902aa 0x1c7c02b80e30232)) (q (w 0xe2a03ec0f5000e 0x4665dd878b0a36 0xc34184829f082d 0x178c42082210c26) (w 0x1f8461080a30cf2 0x146c1c687a30eba 0x16bc415811905ba 0x1f436c8c270f76))) (q (q (w 0x2eec37d881100ce 0x3d4003871f00ae 0x2a640ac405781c6 0x26d203ec7bb0f16) (w 0x2cfc3c587bb030e 0xb041cc832e81c7 0x160c2c284b90caa 0x17942f0884d0ca6)) (q (w 0x4660b0899f1366 0x171a0aac0e70b89 0x39c314415981ce 0x5de073855e82c3) (w 0x2ea20c5c0e71461 0x39c5d741ad81ce 0x2a607380a884a7 0x46a130c0e70729)))) (q (q (q (w 0x39c104411b81ce 0x70607381c08413 0xcc2045c0e70115 0x39c11b429781ce) (w 0x39e0738bd2846f 0x2a820c0c15f0301 0x57c38c429f82be 0xab600583c48547)) (q (w 0x13fa095c12b03f5 0x31c02941818302 0x20bc18e8bc880a7 0x6143578ad283f7) (w 0x74e0e981fc8567 0xafe0588aeb1385 0xb0647c80b1135d 0x1ee43d08c73105d))) (q (q (w 0x1c92162c8310f12 0x160a118c8070462 0x1192141c3030506 0x7cc27442f3834e) (w 0xc364458a268613 0xe619a8039066d 0x5fc40083a70db1 0x1c7c4318c4d030e)) (q (w 0xcc1b943298f76 0xcbe1eb82908067 0x247c198c38d02a1 0x247c0678150866f) (w 0x33e3d1829d176a 0x16b21abc0550151 0x46a11ac351046a 0xd40728069002a))))) (q (q (q (q (w 0xd65568aaa802b 0x31ba034c1991665 0x6344f48bb30516 0x6640b9819700d2) (w 0x1a606e84b5176e 0x1a448c80dd0fd9 0x6345554069896a 0x37600189e915a2)) (q (w 0x2b4400880b51909 0x8940c2817313d2 0x46e25a806909ce 0x6120cbcad117c1) (w 0x2d463c428b990a 0x46c0cd828b0176 0x5cc2738185044a 0x21a08dc069096a))) (q (q (w 0x61c385428b8126 0x74c4a243698f26 0x8ec10341d3845e 0xc1c05089b2840f) (w 0xdee6218aa88477 0xcee442894f0675 0x17c211dc29d0475 0x20921c5c95b1112)) (q (w 0x62437543959566 0xa0c4c4dd0d4e 0xda43cd43a7928a 0x2edc0f4817486d3) (w 0x9bc10b824083d3 0x14743b1421784da 0x9be28e83288483 0x52c1d8c0bf1909)))) (q (q (q (w 0xe560b98395078b 0xe5405f806909cd 0xe3412787d8817f 0xf141c780bf1912) (w 0x18c10c802e817f 0xec4499402f80c2 0x62415d4061817e 0x65444d82ba817f)) (q (w 0x2acc1c787330022 0x460b989e902e6 0x184008889b017d 0x2fe22784c68023) (w 0xf04017418982e6 0xe3c0b9844b028e 0x1840c48173098e 0x60c35940118022))) (q (q (w 0x80c189402f8e3a 0x1662b3805880c3 0x5cc0be80bf0309 0x51e53e8002817f) (w 0xa3c2a08b210a05 0x147c29383290006 0x444f98c3f017e 0x2f5c24882548313)) (q (w 0x183c0c4837d0056 0x2fc1c7817313e6 0x242c61f402b8022 0x626008802b089e) (w 0x18c3b1828f04dd 0x36c02681730312 0x183c05f84530892 0xae008802b089e))))))) (q (q (q (w 0x7a2026c5230ec5 0xae00880bf0056 0x321c026c04d187d 0xe34008802b02e6) (w 0xae14780028023 0x18e04a835f02a5 0x290c08f811d0cbd 0x1d840c986f915a2)) (q (w 0x12d43dc87630fda 0xd3c030409582e6 0x256c11a82e91362 0x184c34686090ca6) (w 0x247c2f185e50bc2 0x18614e80b11386 0x107a05fc4b717e9 0xba20a9c48d0382))) (q (w 0x178439f89b9002e 0xe3c32f41898162 0x64e1d6842b07d2 0x187c33d89991159) (w 0xb745b7873f032b 0x254297882b0afa 0x1e98f72 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(2,1121520014421336178),(3,131952066846832),(4,139104932995288),(6,98967590600843),(7,98967590600851),(8,1761313),(9,139104395567159),(10,214036185039945389884543622185169514101459907418177551),(12,14362787926),(13,8265123215508995792923),(15,1728663),(19,132503030833198),(20,12214255649),(21,132503030603822),(23,711647913075810337),(24,1008908581581832225),(25,284745856294081232413839851546),(26,6457112614907715666058),(27,15385102504420222361626),(28,1414163272303001611),(29,1139532211961094177),(35,9150566931048664883227),(36,15503638614),(37,56523739139064219654430750),(38,126458870874145),(39,36574286156377732552253472),(40,1035928528602734689),(41,8523238031402942586995),(43,131956496031856),(44,9187514493733734596722),(45,87421711753355),(47,11806208973589176360985),(48,93546610447365407402543579115395911905928722279251992),(49,56523960509000859153277068),(52,6509830169),(53,58654213782778251633642296189116481565),(54,9335169526511208865992),(55,2028471242300489109506482273075206),(56,1013431425616298014),(57,69823362131476081516896302),(58,118209782112370),(62,5030631847934728502655163365056538),(63,7626810007714493832351594782195768),(64,299607786041985620508739362830),(65,1843360),(66,118761685672083),(69,3166841946426044148029137236295895989476368410),(73,981904030141407347),(74,7114334241),(76,76473265944722270825103475),(77,16644882552),(79,1139547061341700301),(82,1121523315305160857),(84,14351814606019314769930),(85,767579045237236939775961128998),(94,11408883751),(95,2332717292898298866860227270467606),(96,9298276029016866521177),(97,309521584070576445756839034909),(99,118210050777247),(100,972895731307700371),(102,8855450546118566215735),(103,4868318102952823195198354429837343),(104,64986515114354248252702858),(105,138550948626493),(106,963870386419859607),(108,1040432126954569774),(109,14228750536),(110,720663362091032622),(111,6715331001493094449206),(112,1121530463137489065),(113,41210936202299090307238811345348714522),(115,2535548817784198423395765091368994),(118,604180330333784201347477020825),(119,1121499123834839191),(121,1117019166458962054),(122,131956093378672),(123,123707273224246),(124,11806208971389616201745),(126,7969808679346279465096),(127,139104932905062),(129,9187320822454533054599),(130,127005874454574),(139,96768768712843),(140,1349350269887736214376938461898709597021224982),(141,9664471073),(145,123709756268701),(149,842258351462817825),(151,284745856257174233466464870422),(153,120408268595264),(157,8043492070650799120522),(158,15503884492),(159,15436873824),(160,34759975013185411417948182),(161,102815948218414),(163,132502560841774),(165,123155772538913),(166,157786093346842),(167,1117015862554853409),(168,14362820694),(169,1010262439826583786834803482646),(170,1823976541990764550),(172,1841990940500246534),(174,995415378779332723),(176,1824012830304206920),(179,72842392727663139342254109),(180,4868238865723254535751849076211744),(186,86871888822305),(187,36272091640008665385730100),(189,4868318102953192130084776423186457),(190,86871620321313),(192,554663030772336848386302378015),(194,123155906691105),(196,124824800856404757194203143),(197,15089702383366206349318),(198,10738720915),(200,66196068168295132548989075),(201,986407080079573098),(202,8356966847808469554900690482429984),(203,48362899556349870829813824),(206,9187564043225642967215),(212,80273610948721),(214,14942425704640249831496),(216,15503646784),(220,517963990832963610),(222,427413762655321143917864083924467887513646),(223,16107913306),(224,15052993577442018517068),(225,91819019944070),(226,94018043199622),(227,9150409306712719835270),(228,124804368777350),(229,626472924403049035414726164632),(230,136904298930380),(231,95117554827398),(232,99515601338502),(233,69520097636387948424413318),(234,1080950779504500769),(235,76170591286023999340290080),(237,9298276029017134923869),(238,9187564043226314096814),(239,4125806661722910743014263376384913609589063714),(241,93465401024551),(242,10847144907794660253702),(244,2454456320291001043248023547076630),(246,511804786755282129721090455014657052999714),(247,1040455771018895529),(248,1499271),(251,8523233532200489115763),(252,1085495068377948360),(253,72846304000421596683501674),(254,1035927981128999046),(256,1012672734756945604285275889698),(259,589388003217035608222901295356299104829472),(260,29233222134314316329594321042099601097795785900042),(262,12618090910408166268950),(263,1035949424625729650),(264,9335174030106943537182),(265,1035919732711039073),(266,128104917229737),(267,101716906598566),(269,104576695600647841765367834),(270,8597025012095827361942),(273,9150422796064212107291),(274,123155772473377),(275,277330306866150144393750085666),(277,56826191963904516446953612),(279,102266125508746),(280,1135030262003892257),(281,9150296712868308394014),(283,64470093344386203849759068954793607185),(284,102266863739015),(285,299616248301339463385859964953),(286,136351656902713),(287,8486340044054143639649),(288,123155906437153),(289,36574175444400187866800160),(290,16174915760),(291,1941675),(292,139103321661585),(294,136905372786861),(296,8486466128349022462086),(297,15053106169082507141192),(298,8264852994036614610977),(301,176477791019034),(304,14351832620417824284678),(306,9187564043223428407410),(307,123709622419609),(308,132506654728361),(309,123705729687699),(315,136903762043084),(316,284745856257169717222252421142),(317,8854950627315118743611),(319,123616834470152191827386402),(321,7626953570371634206016490975977494),(323,810745251450986635),(324,1544801199621603384),(325,4422102624257213091369524367876211),(326,36573843362474465589395478),(328,3357676749022323531798),(329,309521584070535900715876286496),(331,963203790936997240536834424849),(333,11585118260682304167978),(335,981886983817388059),(336,11812552750),(337,10469253151),(338,968375087236817043),(339,126456320942215),(341,14564114486),(342,6899897523071393882256),(343,9187564036076602826866),(344,100617327632498),(345,86871082541087),(346,56826413423925238221193362),(347,8338887703498350567538),(348,14631157850),(350,10588976087196683132960),(351,3210102794233623863322),(352,1080963976730959895),(353,4612122915974116999197),(354,96723363845178457974456352),(356,86747290529857163462180890),(358,309512818472796393025531281434),(361,95667175546895),(363,136904768463029),(369,11437499272096421175334),(373,1540297598853111833),(375,1540284404713578521),(376,517287690242628605853346771535619414253600),(377,123709756268697),(378,1859771),(379,1105967),(388,1085494516071653521),(390,309504657079788835163043348512),(394,10201473048),(396,1139534415279685789),(400,1121498023584948377),(401,9187523502580377649304),(402,614090803558139171936910303347),(403,131951194357894),(405,16644964472),(407,34759975013187609233186838),(408,15503671382),(409,139103321718941),(411,571984515266740828984932818970),(413,6369444191265950461862153529212954),(425,8892366595144202551320),(427,117570065252510226595323919),(430,136903761952921),(433,9335137995266167873751),(434,123709555277981),(435,139103053611165),(436,1008908581716049953),(437,98968060395688),(439,8486511197880870289497),(443,6863017558367844589683),(444,37783174906860529969782809),(445,1040432131384664214),(447,14832787656),(448,9298280541962477576307),(450,842273747646120104),(453,299616248522722925113529073690),(459,616559126079233723450562674832),(464,1121520017105748125),(465,136905372786864),(466,136904298463389),(467,102265722585134),(475,4612122915974116933661),(477,10551929440923711389721),(479,5030592235064020652215315697631264),(483,98967590625448),(486,1085494518890602715),(487,139103724904669),(488,123709890977992),(490,963870386419859479),(492,37783396492986989851140125),(493,12470404365078758055954),(494,15101296729),(495,123323051687098434535473170),(496,132503433502889),(497,1135043461714329800),(499,117112149532786),(502,981902380739747955),(504,123709890822301),(505,981901281160478835),(506,981902380672106611),(507,10200932376),(508,98967791960232),(510,4685689757393031021134186086137887),(511,15100780697),(512,15100747921),(514,139103321710745),(515,824257699667894444),(516,98967590600871),(517,15975668589031089176608),(518,1139547611097391308),(520,1121528813467689160),(521,1085466478256726191),(524,299616551602849651702133833759),(531,15436816535),(532,9187564043223227007144),(542,103372308143979643743690774),(545,1121528812594921645),(546,37783211994006760236449824),(555,37783211917454912755327005),(556,7708108006276379231926934898696224),(558,8855446079355061403737),(561,123708481200285),(568,123709823836364),(570,121510196109427),(572,9298280537012527595635),(574,61964384938171274156474513),(578,14362001441),(581,2072690),(585,11437526309087280939033),(586,4464630027627574779929),(588,26296534919090934823247901),(589,37783101264017565484982304),(590,68462949890891963628448042178331508792),(591,126458200129675),(592,1040433780786323594),(593,103674280907581367764910105),(594,72842245135696150887923737),(598,41875225666782005104206695762565955729),(599,1135030266232520860),(609,1794162),(612,13909362977973501091862),(613,824246153520562329),(614,1859699),(615,1884387),(616,16644907175),(625,139103724904664),(628,132502896558225),(630,103916131229862),(633,13282160193960348811304),(635,8855256894083166822423),(636,1044962122311000233),(637,1121523315976298665),(642,9150666051479267508390),(652,623994626103823074597868527782),(653,1532018),(662,13023964301730452537376),(663,36574175444400737622622240),(674,2535585955985303143781221217329166),(679,16443531378),(683,13872496542212319518776),(685,6863017558368448749683),(689,123709823328401),(691,136905641074802),(697,83566574952471),(698,1135043461982617715),(707,103371201177208933120147543),(709,139103657795805),(717,846826250805483333048840445974),(718,1116995523670524024),(720,138553096355955),(727,1966310),(730,74962256293718157952106630),(734,11843201539279130345503),(735,16643981359),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(740,15089887040847405711394),(742,3514655),(743,3547451),(744,13651153631026661179442),(746,3514649),(747,3547417),(748,1035930730847658123),(749,27808651527870649867649046),(750,3514653),(751,3547421),(752,3383583),(755,1121530462063755417),(756,3547423),(760,11806461178467179749408),(762,3186983),(763,1116992773347090489),(764,9150404801458388541468),(766,37782916796570231252451357),(767,118209782210714),(770,4464580488031405129753),(772,3449143),(774,3547447),(775,123155906789409),(776,3383611),(777,3416379),(780,14020088512500852293692),(782,12802558334100885135386),(787,3547457),(789,2398346975798534291481),(790,1035908187906162790),(791,131953476337832),(792,124528251295934270784405529),(793,14832844938),(794,3187027),(795,819738700904136727),(796,1035907085977788447),(797,284753715345052483775252078606),(799,284755528881373903497283764246),(800,3514711),(802,1080944184179867760),(804,3394610769566388969494),(805,409875950441480218),(810,12987070831177367224352),(812,1589839395187032124),(815,80273610948714),(817,711652313672458273),(819,963880283702419595),(820,3383667),(821,3416435),(825,1085494517279613073),(827,7505105637502890508614596360028190),(831,36574249231378683204468765),(832,986375740105891990),(835,849264650346164774728439889952),(836,1966144),(838,3416445),(839,309504657042854804172140847118),(841,37783396492986988307603485),(844,309520072913274905323253260317),(853,981871589849776161),(859,94905288935630121780789279),(864,684627416971264024),(877,16174882930),(887,72846488039983529633185824),(904,36574286205931623916429337),(908,10604478497),(912,1103481976277581939),(916,16980508762),(919,837749804301860922),(921,80273610948672),(923,1121499123901980838),(927,3383607),(935,100616052662425),(937,11543904397),(939,1621353595046060072),(940,309521584070535900715809177632),(942,1080966175620202557),(945,123155906379809),(947,309521584070535900715808981017),(948,309514329630174497402702397472),(949,16107651130),(951,1544770410074472480),(952,11807001702232020680736),(953,8892118861434395500689),(954,9297978754048064987190),(966,9150593986731289845789),(971,9150593984536695742522),(978,1558314196654317597),(982,87421711728779),(990,3549661868815204458824508392079386),(999,15237528551280588808214),(1003,132506252083360),(1004,126453636219014),(1005,16107405340),(1018,9150593986729276547159),(1025,66497856869814173953056908),(1034,8892398123648451731622),(1039,102816082608267),(1041,16912449583),(1043,299616249482075199291347124249),(1052,9150598470542459920441),(1056,19647258430245742634549270),(1058,11437373169657520209951),(1060,10551947470165694996502),(1062,3449209),(1063,3088705),(1065,131956832206944),(1068,3088737),(1069,36574286124865180886564896),(1070,8486484160886587252763),(1074,2892091),(1075,720663362091032723),(1077,71946777714159531832689697108019986472),(1079,86441553801713007995387935),(1080,708131022280062442320593084447),(1083,16108011584),(1084,11812519982),(1085,10551947470165694996494),(1086,86441775180659589822799886),(1088,842269349062525062),(1091,86441553801710807428620317),(1094,309514328670813196232205615135),(1095,995363693812990016),(1096,1044962122311065775),(1100,309521584070576447957808676896),(1103,3514721),(1104,79172421369905),(1105,29319845686888028321480733),(1106,37782916774043986778521632),(1108,3383643),(1109,194069977063506),(1110,11807033199944372977696),(1111,2580767),(1113,1134987379708313724),(1114,6862904954082770862138),(1116,29319845722916825407553568),(1117,36574286084320138514333728),(1120,19647073926779507122053142),(1121,2810167),(1122,3449175),(1124,157785824878614),(1125,3383639),(1127,2547999),(1130,9150593984536427307062),(1133,126035128903319903525101618),(1134,1117015865104793657),(1135,132506990272657),(1136,11806461178465904492561),(1138,824241204979908742),(1139,36574286124867380446691360),(1141,50478224155869445255217178),(1142,3416411),(1144,12765664863547799822362),(1146,11806208971389213605905),(1147,139104395829424),(1148,16107421726),(1149,127005875364010),(1151,123708548259985),(1152,1134992872366907451),(1155,102810176348224),(1156,12482723887),(1162,132503366402223),(1163,15200409883151800991773),(1164,1425515),(1166,842274297670213779),(1168,1966254),(1171,15033172015),(1172,15033811040),(1173,1135030266030686301),(1174,64987511238522682488291475),(1175,37783211921949166198521888),(1176,309520072027714081350872203293),(1178,65587804796810836253736992),(1180,102816149495854),(1182,9298275992726473170974),(1184,136346555850807),(1186,102266326794378),(1187,1116976274834137143),(1188,1966127),(1189,8264938578374533824545),(1190,11806461178466844147744),(1192,1116992773749678110),(1194,19647258430258388293386262),(1195,12685009069),(1197,11585073225236054728730),(1199,16913408201),(1200,10201391128),(1201,1396207697464320022),(1204,136905372328105),(1210,131953543487632),(1215,34760196396652087829258272),(1216,118209715232907),(1217,309521584070549423609117614102),(1218,113643639274792352479641625),(1219,36574286156395326617550880),(1220,123705729695889),(1222,284753715345052498618726211606),(1223,1121520016703504534),(1227,16174096433),(1229,11408908334),(1230,138554640236765),(1233,1558314197057232922),(1238,517964540790104086),(1239,16107618358),(1240,12987052816778924843040),(1241,16926990841650492131721238),(1242,3247018800379179819034),(1243,1085494518957400233),(1244,10551929453568162258958),(1247,136904298954967),(1249,10551929453568162258970),(1252,16107003968),(1253,1121523315976364201),(1254,1121530463808970968),(1255,15033311328),(1257,8855279414832968810608),(1258,1121530461929537689),(1261,9150598488137263218840),(1262,792721505616273543),(1265,123617277192009961460531234),(1268,87971601817739),(1270,123709823361169),(1271,123708816728209),(1272,524335),(1274,72846488039968136470396960),(1276,981886983818403975),(1277,1040455770481967273),(1280,86749319432977109074837529),(1282,111838699131638170830815282),(1283,16175169737),(1284,1855580357618237472),(1286,299610809352780439751368302624),(1287,14905428604010761609222),(1288,127008761258150),(1289,9187564044322805768351),(1290,138554640228553),(1292,8855446047466539458593),(1293,1116994974383554617),(1297,11806479192865622130720),(1298,309519768837001462063827255318),(1299,11806479192865622065184),(1300,1139547610493149365),(1302,37781108803955435071840278),(1303,1558308699163549783),(1305,11806479223652350337056),(1306,117269494144196338226946082),(1307,1540294300586934359),(1308,37782289463144991374442527),(1309,616566985867709920896671506464),(1313,87421711761553),(1315,227055057428562),(1317,10670530583),(1319,16913408232),(1320,1121515068766748853),(1325,1860049874130239575),(1326,11806208971939439173661),(1327,1117015867454570701),(1328,188026622509143),(1329,10738720907),(1330,53497365842395795596451862),(1331,12987052816778589241376),(1332,11806208973589042167833),(1335,15436529718),(1336,127005875322926),(1339,29319808829438023770046493),(1341,37783175050993312446734368),(1343,1558308699096408090),(1344,132502896615594),(1346,120407194804371),(1348,1035927981598785670),(1351,139104395993248),(1353,1049465169229701254),(1354,1085494515534741673),(1356,1117024661197946937),(1359,120407194779795),(1362,8486340043504388104326),(1363,102266326794395),(1364,1040432681274695830),(1365,96217066455174),(1367,1121528813467689177),(1370,284755528844466903999347687453),(1371,87421443252359),(1372,963870386017198219),(1373,100615985512595),(1374,1121528813870399654),(1376,128108541427846),(1377,126458401570950),(1382,10603585566),(1384,87971601784967),(1385,86871888756769),(1386,15637856423),(1387,124528251295933721028591641),(1394,11437499272096353927190),(1395,8264857502583775559738),(1396,123705729687702),(1398,136355080093864),(1399,8265123232005697019962),(1402,1121530463137759399),(1404,56826413423925238221193367),(1405,102816082608283),(1406,127005405601927),(1409,9150296712869919252510),(1410,132503701938349),(1411,86445058993852977741291542),(1412,1121528814205984944),(1413,15436333086),(1414,9150548933144977547322),(1415,9335174027362191507637),(1416,9150404799260976144438),(1418,1117015867252736089),(1419,986380138286637190),(1421,1008889886528970839),(1423,15200680102428179562528),(1425,1035947775425339526),(1426,136905372336297),(1428,127005338452103),(1429,127005875372078),(1430,824246703410618515),(1432,1035947775425069190),(1436,824254949747777674),(1437,963857191877664907),(1439,9150666047630171045977),(1446,74962256293718160435437736),(1450,9150566931049000927325),(1451,9150404784419448447030),(1453,4543710409148386094868209466605594),(1454,11843895192582221398072),(1456,1035914782559707169),(1457,138554640228519),(1458,15101296673),(1459,1040432681274720431),(1461,1040433780786323622),(1462,127006076756143),(1463,11437499272096421175318),(1465,810742502202212376),(1466,98967590600810),(1467,1121530462130839705),(1468,828762948898177171),(1469,1884207),(1470,126456052441258),(1473,837766299459616903),(1474,10671538315),(1477,1035926881885814886),(1478,11437373169657520111647),(1481,131956428595296),(1482,16107962464),(1483,136904298463385),(1484,136904298455193),(1485,8486213926217247629345),(1489,9150404794861318774800),(1490,11409891374),(1491,708167595791306957865349406752),(1493,828762946549137542),(1494,393702715667657787947958591520),(1496,6863017558368784269427),(1498,8855419042361449373723),(1499,123155906756641),(1503,15436791894),(1504,1040433780249149575),(1506,1121530463808970936),(1508,1121528813870317752),(1509,8043744286519219970071),(1511,123709554942105),(1512,11843201539279130247199),(1514,12765583798204147130397),(1517,103371201321300479883870230),(1519,113643491624268673533354039),(1521,132502896615563),(1522,12654984380961251581974),(1523,1135026959979126877),(1526,1540350377290588247),(1527,1139547611097522381),(1529,1080947480969617441),(1530,34759864332723168586686486),(1532,9298275991627162722397),(1533,9298239962829606887517),(1539,34759864332723168586686489),(1540,36574286124867380379582496),(1541,284752505349182113926925770778),(1543,1008923974476578905),(1545,100616052662407),(1546,80273610948655),(1551,1562782060006227994),(1554,1932107468168167511),(1556,1117016417008615576),(1558,963853891262038105),(1560,842273747645841542),(1561,16913318012),(1563,15436562490),(1564,15436316700),(1565,15436824666),(1567,1035951070201561121),(1571,132503030800430),(1572,12483657899),(1573,986380138353778822),(1574,1080950781652107297),(1576,1008908581313396769),(1578,277330306866190676790396420130),(1579,10671570977),(1582,11409866798),(1586,194069977063450),(1591,1884224),(1593,96718677800160054364004384),(1598,15436283928),(1600,86871887847452),(1601,309512515282083774287235506198),(1603,136904298913952),(1605,104577839258251313914986555),(1608,614086269458946160840778915898),(1609,16643981425),(1617,229254349152282),(1618,75264635128894884081246356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2532761 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6562be80950329 0xb8c10284e509e5 0x58433285990f42 0x15541cc83b31062) (w 0x160c2c28557097a 0x189439f884d113e 0x14bc406861f0c46 0x21e20b0c7b9012a)) (q (w 0x652102c1e104ba 0x81417141958e7e 0x14bc415819504e2 0x65616e87b9012a) (w 0x6560ca85990f41 0x6545f3859f0589 0x15f416e8161115a 0x162c25f4161812a))) (q (q (w 0xedc3f4419589c2 0x81637887af0ff2 0x83210cc2290005 0x544dc422997ca) (w 0x14b432a40159386 0x93e4658630846b 0x182446282830839 0x44c104425d909a)) (q (w 0x17a42eb83010776 0x1e4c396879d0c4e 0x8344c686430eee 0x187c10441138146) (w 0x1cfc08885d50b9a 0xa745b789b30c16 0x1ebc3bf87990602 0x28c08987390fd6)))) (q (q (q (w 0x44e54080028147 0x17ea104c9690005 0x6f2137c1e502aa 0xa0e5b781bd86da) (w 0xcc30f81890315 0xd3414e827f144e 0xaee08485da84ff 0x289a189c2430fe5)) (q (w 0x189c30685cf0506 0xca60588ae48507 0x26321a7c0f50c89 0x21c43d0436d8162) (w 0xdf63f887890f72 0x1fe43c8886f0f51 0xec61f884c0872b 0xf641c580f70dcd))) (q (q (w 0xc0c24c43b3869a 0xf163bf86f10fee 0x4621e9c2171551 0x21ba08cc0b10606) (w 0x20c215ec481057a 0x26c21ecc8370a3a 0x13f41f843e58cb2 0x7cc1bd83d287d3)) (q (w 0xf4e1a5838a86f7 0x1e3c41e834d12b5 0xd341c543eb8f7e 0x2ec45bc809887df) (w 0x1f5a04cc1f316ce 0xbe42c2440f851e 0x232c1b3867b0132 0x1e5c33f8a370dd2))))) (q (q (q (q (w 0x284440a84f102a2 0x24640f98891071a 0x13343d387a10f36 0x20bc21a864a8133) (w 0xf5c5b689291232 0x26408a838d02a2 0xffc1648ba68133 0x45441386d70802)) (q (w 0xe343d0882f02a2 0x2645b680031232 0xffc583409982be 0x188c27887708593) (w 0x1e9c3cb825d051a 0x1b1a146c1510162 0x97405185e50592 0x2c414684e3085a))) (q (q (w 0x286c1c6815107ae 0x2643c987a70eee 0x1e3c05882908147 0xc0c5ad428d87ae) (w 0xa4646a8435053a 0xf5c08a815f0c96 0x105e21a836c8593 0xa3416487790f62)) (q (w 0x10b41b682aa851b 0xe340a8828d09c6 0x2662d080990146 0x28e51c83fd0005) (w 0xcc2146c7b91062 0xfac30b85cd10de 0x122a164c1150f1e 0x1e5c32a43eb8132)))) (q (q (q (w 0x7cc28c43fd8f36 0x1e841c689190837 0x2464146441d87d6 0xfac20e838d0836) (w 0x2f7c10585c2851b 0x21341ac8375108a 0x43c2ae86270c1a 0x302432e8657141a)) (q (w 0x1e5c1fe8481136a 0x1cb43ce81510f36 0x34c420410f8f4e 0x232c175420b853e) (w 0xffc25286c6853f 0x286c058810f0416 0x1e4c3d387a90eee 0xa340a883eb0132))) (q (q (w 0x201c08c8790821f 0x30641e881d0182 0x1e3c0ed814d10dd 0x319432a4119822a) (w 0x45446a87810902 0xc0c0588c8283b7 0x454060811903b6 0x1efc15e87b08183)) (q (w 0x30606087790f82 0x2b5c10583ff0dbd 0x1e442f083030162 0x1b9a08cc83d072a) (w 0x2d520edc0f702ce 0xc0c2fb8ca307fe 0x21bc05885e31906 0x46608a811903b6)))))) (q (q (q (q (q (w 0x1bac1ff82eb0d91 0x179447688c50f4a 0x1f043df886f0bc6 0xfac06081190ef2) (w 0xe34087828d02a2 0x2db415c40998132 0x213c2bf40c18132 0x14e413884f1144e)) (q (w 0x15fa087c5550a7e 0x189c4268a27132e 0x14342d486950d22 0x43e2aa834d021e) (w 0x4660f9838d0a31 0x2f7c533839903d9 0xc0c39c87e90fea 0x2b5c36741ed8fee))) (q (q (w 0xdd41a481ed07fe 0x227c30f867b0be2 0xf14422860b0e7e 0x14a4270838d02a2) (w 0xa743d787f70606 0x2643cc80c10efe 0xf7a105c48b03db 0x2e3408680170316)) (q (w 0x5445e580811386 0x178439f88cb071a 0x1fe41a68c730c3e 0x1dfc18181ed0416) (w 0x1e643d787f70182 0x24a2040c0990e72 0xffc61440998612 0x5cc0c380990183)))) (q (q (q (w 0xa8c0af82b30022 0xc2400189f10102 0x266040815f0566 0x24a40c5c28f1229) (w 0x82e2008c2883db 0x82c04c818703d9 0x57c0b980110566 0x62c48c41ed8102)) (q (w 0x7b43d88095051b 0x4415980990416 0x2060af808102e6 0xcca04cc38d0f2d) (w 0x133419241af835e 0x82e040876a83db 0xcc20f6c1ed1241 0x2040f642a3886a))) (q (q (w 0x1e2c54c80ce83db 0x1e6a067c1ed0102 0x2643d38a1b0a5e 0x21ec1ab88488573) (w 0x17040ef86710bd2 0xbfc19b41df853a 0xcc1a4834703be 0xa7408a84e1050a)) (q (w 0xaf664980ce83bf 0xcc2199c8a914fd 0x23540dc43318486 0x454181838d02a2) (w 0xdb429787808373 0x6e41c681510522 0x33c15c8115057a 0x1dfa0dcc1ed02be))))) (q (q (q (q (w 0x1fdc3f987e90662 0x6e60f680810372 0x1d4440c851d03bd 0x26ca0efc78f0f4e) (w 0x1ae4124823d0ae6 0x45414e85a303be 0x77e3d3878f0592 0x77c148c303135d)) (q (w 0x2974199861e8573 0x3dc35186e7050a 0xe340a88c0b022a 0x1e42142c1150572) (w 0xafc1d98b110492 0xe340a883d70c96 0x77c1058115050a 0x6e40f68081019e))) (q (q (w 0x902067c081037e 0x6e60c3880102be 0x1b620efc0cf0102 0x1b1a0f6cc4d0802) (w 0xec2120c6a50802 0x454325842d0712 0x57c1eb8c810482 0x5e40c1848502e6)) (q (w 0x77c067801102fe 0x1aac20086ce8307 0x33c0bf81df0306 0x33e040868902be) (w 0x1dac051848b07b1 0x2040df80cf0102 0x60e2e481c08147 0x77e3c088d50a5d)))) (q (q (q (w 0x20041c680e302a1 0x82c08a80a30102 0x90612189ce81c7 0xe340a8829103be) (w 0x28c04080e31926 0x54413d807c81c7 0x28c0678081071a 0xdd203ec20b022a)) (q (w 0x20c430f81af1142 0x147464185e10fb6 0x26bc058886f0932 0x324c1c681510522) (w 0x20410580e300fa 0x1a2404081bf0146 0x13b4115407d8102 0xa1c01f80451676))) (q (q (w 0x9b44a288fb06f6 0x57c0f6403f83e6 0x100436b40a382fe 0x6e4051851d005e) (w 0x57c03e808102fe 0x1602017c0810d12 0x39c11384bb10b2 0x1f642d843f06aa)) (q (w 0x1734040c0a9052d 0x6f417d86170b82 0x94a051c28104fa 0x2c451240cf82b2) (w 0x2c412e40e3900e 0x223c51686ea82b3 0x6be25a846b092e 0x33e4068745019d))))))) (q (q (q (q (q (q (w 0xf2c31388e101cd 0x261c1498c090d0a 0xddc2aa82f90afe 0x165c35284f10f52) (w 0x2464184889103e6 0x1e6c3d080990e5e 0xeb43ce872d0f4e 0x2462073c4cd0722)) (q (w 0x6e61d6882f0942 0x77e0f983771755 0x58c0b280af04c1 0x1d5a057ca3504be) (w 0x15fc1cc81ad0cca 0x10d432e868514ce 0x17a40578a2682cb 0x155444c81650c4e))) (q (q (w 0x24642cb8831069a 0xc3c18581df0006 0x10d41c883ad05f2 0x1282057c38d02a2) (w 0x165c4184165875a 0x2bc3ac81651232 0xe340a8843501ce 0xbe43ac40af8372)) (q (w 0x165c0ef881d02cb 0x1d520d6c80d1232 0x24642cb81df02ca 0x10d40d680af0e8a) (w 0x5440738391075a 0x24a2057c1b9071a 0x2be1d680af0942 0x2bc073c3251241)))) (q (q (q (w 0x283c19440af899a 0x44439f818902aa 0xa741b980330c3e 0xed4289818282ab) (w 0x1a5432e84bb0b5a 0x60e138891482cb 0x60c019810d02a9 0xd343c7875105fe)) (q (w 0x165c41e8a25107a 0x24641c681510162 0x1e9c417878f0a4a 0x60e01780af09c2) (w 0x2c45c6820102a5 0x18341ba838d02a2 0x239c34286870c4e 0x1ea42aa82930b06))) (q (q (w 0x2643bb8a1b0b2e 0x2bc3ce872d0f36 0xba0d6c183005e 0x2c40f441b98b2e) (w 0x77e3ff8789086a 0x195c4d880bf14cd 0x43a0f4c0b102b2 0x23741818791086a)) (q (w 0x2bc0d6838d02a2 0x8060dc8183005e 0x10d43ac81e90f21 0x7a4071878083d3) (w 0xe340a881b90402 0xbc0578183035a 0x77c28e834e81c7 0x5445e0832b0606))))) (q (q (q (q (w 0x26bc1c6876b1242 0xbc1d680af01c6 0x5cc01f8918815f 0x183c0c287630022) (w 0x57c3b18185051a 0x1d8c0c38b93015e 0x362057c15f015e 0x38e3dc80d98a4a)) (q (w 0x41e21a81071369 0x184329818904c1 0xa5a030c29d0972 0x55c0d586a71192) (w 0xd442e0806108f6 0x49c0588435068a 0x23418382fd060a 0x1cc43d981070dd6))) (q (q (w 0x236c31e841e80c3 0x15540588435053a 0x1efc030823c811b 0x155404684190ef2) (w 0x54421a85970f82 0x24645e08733071a 0xeb40718779053a 0x1ee43df8793005e)) (q (w 0xa32030c0af0f62 0x57c030818501b2 0x1ee44e480af0f72 0x130c0174061815e) (w 0x1424103406180c2 0x26c41f288b90cba 0x28541e8408d869a 0x6e408c40af96ca)))) (q (q (q (w 0x20bc3b3883081b3 0x99c29283f70f42 0x10b406c80030752 0x6e450a83d1097e) (w 0x39c0d88061005e 0x2bc07340d9899a 0x18426680d90b2e 0x36601784c3005e)) (q (w 0x179436385d70029 0x56405883ff0d0a 0x544069835b0b06 0x1ea41c682930aaa) (w 0x11ac39687a71436 0xf4425f82ab085a 0x18401781b9142a 0x15cc4aa401581b2))) (q (q (w 0xea413340e3847a 0x5414e80d301c6 0x28541e884bf0556 0x364030802f0372) (w 0x20f431886de81c7 0x15cc1728a250e7e 0xa7407183ff047a 0x12fc21682ab002a)) (q (w 0x1840178a1507a2 0x26ba00ac0d90372 0x1daa071c01501b2 0xc0c64940e7802a) (w 0x28941ec41079532 0x38c05880e7020e 0x36400a838d02a2 0x5601784c30372)))))) (q (q (q (q (q (w 0xffc216823d17e9 0x28b437580b1097e 0xe340a880b1035e 0x18414e81b90f82) (w 0x543bc8793005e 0x5601784c301b2 0xd34346861f0939 0xf64303873f0aaa)) (q (w 0x7b4649876b16de 0x2c40af817f020e 0x3640148011090a 0x18400a8597015e) (w 0x165c0578689005e 0x130c00a8061005e 0x322c3ff4015805e 0x5461b402f8fe2))) (q (q (w 0x2be00a809a80c3 0x2bc028c2a700a1 0x5409f8a6f002a 0x10404b815a81b3) (w 0xd9c1d780db007a 0x1b5c01ec38700da 0x4541c583450476 0x148c01e86d480db)) (q (w 0x30e41a2823b00da 0x30ec08a838b0696 0x2bc61d841702a2 0x4fc03080d9002a) (w 0xcea01ec597002a 0x16ba030c73f0c22 0x546198015007a 0x1b611f8002807b)))) (q (q (q (w 0xe7405688db019d 0x24bc3108111021a 0xfbc0278759144a 0x29bc14e830318e6) (w 0xd34057855500a2 0x4fc00a8c37007a 0x25841a9403d802a 0x1462cb8c3a809f)) (q (w 0x10b450083bb022a 0x54463e858b097e 0x12fc04f836304ce 0xf400a8c370b16) (w 0x16bc00a8c33015e 0x14342224097802a 0x3661ee810e819f 0x289c138821515d9))) (q (q (w 0x267430c86950c4e 0x2dec00180d908f6 0x540578c37069a 0x16bc04b85a3007a) (w 0xf600a8c6f002a 0x58a04bc2390005 0x257c1f140af8b9a 0x30cc01e848a81c7)) (q (w 0x168c071403d802a 0x542d78015007a 0x1944ee8250807b 0x149c4298003051e) (w 0x57c61f8bb7030a 0x61c0088173002a 0x10045cd40e7807a 0x1b62087c15f0c72))))) (q (q (q (q (w 0x4660b9817d081e 0x49e0af84010565 0x147c29380030232 0x540af80e7021e) (w 0x1ec2073c03d02fe 0x13a43eb80650426 0x149c1598003051e 0x39c3df87b710ee)) (q (w 0x57c00a803d02e6 0x39e18b82a4807b 0xe02087c2470a7d 0xc6c2ad411988a2) (w 0x154c0678b0882af 0x27340ce834d05f2 0x33e15587911792 0x1d120acc5530bcd))) (q (q (w 0x6ec137415f8a3a 0x2dbc08682e90406 0xf040ad410d853a 0x5fe2b389d482c7) (w 0x6fc3ed84890c91 0x246404a89288307 0x25604a87fe8313 0x15342a483fb07b5)) (q (w 0xc1c14482ea833b 0x5443d386c7161a 0x6b60f084928357 0x5b40c68035154d) (w 0x63621a8a7a806b 0x1b5a0d7cbc10c89 0x26720d8c82f05d6 0x2abc20884bf09fa)))) (q (q (q (w 0x7260e485b48373 0xa0efc02302dd 0x7d400141e783ce 0x7b612b829483d3) (w 0xa0fac22d0005 0x7ac00141f383e6 0x806131800283d7 0xa101c6670005)) (q (w 0x2a24001420792ae 0x84e4c080028417 0xa10acaab0005 0x2bec001422b954a) (w 0x8e659c8002845b 0xa11dcb830005 0xf84001423f969a 0x77612b81dc8493))) (q (q (w 0xa128c4fb0005 0x34400142538ce6 0x97e1fc800281a3 0xa131cbe30005) (w 0x2ca4001426d952a 0x9ee57e800284df 0xa140ca130005 0x207c001428589f2)) (q (w 0xa262038002850f 0xa146cb670005 0x104c00141338266 0xa464fd8002851f) (w 0xa134c2690005 0x1dcc001429396fa 0xa962ec8002852b 0xa153c59d0005)))))))) (q (q (q (q (q (q (q (w 0x220400142b3922a 0xaf63de80028573 0xa15fcb050005 0x95c1694117822e) (w 0x31e06380028593 0xa029c0530005 0x12c00142d3954e 0xbf620580028097)) (q (w 0xa182c3090005 0x74c0014217842e 0xc1e4a5800283a7 0xa0c4c2570311) (w 0x2dac001415782ae 0xd601a800284af 0xa0d7c1af0005 0x33c00143099782))) (q (q (w 0x62e0c58002819f 0xa185c8df0005 0x184001403f807e 0x18600884848007) (w 0x160a187c4fd01b5 0x10401a43258d0a 0x5040df433182da 0xcce04e81e10283)) (q (w 0xa06ec19f01b9 0xe2a001cb6f1496 0x1c04480812f1496 0xc6438c43378606) (w 0x2d4399431982e6 0x20a0cbcad1032e 0x134c2a4433b82e6 0x27bc0ba434789ae)))) (q (q (q (w 0xc6423081cd02fa 0x1a9445a8a428633 0x3144018819b15a2 0xc60b9879b0f26) (w 0x66e0b983a116c9 0x8d21a7c1a30749 0xd4622e86d90602 0x10820cdc19b0e31)) (q (w 0x1ada1a9c6531196 0xbc21aac86f115e 0x184444f861f0d16 0x10dc31f42f18c2e) (w 0x1bac06e86c90c6e 0x5fc187859286af 0x27e40b8417f86ba 0xfa4191430f8046))) (q (q (w 0x69414a43638366 0x2b44433862c834b 0x16f41b84295833e 0xdde0588a2c86cf) (w 0x1c321bdc3ff0d7d 0xc4c3fb41338266 0xe2e55c87ac8627 0xca189c3130fd1)) (q (w 0x11c1df834b0a66 0xf5c1518b3f0dfe 0xe5616e80190626 0x5a453b82430dfd) (w 0x6418983d7072a 0x6c1e9416985ba 0x6e0b488050de6 0x5a602d819f032d))))) (q (q (q (q (w 0x5cc331825313b5 0x219c45941978022 0x90e0cf805b15a2 0x228c25d88650379) (w 0x18dc264898484a7 0x1ebc179823d0d92 0x1f041c686930032 0x19ea179c2dd0dd6)) (q (w 0x230c173431394b6 0xc6018836885cf 0x28ea1b4c35d16ed 0xc7c21443958902) (w 0x2961ae8bc9014a 0xe6636b805f0df1 0x270c08880170219 0x43619480b11372))) (q (q (w 0xe3400c8bed09c5 0xe8606e838a873b 0x1c0d783ad0036 0x23e4195876b0482) (w 0x16bc1c68019002a 0x48c0df401b85ba 0x29c13c82290fb6 0x6418186d7185a)) (q (w 0xe2c3ed412385ba 0x1b6427b81af04f2 0x1014091851d019a 0xe3447c80190036) (w 0x16bc16e80150656 0x6fa00ac76b0d12 0xb0447c8597065e 0x16bc3b5838d0032)))) (q (q (q (w 0x42c30e401b85ba 0x1f6c017834b019b 0xc040538228805f 0x37436b8c0f0247) (w 0xb7400c83d7005e 0x1d740668bd4805f 0xe84066c76b0fb6 0x14744008007035e)) (q (w 0x1ca42cb83d7005e 0x1dac1c680190036 0x1e16e85af0d12 0x256c30b86410739) (w 0x1ca43ed834b0216 0x54003801b069e 0x1a242d782dd0ed6 0x61c18c8b94800f))) (q (q (w 0xcca00ac8f9007a 0xd40b782d3075a 0x1dac14e801502da 0x1a24003817300c2) (w 0x5540a981d6800f 0xa0c13f80670c86 0x147440687ff0cbe 0xd9c17f82fb02be)) (q (w 0x6ba00ac29d069a 0x1b5a00dc3ad01ea 0x147400a802f87fe 0x1f6c0df83ad0036) (w 0x64160837706aa 0x23e41c8838d06f2 0xf642d784e105ba 0x1a243b5829d000e)))))) (q (q (q (q (q (w 0x94c29588a4802b 0x3743ed848f0936 0x147440687ff0dae 0x19e5d68301069a) (w 0x3740df83d70199 0x19c40086d90036 0x2eb41c680190602 0x1a2400383d9002a)) (q (w 0x19e16e85af0ed6 0x16845cc83150035 0x2eb4083830100ce 0xf643b58689002a) (w 0x5600385af05ba 0x28645f980dd03a9 0x1a2404a851d1002 0x23e40cd803c80cf))) (q (q (w 0x23ac16940cd80ce 0x3340b6816f0202 0x1dac344834d053a 0x1c00a817307b2) (w 0x5624580079292 0x55604e896305a5 0x5b20afc51d0129 0x5cc0b7815582aa)) (q (w 0x6be00a83d8830f 0x2f9c2f0849b163d 0x14741a682dd06fa 0xe3400c80150986) (w 0x1dac34485af035e 0x228a0eac2dd000e 0x123c24d88a50a56 0x228446041d7869a)))) (q (q (q (w 0xd405381e10342 0x3741d086d7074e 0x75438e81d70fb6 0xb7428e838d0032) (w 0x6bc2d786890ed6 0xeb41c886448343 0x12040a641d581ea 0x7540df8bb510de)) (q (w 0x16bc16e838d0032 0x5360d0876b035e 0xbfc04585df02c9 0x12ec5118a2705f6) (w 0xaf4651806b0c42 0xd3437d8bfb0216 0xd42035c8110e92 0x6c0df806b01ba))) (q (q (w 0x53438f838d0032 0xb740d781a11056 0x16bc34480150ed6 0x19a035c949172a) (w 0xd2035c06b1292 0x2ba2045c1a313d2 0x620a6c1a702aa 0x6fa0aac2dd0362)) (q (w 0x55428e87a50036 0x22a404587db029a 0xe3430f873f1196 0x23e41ec832b18e6) (w 0xb7401e85af020e 0x54344806b0ed6 0x60c1e884be8037 0xe241ec846107fe))))) (q (q (q (q (w 0x130c0df41078b5e 0x147436b83011906 0x130c0bd414d87b2 0x41c1ec814d0db2) (w 0x16bc1c680190582 0x5400d88f905ba 0x1c3b5806b0d12 0x42c12d8398820f)) (q (w 0x1b64310805e829b 0x2e640a6851d1946 0x6fc3ed810b0912 0x41c1ec84c30116) (w 0x1c00a86890ed6 0x1e4a4806b0036 0x63c37c4015819a 0x5cc198401b8d66))) (q (q (w 0x252400a800700bf 0x561698170800f 0xe343758ab50031 0x18dc114406b82d2) (w 0x1ac11e838d0032 0x31bc15181330f5e 0x1c343df879305ba 0x230c5ed406b807a)) (q (w 0x7840108c4b05d2 0x5b421a809d05a6 0x5cc008806102de 0x1efc3c9829d00d6) (w 0x122c3d8803d0e1a 0xe3424a801880d7 0xb7420286c918de 0xf438687bf0f26)))) (q (q (q (w 0x1ee4292848b00d6 0x2a14184821480d7 0x19fc3cc40cd875a 0xe343748019019a) (w 0xc43cd82dd01ba 0x78453282a0820f 0x2bba085c3a7045e 0x42c25c83a1075a)) (q (w 0x64053825d0cae 0x26408386c7071a 0xb743cd8031186e 0x1e9c03580070026) (w 0x18c20a6c03d0e16 0x1b1c5868019053e 0x2a3c202838d02e6 0x1e9c385814d186e))) (q (q (w 0x1c035803d05ba 0x5a61a48226829b 0x2ac30586410b0d 0xa8c4a8887903c2) (w 0xb74391838d0032 0x2ae01e8b0b0b2e 0xdd430f88cb0b0d 0x6142cb80ab04e2)) (q (w 0xe3415180190316 0x1c544a887231616 0x1c035803d05ba 0x2a4c123853a8157) (w 0xb7415088790476 0xa0bdc0070026 0xe181829d0e7e 0x187c1ba827102f5))))))) (q (q (q (q (q (q (w 0x1ac04d83030006 0xaca0bdc0ab029a 0x60e30f837504e2 0xc0c00382dd0006) (w 0x2ac0a6806b031f 0xd2c60f88f08343 0x1bfc3c687f7008e 0x1bfa0d7c0dd019a)) (q (w 0x29c097810b0742 0x640d7823d0dba 0xb740bd81a1071a 0xa7403580070026) (w 0x892085c0ab029a 0x70c06b805b034a 0x5b403d82d30042 0x42c0b9801102de))) (q (q (w 0x8600382dd0156 0x1afc1ea87cf0c61 0x10b44fa851504ce 0x1ac585838d09c6) (w 0x2544010814d000e 0x2ae01e872305ba 0x1c0558173151d 0x245c61c40ab8042)) (q (w 0x26c181808b0006 0x5340c780aa81af 0x10b4603410b80d6 0x20e427186dd0032) (w 0x42c5478405071a 0x1ac00382dd01ae 0xcec0558021029a 0x2b32010c48b0042)))) (q (q (q (w 0x1fc2055c021007a 0xe3400c897f0b2e 0x250424582dd02c2 0x130c3f840d7905e) (w 0x20bc15180d68217 0x845bd8525124e 0x55206bc0210312 0x2d74465851508e2)) (q (w 0x138c1cc842d0c3e 0x2a3c20281a3079e 0xc0c5bd85250f42 0x35c055802100d6) (w 0x8601085bf000e 0x2f1202dc05b0529 0x7842b782e305f2 0x133412884ef0852))) (q (q (w 0x1b5a035c4f50026 0x2114050801908aa 0x28614e82dd16de 0xdd402e887d00a1) (w 0x173444f861f097a 0x31bc050860b0e7e 0x2dec0c586b3186e 0x148c2458009085a)) (q (w 0xb74003802101fe 0x78404e801480a3 0x60a02ec2e316de 0x144108805d0e7e) (w 0x30dc5bd8c6f0026 0xb7400380210916 0xdb4140821080a3 0x311c29c87f116ea))))) (q (q (q (q (w 0x6428a88f70b2e 0xc0436b845506ba 0x24216848b00a2 0x3fc09f8c370a46) (w 0x4c16e8c6f16f6 0xbba028c021000e 0x1e6c36380a705ce 0x182c61286ce80bb)) (q (w 0x6402e806b180e 0x7e4587851504ee 0xe7c17c831f0b2e 0x15bc4e68bc5085a) (w 0x77414281e10852 0x4c16e84cd09de 0x1ae003802109ea 0x1b5a028c0510916))) (q (q (w 0x118461d80190246 0x6542168aaf089a 0x31bc07f8c370a46 0x144010800705ba) (w 0x2940e540a18916 0x28427a8bef039a 0x1c00982dd00a2 0x148c07f40138042)) (q (w 0x860098021012a 0x5cc010858b0989 0x2a3c03540218026 0x1c010801302e6) (w 0xc0c5d640138916 0x30cc01e809b1616 0x8661b8c6f0026 0x2234171821f0179)))) (q (q (q (w 0x2eb430f8b0b0e7e 0x4c6198b7b1446 0x14661b829d18de 0x6404e842d0325) (w 0x30ec19482e9046e 0x4542f0873f0102 0x289c019861f0222 0x203414e834d05ba)) (q (w 0x15405740338e8a 0x6f405186170222 0xcd410f81e280d7 0x289c019861f0c22) (w 0x1d1441086b300d6 0xa741a68b7b101a 0x16a40ac80188067 0x1734304868b021a))) (q (q (w 0xcd430b86150c22 0xa7416e85070a16 0x59420f406b8a46 0x23142a2819d02a6) (w 0x17a400080170cd6 0xa5c0f285e30bca 0x17042e485f50c6a 0x88413e830c8003)) (q (w 0xb840004017869a 0x1543474001853a 0x15605680a904c2 0x15417488cf052d) (w 0x1ac00b85c10002 0x1d0440486d50d62 0xd345bd80330a46 0xc0417d82f9053a)))))) (q (q (q (q (q (w 0xeb461d400185fe 0x293c56a8167074e 0xc0436b80dd1872 0x62c02880011616) (w 0x30dc010800705ba 0x2dec0098c3318de 0x31741318c48802f 0x522019c007074e)) (q (w 0x185c07d85dd0112 0xaf44ad801d085a 0xb740b881010456 0x10c316401d8066) (w 0x7405d80b50416 0x1b5402d8c39091e 0x458580170a46 0x62c02882f90602))) (q (q (w 0x2dec61b834d0042 0xb74619813f18de 0x1b52000c013000e 0x66408d8b61034a) (w 0x62409f8c6f0a46 0x60038001012a 0x11344df847b08b1 0x184400c861f0d16)) (q (w 0x5e16e86b706aa 0xa4c187804303a5 0x30ec00b8b0b0116 0x30cc16e80210372) (w 0xa745bd8c6f0026 0xcec0038001186e 0x9c22140018002 0x8608782a0803b)))) (q (q (q (w 0x53a019c24502fd 0x61c1818947034a 0x14601587d68087 0x1f6202ac0010985) (w 0x38c003405b871e 0x266c166406b8026 0xbc408a8339043e 0xd3402a8c3b17ce)) (q (w 0x31bc61b80131866 0x2122040cb7b00d6 0x178c35b8a2305be 0x120465182f10c42) (w 0x148c02a8c3b10ba 0x30dc0098c330102 0x110a02ac06b18de 0x20625f8027041e))) (q (q (w 0x1b5c002846116ea 0x2045c540898412 0x148c36a800508c2 0x5c31582990112) (w 0x6e41048c3b022a 0xd345bd8055027e 0x31bc61b80131866 0x16000806b000e)) (q (w 0x8c591821303a5 0xd3419c810102e2 0x31bc61b80131866 0x130c16e8293043e) (w 0x31f200bc00116f6 0xbe418082710066 0x184430f8a23144e 0x1c0028b0b002e))))) (q (q (q (q (w 0x30dc0098c330002 0x4fa000c06b18de 0x40b9811b0106 0x1c16e8b7b0316) (w 0x161ff8ad28003 0xd5a00bc043000d 0x30c3d780190902 0x14941518133071a)) (q (w 0x1f043df870d0f62 0x4c16e87930f72 0xbaa019c03d0002 0x239c00c86c70d0e) (w 0x2641c681070aaa 0x286c3cd870b0a4a 0xb743d087a90f4e 0xcc01e80010026))) (q (q (w 0x1b7c05380be8087 0x3743298a671362 0xcdc18180030032 0x201c41e8725071a) (w 0xe34000400385ba 0xee421c806e80ab 0x18643ac85d1088a 0xd1c0dd82230aaa)) (q (w 0xb8c4ad83350072 0x1cfc30886690d1a 0x289430f86210166 0xd3414e803d1446) (w 0xc0c0d789468073 0x15400c803912a2 0x400982dd0006 0x10c14e8033007a)))) (q (q (q (w 0x250415187588007 0x14944938831105e 0x4c01980430006 0x69436440038002) (w 0x1c343d880690236 0x4c19882308067 0x612021c18902e6 0x1ae0c480698316)) (q (w 0x5b43038101006d 0x10c1a6806b002e 0x5cc0c480310066 0xf400382dd0006) (w 0x1b240d683a68007 0x1e9437580dd0742 0x1974329860d1152 0xe343d780190caa))) (q (q (w 0x1c343d882a30266 0xb743c987c10f7e 0xde01e80010026 0xe841d381e100b9) (w 0x1ba406e80550032 0x1e6c38580990586 0x4c16e87a91436 0x17601b803d0002)) (q (w 0x34c50680cd1255 0x4c40380010486 0x29a41cd816880df 0x187c0728a670be2) (w 0x182c39f85d5113e 0xc0c24986051182 0x2ae41d34081814e 0x2040f08089802a))))))))) (q (q (q (q (q (q (q (q (w 0xe3400c806f0dbe 0x201c41e87250546 0x4c29482dd0eaa 0xf4003800109c2) (w 0x1c4a037c05d006e 0x1c5415182350986 0x416e89510e46 0x1740378003007a)) (q (w 0x142414d4081806e 0x24bc2d683c902ee 0x20bc35c8bf90976 0xd3421a842f0866) (w 0x1884346861f0c22 0x2565118625113e 0x8d416184c30de1 0xf242fe4095812a))) (q (q (w 0x9f451340998a22 0x5940e086270b92 0x2a140e240a1869a 0x11c150827b075a) (w 0x2841db82bd04e2 0x20643a88bf90132 0xbfc4a085f91746 0x69404a830305f6)) (q (w 0x11e1a682dd01ba 0x1b3c00a8b1702e1 0xe4420f82ef013a 0x288c11a861f1196) (w 0x64023823d162a 0xdc02e806f071a 0x1c00980010006 0x1fa200ac08105ba)))) (q (q (q (w 0x37437987a50986 0x11c17586d0808f 0x288c30f88cb1152 0x6400a88dd100a) (w 0x1740378081071a 0xb740008003006e 0xa8c11a810a802b 0x1e84418882f1282)) (q (w 0x5429289270f72 0xe00080030026 0x87c4f481470449 0x1ec19c81e90386) (w 0x5bc309810105a6 0xd3400b860702da 0x10c03580310066 0xb7400181730312))) (q (q (w 0xe01e80070002 0x20c0698c911175 0x1c2c1c6808b0aaa 0x1e4c3d487a71436) (w 0xf4000801305ba 0x22c19b40158006 0x4c3e0883d0e4a 0x5e00a8003007a)) (q (w 0x1c8c386807101b1 0x1efc04582f28063 0x285400a80170062 0x401e80030026) (w 0x20e40414033800e 0xcc02a80190072 0xb7400a80170062 0x40018a15007a))))) (q (q (q (q (w 0x6aa00ac0070026 0xe340d38a4f09e2 0x4009870b0106 0x5e0038003007a) (w 0x6437082eb06f5 0x232c454838d0f4a 0x288c261861f0e26 0x2544391870d0e4a)) (q (w 0xf4000801305ba 0x5600b80150006 0x69c52784d10111 0x4c16e8083071a) (w 0x5e00380030002 0xf0c5ae4015802a 0x2f3c262842d04ce 0x232c1c68155034e))) (q (q (w 0x1c7441789410c3e 0xb7400a8525058a 0x4c0008003007a 0xffc38c4015800e) (w 0x1c00b870d032e 0x54001803d0002 0x276c200801a802f 0x14943dc871d08c6)) (q (w 0x540b98011002e 0x4c01e8003142a 0x293a001c0070002 0xc009801589ea) (w 0x1c52000c001000e 0x4384872300da 0x44d74003807a 0x4e0f98256800f)))) (q (q (q (w 0x852003c5af000e 0x5e1d68239153e 0x183a00dc1170511 0x440b98185007e) (w 0x5b2018c0010052 0x4537403385a6 0xaac00480ce806f 0x27412784208073)) (q (w 0x37406f86c502e2 0x1dfc1eb8a770dce 0x1e4411e8758807f 0x235401f8597019a) (w 0x1e3c1c681510f02 0xe401e87090722 0x400387790eee 0x11dc2d04039806e))) (q (q (w 0xaac01c84bf09c6 0x12201cc0370002 0x1e041518481011a 0x1e443c187770ef2) (w 0x1e041ca80010f1e 0x122c3bf879103b6 0x1e2401b80390986 0x1c00087790eee)) (q (w 0x9dc52880da806f 0x32406d40398232 0x2c2a01fc11904ee 0x25c5614043807a) (w 0xeac07388e4808f 0x111c00e842704be 0x25c0038047081a 0x2401b8157008f)))))) (q (q (q (q (q (w 0xe4a024c043000e 0xeb410a895f007e 0x1c02180490b42 0x16841d48037012e) (w 0x25c07940498092 0x14e42d984be80ab 0x9245c28aed084e 0x5c02a809f075e)) (q (w 0x12401b8007012e 0x25c00b85a080ab 0x156024803700aa 0x5c2d080470011) (w 0x12402a81f102ae 0x6a023c037000e 0x1c124800d004e 0x2cc403a8214801b))) (q (q (w 0x9e1f380588037 0x9c00e8209001d 0x9e26182af0562 0x130c157800d0fb2) (w 0x1c023804303e2 0xadc06d4043806e 0x5c41d586db003e 0x5c00d800d0082)) (q (w 0x10c0038097099e 0xe9a00bc037008e 0x2af200dca110406 0x4c00b401f899a) (w 0x117c0384013806e 0x14426384c50cc6 0x1c02f80030e1a 0xe01e801302e6)))) (q (q (q (w 0x6a00bc0710989 0x4400181f3099a 0x6e00080130052 0x6c02f819b0099) (w 0x7cc00f40378026 0xa4003801b006e 0x5a00dc0010026 0x122c0b98031142a)) (q (w 0x4c001801b007a 0xc0f98033000e 0x4009802902e6 0xc401382548007) (w 0xabc00680350336 0x6c00181f10986 0x1c00981730052 0x1e5bd80038002))) (q (q (w 0x3601e8acd0005 0x43c485250005 0x5e4a480028027 0x1b5a00dc9f10005) (w 0x30c18886f90d02 0x197c41880c50eb2 0x165c00d85250f42 0x1c0fb80030546)) (q (w 0x16fc1d68013001a 0x93c106401f8006 0x5c40cf809d0dae 0x18c2013c9e9023e) (w 0x47426586d7148e 0x120c37c8027038e 0xe340a8897f07ae 0x5c151800d03ee))))) (q (q (q (q (w 0x1fc400380130036 0x16fc0018525003e 0x7e00189270006 0x96443540278986) (w 0x8d432e827304ea 0x20c425c834d0ed2 0x20343d087f117ce 0xc15189f10002)) (q (w 0xce5308b848063 0xc24585250061 0x16fc013801f000e 0xa00fc003124e) (w 0x36441140279212 0x1c0018597079a 0x7c00b80270036 0x1b5c2518a36804f))) (q (q (w 0xe340a885250fe2 0x168420284e3085a 0xc00b801b004e 0x6e003801f001a) (w 0x1fc437c81671061 0x118c48489f10a4a 0x122c00b84c3142a 0x3400380030036)) (q (w 0xe00185bf003e 0x6e0b9874f0295 0x6c59689e9038d 0xa404181731826) (w 0x4006800302e6 0xe1d5813c8003 0x2af44e5824d0811 0x3627a8a29099a)))) (q (q (q (w 0x2abc20880090701 0x13d40068a4e8013 0x5c0008013000e 0x26dc2a780e0801b) (w 0x1c12682650852 0x5c0008013001a 0x23fc03885628003 0x361968000800f)) (q (w 0x2009c2a90001 0x4e4000401786be 0x7e09b80008037 0x2013c1350001) (w 0x4a400040298262 0xd609080008063 0x201bc3410001 0x494000403d825a))) (q (q (w 0x11e2cc80008087 0x2024c3430001 0x146c000404d8b3e 0x16619e800080ab) (w 0x202ec2190001 0xcfc000405f83ea 0x1b61b0800080d7 0x2037c91d0001)) (q (w 0x241c00040719272 0x360068ae680eb 0x203dc22d0001 0xe14000408195f2) (w 0x22e17a80008113 0x2046c1430001 0xa1c000409593a6 0x26639b8000812f))))))) (q (q (q (q (q (q (w 0x204fc0ef0001 0xa9400040a1843a 0x29615680008147 0x2054c2a70001) (w 0xae400040ab8256 0x2be15f8000815b 0x2059c0c70001 0x1cc000405380a6)) (q (w 0x12e025800080e7 0x205acc310001 0x18c00040bf8206 0x615a800080c7) (w 0x262061cba504bd 0x3ca062c31b03ce 0x9443c40c783e2 0x155412386ee8193))) (q (q (w 0x1bba066c09b1866 0x188434685a70a1a 0x334150827106ea 0x15542408c6f0606) (w 0x16bc04d8c3b1866 0x26e537804d008e 0x10c02440cd80aa 0x3240fe8878819f)) (q (w 0x200c02d40c9964a 0xf5c61c8bbf002e 0x11b41de81010212 0xf1c1d787531346) (w 0x82a02dcc3b0902 0x1545178bbf071e 0x21406740d38902 0x152067c38f0fb2)))) (q (q (q (w 0xd4a06bcc4700b6 0x33c00c80b107ae 0xd141ad8c3901ae 0x194c31388a906e6) (w 0x2bc0c580a30cba 0x9c461d8a6f00aa 0x1ec40187d881af 0x2c44d640d9871e)) (q (w 0xd6c61c80d90032 0x189c1de8373068a 0x16c32783af0ea6 0x29bc05183c70402) (w 0x16e1388c3b0902 0xdcc30f88a901a5 0x56c165828e81a7 0x176c1de81010092))) (q (q (w 0x2c41eb83af0ea6 0xd6c61c80cf0032 0x311c02d80d3068a 0x28c21680c904e2) (w 0x31bc53780550316 0x30ec6198481015e 0x2dcc05286c080b7 0x2efc22a838f036e)) (q (w 0xc0461c80d714b6 0x9c46238375076e 0x197432986270192 0x30cc637805b0caa) (w 0x1545858a6f1876 0x2bc0c580a3019a 0x4fc02680470b5e 0x16e2d7818b030a))))) (q (q (q (q (w 0x10c0e840c9818e 0x2b0416b40cd8062 0x22402f80410092 0x314046825f1662) (w 0x106008818503e2 0xac18582470541 0x761c1801c8057 0x314073803f16ea)) (q (w 0xeac01c40cf808e 0x31740898409062e 0x2b401cc047018a 0x7c406780d38fb2) (w 0x2cc44af849e819f 0x16c02385af03e2 0x3242d780cf009a 0x7c406940cf80b6))) (q (q (w 0xfc00e8b8a81a7 0x31429180d301ce 0x22aa00ec5af008e 0x1bc5d5403f87ae) (w 0xdbc1c0831d0406 0x120401f8655085a 0x30ec6198523177e 0x11c0f880cf003a)) (q (w 0x16c06480410b5e 0x2b200ec13f009a 0x15201fc05d017e 0x26c09f401d803a) (w 0x28c0ef8b308083 0x13402081730166 0x32020c055003a 0x32c0b8400d8156)))) (q (q (q (w 0x106063804080b7 0x28c0b880231661 0x13400e806f8166 0x26c01b82928137) (w 0xbb416b84788137 0x27c04b8ac10092 0x5c40238239007e 0x10402a81f11576)) (q (w 0xfe00e80b30136 0x2cc020c1f11661 0x13401f8029012f 0x12fa00ec01d0136) (w 0x16ba01fc42306fe 0x38a04dc04701c6 0x5cc060409f808e 0x140be40118022))) (q (q (w 0x24b2002c17300a2 0x2b4035808f007e 0xb3c07d403f878e 0x21400780790092) (w 0x146215840307e6 0xfc02880b90fb1 0x263a01fc0a3003a 0xb401f84750276)) (q (w 0x321c1c7836306ca 0x1342268387137e 0x8240c580a3015e 0xfe2d7809b003a) (w 0x1dba028c633097d 0x31bc027859b0602 0x118400c80b11876 0x13140d981451616)))))) (q (q (q (q (q (w 0xaac23081cd077a 0x134010827100a2 0x7404d818b0146 0x66c02a803f0b5e) (w 0x1ea010c01d0136 0x28c0378b31004a 0x86010804d0166 0x2b41e380e71661)) (q (w 0x3140f8805d00be 0x2d41cb40258042 0xe1c01c8c8706ca 0x9401581f1089a) (w 0x8402a801d0012 0x740048040804b 0x80a004c02100aa 0x11c012800912be))) (q (q (w 0x2601085af013e 0x760148027012d 0x16bc0598ac1149d 0x84004805b008e) (w 0x260108009003a 0x26bc19582410d11 0x57c004838d0032 0x11c1ec401d81ea)) (q (w 0x200459f863f0902 0xb040df86890482 0xe3400c89af0656 0x76004801d00ce) (w 0x115c4c1802f0fb5 0xf5c02383d90aaa 0x6fc344851d0606 0x26bc19588f90582)))) (q (q (q (w 0x241c68019009a 0x1c6200ec01d00ae 0xe4405640218022 0x154004801d004b) (w 0x1cfc5c688f8803b 0x17c418180190c3e 0x14140f080a9071a 0x5c20440278522)) (q (w 0x5e4025402b80da 0x1a24013802b0fb6 0xd1414889af0a0a 0x2400e80490116) (w 0x960128008803b 0x155459f82fd0649 0x1a241ec82410606 0xe3400c89af0656))) (q (q (w 0x19c43308a04804f 0x20341b382fd13c6 0x147418185550e8a 0xcac47c868907b2) (w 0x11c0138057135e 0x4c1e381ff03d6 0x13841c680250032 0x7402e82990012)) (q (w 0x841838878804f 0x9400983c703d6 0x74013805d0012 0xb040a0402180aa) (w 0xe3400c8299135e 0xa4428281e10012 0x8400e8009009a 0xdc200ec055099a))))) (q (q (q (q (w 0x13ac43c402197a2 0x812013c541004b 0x3f41ea402f8fea 0x24ac01789ad013a) (w 0xbe00c8a5f036a 0x12fc23480f101d9 0x15d4401802f0106 0xebc1e08383077a)) (q (w 0xe34016802704e2 0x1341238059140e 0xf1c0c5805f008e 0xe44056805d04d2) (w 0x2b40098009003a 0x2413483c70722 0x22016c05d003a 0xac62e402f871a))) (q (q (w 0x1d424482ba8057 0x1343e086eb0f5e 0xc0c05e80208073 0x1a62010c0b10072) (w 0x1e443bf86e716ae 0x8602680210ef2 0x1c9449e89310dc1 0xfe38689510e26)) (q (w 0xac01f80210151 0x1341a2802f0032 0x7413680470092 0x1e02020c02d0012) (w 0xdaa025c8d514f6 0x13e004826d0226 0x25343e080750ba1 0x181c39f866b0c3e)))) (q (q (q (w 0x62028c0b105d2 0x1e443bf80f70096 0x1c40f0827100a2 0x13c00981d118ba) (w 0x2413780190532 0x315403e404b8152 0x23d42c0871506b2 0xffc51985f106ea)) (q (w 0x19a435f86270cf6 0x1a7433b87110ce2 0x25443898725127a 0x1c0c38b87090e1a) (w 0x14a400484e10096 0x51c05480190532 0x1de405880388097 0x1cfc50482a08073))) (q (q (w 0x1dd4058830305ca 0xfa010c0210072 0x1c3439286e106b6 0xa64054804b0042) (w 0x104026802f0032 0x86016801d008e 0x74010800500d1 0x23b410d401d80aa)) (q (w 0x270c2f183d9037e 0x1f6c47c89af0043 0x7201fc047005b 0x9bc1934041806e) (w 0x2400f801b0097 0x12a00dc041003a 0x6401f80430062 0x740808009071a)))))))) (q (q (q (q (q (q (w 0x72200dc01b0082 0x7e00480430062 0x6c0238b6318b9 0x1c6200dc0090082) (w 0x74004826f003e 0x61200ec01b0082 0x740a38005800a 0x6e02a80410036)) (q (w 0x22c11f81ef1655 0x1f9200ec0090036 0x10f423484bf00fe 0x232c4268383077a) (w 0xdd430f8623075e 0x134002802704e2 0x27405b82f9060a 0x8c0e8828d01a2))) (q (q (w 0xf1c04484f10142 0x13344db84ef1422 0x7cc082805d00be 0x2400d801d008e) (w 0x154004801b14e2 0x29444387da800b 0x17a403288f9037e 0x190c06a80eb01d2)) (q (w 0xaac0498587010e 0x163c2c982d9085a 0xc8a00dc0190026 0xc8416880d50516) (w 0xf1c00980250036 0x1341c6805d04a2 0x6e2668009000a 0xb6c043857107d9)))) (q (q (q (w 0x6c056401d8026 0x36c23e89748037 0x7416d80d50ae2 0xeba00ec0910026) (w 0x354043815d02c6 0x4c048801d0642 0x8200ec059009a 0x863ed801f8212)) (q (w 0x13400c89af037e 0x7c47c402591f2 0x7e4d781bf0fb6 0x11c02f801d0049) (w 0x17412883c7015a 0xe3426682011422 0x6e004801b000a 0x329200ec3910011))) (q (q (w 0x5c0c884ad0ae2 0x183c5db81850122 0x14023819b0712 0x960b980130012) (w 0xf1c00e80ad0036 0x2400284cd04a2 0x18ba00dc03700ba 0x22c1488001040e)) (q (w 0x163a000c0090036 0x12439082c709d6 0x317404582910056 0x60449a8414803b) (w 0x812013c34505aa 0x105421682ab0042 0xe401380490596 0x64257892b11f2))))) (q (q (q (q (w 0x73457a40218ae2 0xe0c2b883690042 0x9c462e801d0006 0xfd400081d100e2) (w 0x240028047071a 0x56a000c04d0036 0xac150824b0c66 0x12403b84cd0522)) (q (w 0x1334148800f0056 0x2c026801b0012 0x7c00c40038002 0xc023800b805e) (w 0x5c0054003809a 0x400180130092 0x6026801b008e 0x10c01881a90129))) (q (q (w 0xb400c40038002 0x11c0268003071a 0x600081010012 0x612001c08d0185) (w 0x400280030336 0xe004801b04de 0x2edc0c2804500c5 0x940cd871904aa)) (q (w 0x4001800502e6 0x2e004801b04de 0x3343078b9702e9 0x40b980030016) (w 0x24002801b04de 0x14023801500aa 0xc5c10b40018012 0x1400081f30132)))) (q (q (q (w 0x14c02a40018012 0x4004805d0007 0x5c41038080800b 0x400280b300e6) (w 0xa002c0550012 0x4004800503b2 0x17413781ce800b 0x401e80290012)) (q (w 0x400480050006 0x1cc02e8a708007 0x2400180010166 0xe4a4800180aa) (w 0x45bd8047002a 0x41c68b7a800b 0x27b4164863a8013 0xffc1f886d7185a))) (q (q (w 0x115c49386f9142a 0x1343f883d7031a 0x1f7c02388310aaa 0x245bd882f0f72) (w 0x400285250006 0x2002c001159a 0x5d2005c0050312 0x2c093819b0022)) (q (w 0x1c569400f800a 0x8cc4c2400782ea 0x1c9418987230d7e 0x5f458189ed0076) (w 0x1341d283ff0e26 0x5cc386800b000e 0x16007800500c2 0x1fc2003c1dd0001)))))) (q (w 0x10d40b0897f009a 0x1e240038941105e 0x642668b7b124e 0x429280030012) (w 0x17 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,240),(2,1294451),(3,1121528813870399670),(4,215),(5,123157517066272),(6,1008893738108370977),(12,14362787926),(20,10671579275),(25,1540318493063970903),(26,10671595675),(30,10671579283),(35,253),(38,219),(42,114),(113,138555110072550),(124,11806208971389616201745),(165,123155772538913),(198,37783396492990288990232608),(238,9187564043226314096687),(246,797231703320035375),(248,1499271),(253,72846304000421596683501674),(274,123155772473377),(294,136905372786861),(302,1042382087327481035551121268758),(309,123705729687699),(379,1105967),(465,136905372786864),(614,1859699),(767,118209782210714),(815,80273610948714),(1125,3383639),(1171,15033172015),(1188,1966127),(1215,34760196396652087829258272),(1220,123705729695889),(1243,1085494518957400233),(1329,10738720907),(1371,87421443252359),(1373,100615985512595),(1387,124528251295933721028591641),(1421,1008889886528970839),(1469,1884207),(1523,1135026959979126877),(1546,80273610948655),(1558,963853891262038105),(1579,10671570977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2532761 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x63421681fb1635 0x11c5f3883112fe 0x249c02687df0fe2 0x1400585ff16f6) (w 0x2e00085250006 0x197a007c02302e1 0xbdc002803d0052 0x2e00085250016)) (q (w 0x8940a58ab70019 0x140058c57006a 0x188c616825c8017 0x77405380f9105e) (w 0x1ee436b86b30f12 0x64292894916f6 0x262426680010012 0x12004c0050016))) (q (q (w 0x26dc0f6400d8bfe 0x25245bd83a3049a 0x2c4c484cd0002 0x232c0194011800a) (w 0x20bc32f8c2d15ae 0x25243dc86d70fbe 0x340088abb0a4a 0x3c00280010012)) (q (w 0x298c60a4009800a 0x9ac0d3816b0176 0x2c00280010012 0x2dea004c00518ae) (w 0x13340018001000e 0x1c0f88c14800f 0x2401e80290002 0xe440714007800a)))) (q (w 0xa40008003182a 0x11c0028009007a 0x55000e 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  intro h55 h59 h61 h71 h95 h96 h97 h103 h104 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u101 := (R (R (R (R u103 (R Z2008 u71 71) 103) u104 104) u111 111) u119 119)
  have u99 := (R (R (R (R u103 (R Z2009 u71 71) 103) u104 104) u111 111) u119 119)
  have u35 := (R u99 Z1746 99)
  have u37 := (R u101 Z1852 101)
  have good : Claims4 f s2532761 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4137,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z971 18),(R u98 Z2145 98),Z3559⟩,⟨(R u65 Z449 65),Z1199,Z2332,Z3861⟩,⟨Z618,Z1400,Z2696,Z3960⟩,⟨Z784,(R u98 Z1737 98),(R (R Z3093 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4153 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,(R (R (R Z2196 u35 35) u47 47) u59 59),Z3615⟩,⟨Z518,Z1260,Z2368,Z3900⟩,⟨Z647,Z1440,(R u63 (R u55 Z2815 55) 63),Z3978⟩,⟨Z805,(R u99 (R u98 Z1828 98) 99),(R u125 (R Z3175 u117 117) 125),(R Z4060 u117 117)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u82 Z1103 82),Z2242,Z3722⟩,⟨Z546,(R u18 Z1297 18),(R (R Z2483 u104 104) u111 111),Z3921⟩,⟨Z669,(R u125 Z1493 125),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4005⟩,⟨(R u18 (R u1 Z840 1) 18),(R u101 (R u98 Z1938 98) 101),Z3323,(R Z4078 u96 96)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R u55 Z1145 55),Z2268,Z3774⟩,⟨Z587,Z1349,Z2594,Z3940⟩,⟨(R (R Z747 u31 31) u47 47),Z1534,Z2990,Z4023⟩,⟨Z917,Z2093,Z3460,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z982 18),(R u98 Z2154 98),Z3575⟩,⟨Z459,Z1212,Z2339,Z3868⟩,⟨Z622,Z1406,(R u55 Z2704 55),Z3964⟩,⟨Z788,(R u103 (R u99 Z1778 99) 103),Z3112,(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z172,Z4157,Z172,Z172⟩,Z1051,(R u99 Z2211 99),Z3620⟩,⟨Z524,Z1267,Z2374,Z3907⟩,⟨Z652,(R Z1445 u96 96),Z2859,Z3982⟩,⟨Z812,(R u103 (R u101 Z1880 101) 103),(R (R Z3199 u61 61) u64 64),Z4064⟩⟩,⟨⟨Z281,(R u82 Z1113 82),Z2253,Z3735⟩,⟨Z554,(R u82 Z1319 82),Z2488,(R Z3925 u96 96)⟩,⟨Z694,Z1502,(R (R Z2934 u59 59) u61 61),Z4009⟩,⟨(R u82 (R u65 Z866 65) 82),Z2026,Z3328,Z4091⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1178 u71 71) u119 119),Z2273,Z3833⟩,⟨Z598,(R (R Z1367 u31 31) u59 59),(R u99 Z2623 99),Z3945⟩,⟨(R (R Z772 u71 71) u111 111),(R Z1547 u96 96),Z2995,Z4027⟩,⟨Z949,Z2103,Z3467,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4145,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z998 82),(R u98 Z2161 98),Z3589⟩,⟨Z491,Z1224,Z2356,Z3876⟩,⟨Z632,Z1413,Z2761,Z3970⟩,⟨Z792,(R u103 (R u99 Z1791 99) 103),(R (R Z3120 u123 123) u128 128),Z4049⟩⟩,⟨⟨⟨Z194,(R Z4161 u117 117),Z194,Z194⟩,Z1076,Z2227,Z3641⟩,⟨Z531,Z1277,Z2379,Z3912⟩,⟨Z658,Z1455,(R u55 Z2866 55),(R Z3987 u96 96)⟩,⟨Z821,Z1905,(R u125 Z3209 125),(R Z4070 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1120 82),Z2257,Z3756⟩,⟨Z558,(R u82 Z1328 82),(R (R Z2539 u97 97) u117 117),Z3931⟩,⟨Z706,Z1509,(R Z2962 u123 123),Z4013⟩,⟨(R u82 Z903 82),Z2064,Z3341,Z4099⟩⟩,⟨⟨(R u1 Z426 1),Z1182,(R (R (R Z2300 u37 37) u47 47) u61 61),Z3841⟩,⟨Z610,(R (R Z1389 u95 95) u123 123),Z2647,Z3951⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z3007,Z4031⟩,⟨Z960,(R Z2114 u97 97),Z3491,(R Z4128 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R (R (R Z2191 u35 35) u47 47) u59 59),Z3596⟩,⟨Z504,Z1235,Z2362,Z3895⟩,⟨Z638,Z1428,Z2795,Z3974⟩,⟨Z796,(R u34 Z1811 34),(R u127 (R u125 Z3154 125) 127),Z4055⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4165,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z2231,Z3706⟩,⟨Z542,Z1287,(R (R Z2458 u47 47) u64 64),Z3916⟩,⟨Z664,(R (R Z1471 u31 31) u61 61),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3997⟩,⟨(R Z829 u96 96),(R u34 Z1922 34),(R Z3229 u128 128),(R (R Z4074 u96 96) u117 117)⟩⟩,⟨⟨Z308,(R u55 Z1133 55),Z2262,Z3762⟩,⟨Z563,(R u82 Z1334 82),(R u98 (R u82 Z2577 82) 98),Z3936⟩,⟨Z721,Z1515,Z2969,Z4017⟩,⟨(R u82 Z910 82),Z2077,Z3445,Z4116⟩⟩,⟨⟨(R u65 Z441 65),Z1191,(R u125 (R u101 Z2322 101) 125),Z3854⟩,⟨Z614,Z1394,Z2680,(R Z3956 u117 117)⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),Z3016,(R Z4035 u96 96)⟩,⟨Z964,(R u34 Z2122 34),Z3498,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4138,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u98 Z2148 98),Z3560⟩,⟨(R u65 Z450 65),Z1200,Z2333,Z3863⟩,⟨Z619,Z1401,Z2697,Z3961⟩,⟨Z785,(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4154,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,Z1038,(R u99 Z2198 99),Z3616⟩,⟨Z519,Z1262,Z2369,Z3901⟩,⟨Z648,(R Z1441 u96 96),(R u63 (R u55 Z2817 55) 63),Z3979⟩,⟨Z807,(R u99 (R u98 Z1829 98) 99),Z3177,Z4061⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R u82 Z1107 82),Z2247,Z3724⟩,⟨Z548,(R u18 Z1302 18),(R (R Z2484 u111 111) u128 128),Z3922⟩,⟨Z670,(R Z1494 u95 95),Z2912,Z4006⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),Z3324,Z4081⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z1156,Z2269,Z3794⟩,⟨Z588,(R (R Z1363 u31 31) u59 59),(R u55 Z2595 55),Z3942⟩,⟨(R (R Z748 u31 31) u47 47),Z1536,Z2991,Z4024⟩,⟨Z935,Z2094,Z3462,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R u98 Z2157 98),Z3578⟩,⟨(R Z483 u2 2),Z1214,Z2341,Z3873⟩,⟨Z628,Z1407,(R u55 Z2713 55),Z3965⟩,⟨Z789,(R u103 (R u99 Z1779 99) 103),Z3113,Z4046⟩⟩,⟨⟨⟨Z185,(R Z4158 u117 117),Z185,Z185⟩,Z1052,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z528,Z1271,Z2375,Z3908⟩,⟨Z653,(R Z1446 u96 96),(R u55 Z2862 55),Z3984⟩,⟨Z814,(R u103 (R u101 Z1882 101) 103),(R (R Z3200 u61 61) u64 64),(R Z4065 u96 96)⟩⟩,⟨⟨Z287,(R u82 Z1114 82),Z2254,Z3737⟩,⟨Z555,(R u82 Z1322 82),Z2499,Z3926⟩,⟨Z695,Z1503,(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨(R u18 (R Z900 u2 2) 18),Z2029,Z3333,(R Z4093 u117 117)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2276,Z3835⟩,⟨Z600,Z1370,(R u99 Z2630 99),(R Z3946 u96 96)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1548 u96 96),Z3001,Z4028⟩,⟨Z950,Z2106,Z3471,Z4125⟩⟩⟩,⟨⟨⟨⟨Z88,Z4146,Z88,Z88⟩,(R u82 Z999 82),(R u98 Z2163 98),Z3591⟩,⟨Z492,Z1227,Z2357,Z3878⟩,⟨Z633,Z1420,Z2762,Z3971⟩,⟨Z793,(R u99 (R Z1796 u97 97) 99),(R (R Z3122 u123 123) u128 128),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4162,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),Z2228,Z3690⟩,⟨Z532,Z1283,Z2380,(R Z3913 u117 117)⟩,⟨Z659,Z1464,(R u55 Z2869 55),(R Z3988 u96 96)⟩,⟨(R Z824 u96 96),(R u34 Z1916 34),(R u125 Z3211 125),(R Z4071 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1121 82),Z2258,Z3758⟩,⟨Z560,(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨Z718,Z1510,Z2965,Z4014⟩,⟨(R u82 Z906 82),Z2065,Z3417,Z4101⟩⟩,⟨⟨(R u65 Z434 65),Z1184,(R (R (R Z2302 u37 37) u47 47) u61 61),Z3842⟩,⟨Z611,(R (R Z1390 u95 95) u123 123),Z2670,Z3952⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),Z3010,Z4032⟩,⟨Z961,(R Z2115 u97 97),Z3493,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1009 82),(R (R Z2192 u35 35) u47 47),Z3601⟩,⟨(R Z510 u66 66),Z1236,Z2364,Z3896⟩,⟨Z643,Z1429,(R Z2804 u117 117),Z3975⟩,⟨Z797,(R u34 Z1812 34),(R u127 (R u125 Z3162 125) 127),Z4056⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2232,Z3716⟩,⟨Z543,Z1288,(R (R Z2459 u47 47) u64 64),Z3917⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),(R (R Z2907 u119 119) u128 128),Z3998⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1924 34),Z3317,(R Z4075 u96 96)⟩⟩,⟨⟨Z353,Z1135,Z2265,Z3763⟩,⟨Z564,Z1337,(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨Z722,Z1516,Z2971,Z4018⟩,⟨(R u82 Z912 82),Z2086,Z3451,Z4117⟩⟩,⟨⟨(R u65 Z443 65),Z1192,Z2329,Z3858⟩,⟨Z615,Z1395,Z2682,Z3957⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),Z3017,Z4036⟩,⟨Z966,(R u34 Z2125 34),Z3505,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),(R u98 Z2151 98),Z3572⟩,⟨(R u65 Z452 65),Z1202,Z2335,Z3864⟩,⟨Z620,Z1403,Z2699,Z3962⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3096 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4155,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1043,Z2200,Z3618⟩,⟨Z521,Z1264,Z2370,Z3902⟩,⟨Z650,(R Z1442 u96 96),(R u63 (R u55 Z2821 55) 63),Z3980⟩,⟨Z808,(R u98 Z1839 98),Z3196,Z4062⟩⟩,⟨⟨Z275,(R u82 Z1108 82),Z2250,Z3730⟩,⟨Z550,(R u18 Z1305 18),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3923⟩,⟨Z671,Z1500,Z2922,(R Z4007 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),Z3325,Z4083⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z1176 u71 71) u95 95),Z2270,Z3799⟩,⟨Z590,(R (R Z1364 u31 31) u59 59),(R u55 Z2601 55),Z3943⟩,⟨(R (R Z749 u31 31) u47 47),Z1545,Z2992,Z4025⟩,⟨Z940,Z2097,Z3463,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4143 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u98 Z2158 98),Z3579⟩,⟨Z486,Z1215,Z2343,Z3874⟩,⟨Z630,Z1411,Z2753,(R Z3966 u96 96)⟩,⟨Z790,(R u103 (R u99 Z1789 99) 103),(R (R Z3118 u123 123) u128 128),Z4047⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4159 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,Z2223,Z3633⟩,⟨Z529,Z1273,Z2376,Z3909⟩,⟨Z656,Z1447,(R u55 Z2863 55),Z3985⟩,⟨Z816,(R u103 (R u101 Z1893 101) 103),(R (R Z3201 u61 61) u64 64),(R Z4068 u96 96)⟩⟩,⟨⟨Z288,(R u82 Z1115 82),Z2255,Z3739⟩,⟨Z556,(R u82 Z1323 82),Z2511,Z3929⟩,⟨Z702,Z1504,(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨(R u82 Z901 82),Z2031,Z3337,Z4095⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z2297 u37 37) u47 47) u61 61),Z3837⟩,⟨Z604,Z1375,(R u99 Z2636 99),Z3947⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1617,Z3003,(R Z4029 u117 117)⟩,⟨Z951,(R Z2111 u97 97),Z3488,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4147,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),Z2166,Z3593⟩,⟨Z497,(R Z1229 u96 96),Z2358,Z3879⟩,⟨Z634,Z1423,Z2793,Z3972⟩,⟨Z794,Z1799,(R u127 (R u125 Z3151 125) 127),Z4051⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4163,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),Z2229,Z3697⟩,⟨Z539,Z1285,Z2435,Z3914⟩,⟨Z660,(R (R Z1469 u31 31) u61 61),Z2872,Z3995⟩,⟨(R Z827 u96 96),(R u34 Z1917 34),(R u125 Z3212 125),(R Z4072 u96 96)⟩⟩,⟨⟨Z302,Z1126,Z2259,Z3759⟩,⟨Z561,(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z719,Z1513,Z2966,Z4015⟩,⟨(R u82 Z907 82),Z2070,Z3437,Z4114⟩⟩,⟨⟨(R u65 Z437 65),Z1187,Z2309,Z3848⟩,⟨Z612,(R (R Z1392 u95 95) u123 123),Z2678,Z3954⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),Z3012,Z4033⟩,⟨Z962,(R Z2116 u97 97),Z3495,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1011 82),(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z512,Z1248,Z2365,Z3897⟩,⟨Z645,Z1430,(R u63 (R u55 Z2808 55) 63),(R Z3976 u117 117)⟩,⟨Z798,(R u34 Z1813 34),(R u127 (R u125 Z3163 125) 127),Z4057⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4167,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u18 Z1094 18),Z2233,Z3718⟩,⟨Z544,(R u18 Z1290 18),(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨Z667,(R u125 Z1482 125),(R (R Z2908 u104 104) u119 119),Z4000⟩,⟨(R u18 (R u1 Z836 1) 18),(R u101 (R u98 Z1936 98) 101),Z3318,(R Z4076 u96 96)⟩⟩,⟨⟨Z363,(R u55 Z1136 55),Z2266,Z3764⟩,⟨Z565,Z1341,(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨Z723,Z1526,Z2978,(R Z4019 u96 96)⟩,⟨(R u82 Z914 82),Z2088,Z3456,Z4118⟩⟩,⟨⟨(R u65 Z446 65),Z1196,Z2330,Z3859⟩,⟨Z616,Z1398,Z2690,Z3958⟩,⟨Z782,(R u98 Z1735 98),Z3071,Z4039⟩,⟨Z967,(R u34 Z2132 34),Z3521,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z981 18),(R u98 Z2152 98),Z3574⟩,⟨Z455,Z1211,Z2337,Z3866⟩,⟨Z621,Z1404,(R u55 Z2701 55),Z3963⟩,⟨Z787,(R u103 (R u99 Z1777 99) 103),Z3111,Z4044⟩⟩,⟨⟨⟨Z146,Z4156,Z146,Z146⟩,Z1046,(R u99 Z2205 99),Z3619⟩,⟨Z522,Z1265,Z2371,(R Z3903 u96 96)⟩,⟨Z651,(R Z1443 u96 96),(R u63 (R u55 Z2824 55) 63),Z3981⟩,⟨Z810,(R u98 Z1840 98),(R (R Z3198 u61 61) u64 64),Z4063⟩⟩,⟨⟨Z276,(R u82 Z1109 82),Z2252,Z3733⟩,⟨Z551,(R u82 Z1316 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3924⟩,⟨Z690,Z1501,(R (R Z2933 u59 59) u61 61),(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),Z3327,Z4085⟩⟩,⟨⟨Z406,(R (R Z1177 u95 95) u119 119),Z2271,Z3823⟩,⟨Z597,(R (R Z1366 u31 31) u59 59),(R u55 Z2607 55),Z3944⟩,⟨(R (R Z771 u71 71) u95 95),Z1546,Z2994,Z4026⟩,⟨Z948,Z2100,Z3465,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u98 Z2160 98),Z3582⟩,⟨Z488,Z1218,Z2345,Z3875⟩,⟨Z631,Z1412,Z2755,Z3967⟩,⟨Z791,(R u103 (R u99 Z1790 99) 103),(R (R Z3119 u123 123) u128 128),Z4048⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4160 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1074 u117 117),Z2224,Z3639⟩,⟨Z530,Z1274,Z2378,Z3911⟩,⟨Z657,Z1453,(R u55 Z2865 55),Z3986⟩,⟨Z818,(R (R u101 (R Z1903 u97 97) 101) u117 117),(R u125 Z3208 125),(R Z4069 u96 96)⟩⟩,⟨⟨Z293,(R u82 Z1119 82),Z2256,Z3741⟩,⟨Z557,(R u82 Z1325 82),(R (R Z2537 u97 97) u117 117),Z3930⟩,⟨Z704,Z1507,(R u125 Z2943 125),Z4012⟩,⟨(R u82 Z902 82),(R Z2032 u39 39),Z3339,Z4097⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3840⟩,⟨Z607,Z1381,(R (R Z2642 u119 119) u123 123),Z3950⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z3004,Z4030⟩,⟨Z952,(R Z2112 u97 97),Z3489,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),Z2170,Z3595⟩,⟨Z498,(R Z1234 u96 96),Z2359,Z3881⟩,⟨Z637,Z1424,Z2794,Z3973⟩,⟨Z795,(R u34 Z1810 34),(R u127 (R u125 Z3153 125) 127),Z4054⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4164,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z2230,Z3703⟩,⟨Z541,Z1286,Z2446,Z3915⟩,⟨Z663,(R (R Z1470 u31 31) u61 61),Z2898,Z3996⟩,⟨(R Z828 u96 96),(R u34 Z1918 34),Z3220,(R Z4073 u96 96)⟩⟩,⟨⟨Z305,Z1129,Z2261,Z3760⟩,⟨Z562,(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),(R Z3935 u117 117)⟩,⟨Z720,Z1514,Z2968,Z4016⟩,⟨(R u82 Z909 82),Z2076,Z3439,Z4115⟩⟩,⟨⟨(R u65 Z440 65),Z1190,(R u125 (R u101 Z2310 101) 125),Z3849⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),Z2679,Z3955⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),Z3015,Z4034⟩,⟨Z963,(R u34 Z2119 34),Z3496,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4152,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,Z1023,(R (R (R Z2195 u35 35) u47 47) u59 59),Z3614⟩,⟨Z513,Z1259,Z2367,Z3899⟩,⟨Z646,Z1436,(R u63 (R u55 Z2811 55) 63),Z3977⟩,⟨Z804,(R u99 (R u98 Z1827 98) 99),(R u127 (R u125 Z3166 125) 127),Z4059⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1095 18),Z2240,Z3719⟩,⟨Z545,(R u18 Z1293 18),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3919⟩,⟨Z668,(R u125 Z1491 125),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4004⟩,⟨(R u18 (R u1 Z838 1) 18),(R u101 (R u98 Z1937 98) 101),Z3321,(R Z4077 u96 96)⟩⟩,⟨⟨Z372,(R u55 Z1139 55),Z2267,Z3765⟩,⟨Z581,Z1344,(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨Z724,Z1532,Z2989,Z4020⟩,⟨(R u82 (R Z916 u66 66) 82),Z2089,Z3458,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z447 65),Z1197,Z2331,Z3860⟩,⟨Z617,Z1399,Z2691,Z3959⟩,⟨Z783,(R u98 Z1736 98),(R (R Z3092 u59 59) u64 64),Z4040⟩,⟨Z970,(R u34 Z2137 34),Z3553,(R Z4136 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
