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
private def s2532761 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14631067738) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 58829979623499) (lf 68727597867123)) (node (node (lf 792721505079361672) (lf 868416) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719399) (lf 14564368595) (lf 3244303)) (node (node (lf 7896026205551489900690) (lf 136355683172466) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12685090997) (lf 121510733439131) (lf 3490135)) (node (lf 1288047087694561294) (lf 68723839311931) (lf 127008828350631) (lf 85772107743256))) (node (node (node (lf 4764917767) (lf 102266258800686) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 14832738445) (lf 9298276040562678857908)) (node (node (lf 12013756563) (lf 14362124374) (lf 12013756563) (lf 12013756563)) (lf 62125695688721) (lf 1540278906820018198) (lf 3227941)) (node (lf 7969822190145161576596) (lf 101717107859607) (lf 68725987057741) (lf 3309923)) (node (lf 53328528793617) (lf 1135011022429913260) (lf 136905372803273) (lf 136349643374616))) (node (node (node (lf 2885787659) (lf 12214362166) (lf 2885787659) (lf 2885787659)) (lf 1400875) (lf 16175079625) (lf 2072819)) (node (node (lf 954862087250813074) (lf 15033213024) (lf 954862087250813074) (lf 954862087250813074)) (lf 1080961228892078224) (lf 66526426882073) (lf 3211577)) (node (lf 87421711769739) (lf 35737953443865) (lf 139103053652125) (lf 3424633)) (node (lf 88521357598865) (lf 1745097) (lf 68726792478765) (lf 133051376877596))) (node (node (node (lf 95118293049483) (lf 123157785346106) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 133605361361107) (lf 16980484317)) (node (node (lf 118207768879251) (lf 16643981413) (lf 118207768879251) (lf 118207768879251)) (lf 8929061901273753084066) (lf 136903762026649) (lf 3227973)) (node (lf 8043618172539944263818) (lf 33539064487963) (lf 133056209641634) (lf 10939924496)) (node (lf 1368227) (lf 1035945575462789254) (lf 62129722695729) (lf 10604068894)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 13758980235) (lf 112434676557187076642734132)) (node (node (lf 5570207763) (lf 16912449600) (lf 5570207763) (lf 5570207763)) (lf 97318524510375) (lf 14832836821) (lf 3522841)) (node (lf 1253401) (lf 16443220149) (lf 14698504347) (lf 3391835)) (node (lf 10738720922) (lf 68723839311925) (lf 1044962122311188646) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 119858445107246) (lf 13355901063) (lf 13355901063)) (lf 3825606697) (lf 1843405) (lf 1693419988130136120)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 118761685926086) (lf 3162407)) (node (lf 1269787) (lf 101167352037526) (lf 123709890978005) (lf 3342701)) (node (lf 53328528777241) (lf 1441187618913452080) (lf 9150666052578913616040) (lf 95667980976156))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 90068884478223274941366282) (lf 1080987069563076752) (lf 1990843)) (node (node (lf 30238650343447) (lf 131956428636256) (lf 30238650343447) (lf 30238650343447)) (lf 63225878470707) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 120407060603027) (lf 101717107974297) (lf 9298154428528259072156) (lf 3187075)) (node (lf 123705863938201) (lf 125358554317000) (lf 132507057627309) (lf 10940039198))) (node (node (node (lf 918828891648401546) (lf 12483117114) (lf 918828891648401546) (lf 918828891648401546)) (lf 11611234445) (lf 120410953375891) (lf 3187075)) (node (node (lf 100615582834823) (lf 15435907174) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 136903761928345) (lf 3162439)) (node (lf 85837127663781805736280084) (lf 1414163272303001626) (lf 958565) (lf 9664200720)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 16175145137) (lf 138549069316126)))) (node (node (node (node (lf 89070240874630) (lf 16107462768) (lf 89070240874630) (lf 89070240874630)) (lf 100617059360903) (lf 7315497035) (lf 134706483601589)) (node (node (lf 5570256915) (lf 15435874371) (lf 5570256915) (lf 5570256915)) (lf 11812593834) (lf 14832803989) (lf 3359007)) (node (lf 101715631349911) (lf 31339772796951) (lf 53332555817037) (lf 3318163)) (node (lf 18144022470681) (lf 95509714830349899516968988) (lf 66527500754985) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 126455514972206) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 1974473) (lf 136905641107641)) (node (node (lf 99516071190675) (lf 123159932829786) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 1777753) (lf 3211569)) (node (lf 32437673615379) (lf 66524279136309) (lf 121510733389981) (lf 3424627)) (node (lf 35736342700049) (lf 11806208974138999439392) (lf 59930565173323) (lf 10469531676))) (node (node (node (lf 13624254603) (lf 131953610063926) (lf 13624254603) (lf 13624254603)) (lf 837765199746654370) (lf 63227757748243) (lf 68727329235005)) (node (node (lf 47830836371475) (lf 15435874405) (lf 47830836371475) (lf 47830836371475)) (lf 102816619602099) (lf 123709622509769) (lf 3375425)) (node (lf 102815008776339) (lf 136901614297241) (lf 193520556802080) (lf 3416479)) (node (lf 1008894837821505688) (lf 14430052551) (lf 925799) (lf 10603724830))) (node (node (node (lf 17043571204103) (lf 138550948364346) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 1089988771796639890) (lf 3285391)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 3825639445) (lf 1794139) (lf 3342667)) (node (lf 8117288054694580748428) (lf 12685107371) (lf 2007269) (lf 123154966773776)) (node (lf 1417385) (lf 15638012103) (lf 1666395641519816786) (lf 12215148598)))) (node (node (node (node (lf 1543626759) (lf 16644333688) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 13758980237) (lf 139104664330421)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 35737416622125) (lf 1540279456911474758) (lf 3522847)) (node (lf 119307817394313) (lf 1396146674501730326) (lf 68725718605901) (lf 3490145)) (node (lf 18144022437905) (lf 139100906021021) (lf 132506789404873) (lf 126454038577176))) (node (node (node (lf 900812294115631238) (lf 136351119769646) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 1974417) (lf 136905573990584)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 66526963769431) (lf 3408183)) (node (lf 50031738740763) (lf 66524279136297) (lf 139103322218701) (lf 3309941)) (node (lf 87045020344130017658339344) (lf 811075) (lf 7181262891) (lf 15369207836))) (node (node (node (lf 909820593553113227) (lf 12482773050) (lf 909820593553113227) (lf 909820593553113227)) (lf 3020251149) (lf 102158438020455122562727954) (lf 1711436585126035516)) (node (node (lf 47832447049751) (lf 16107044965) (lf 47832447049751) (lf 47832447049751)) (lf 102816619585683) (lf 119311441666201) (lf 3522881)) (node (lf 120409073901723) (lf 1116994424628740264) (lf 63229100089443) (lf 3383707)) (node (lf 319523) (lf 15503909063) (lf 843823) (lf 123155906297886))) (node (node (node (lf 11879456909) (lf 15033172032) (lf 11879456909) (lf 11879456909)) (lf 8707709976289488486540) (lf 6241820755) (lf 3449251)) (node (node (lf 118209782210711) (lf 16912449642) (lf 118209782210711) (lf 118209782210711)) (lf 12416622771) (lf 1558296054712582170) (lf 3342675)) (node (lf 8117414157133615890572) (lf 1548349) (lf 6913024071) (lf 131951059927056)) (node (lf 1876141) (lf 15638143177) (lf 16309313747) (lf 1335360))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033172003) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 58829979607051) (lf 68727329415253)) (node (node (lf 1204243) (lf 16107044928) (lf 1204243) (lf 1204243)) (lf 3288719375) (lf 14832804051) (lf 3178773)) (node (node (lf 7896026202252887867526) (lf 138554706460786) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12416622741) (lf 14832853195) (lf 3539287)) (node (lf 87971601793174) (lf 68723570860085) (lf 127558852821190) (lf 86871619387416))) (node (node (node (lf 10134560903) (lf 11677466670) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 15906480269) (lf 2039929)) (node (node (lf 14161240211) (lf 15369683030) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 119311441748119) (lf 3260709)) (node (lf 7969822186296669536392) (lf 100617327796375) (lf 53332555702301) (lf 3342691)) (node (lf 53330676293663) (lf 1135011022429913244) (lf 136905372803241) (lf 138548666662936))) (node (node (node (lf 2885804043) (lf 117659958689846) (lf 2885804043) (lf 2885804043)) (lf 58827831877675) (lf 15101141137) (lf 2072795)) (node (node (lf 954862087519248530) (lf 15369764960) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 66526963769429) (lf 3359035)) (node (lf 102815008792731) (lf 66524816023593) (lf 9298167940976811344076) (lf 3449251)) (node (lf 123705863954585) (lf 1876169) (lf 110016382146554406048989228) (lf 136349911810076))) (node (node (node (lf 95118293082253) (lf 12483076154) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 120410819158163) (lf 16980484285)) (node (node (lf 87421443301511) (lf 16644874360) (lf 87421443301511) (lf 87421443301511)) (lf 8929043885775664726162) (lf 136904298930377) (lf 3260741)) (node (lf 8043618171440365453450) (lf 33539064422427) (lf 827491) (lf 95667175669776)) (node (lf 1400995) (lf 1646665) (lf 16175177961) (lf 131951999451166)))) (node (node (node (node (lf 1204363) (lf 868387) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 14698504331) (lf 139104933028083)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 96768768688294) (lf 16443449557) (lf 3391773)) (node (lf 48932092846101) (lf 16443154581) (lf 990912328639266970) (lf 3490139)) (node (lf 10738720918) (lf 35738221912093) (lf 127558852591782) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (lf 3288670217) (lf 1974477) (lf 1693419987324829752)) (node (node (lf 10182981059645284720658) (lf 133055269191766) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62126769446929) (lf 118761685926038) (lf 3309863)) (node (lf 32437673631771) (lf 100617260679318) (lf 123709890977997) (lf 3285391)) (node (lf 35736342732817) (lf 1441187618913452064) (lf 7315742819) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 15369420854) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 1728595) (lf 1794235)) (node (node (lf 47830836387863) (lf 133055940280416) (lf 47830836387863) (lf 47830836387863)) (lf 92484965266054652776169490) (lf 123709622509781) (lf 3522875)) (node (lf 102814874558603) (lf 136901614297269) (lf 1843297) (lf 3219847)) (node (lf 123705863938193) (lf 1630279) (lf 1080994217999302828) (lf 95668115193886))) (node (node (node (lf 918828892453707914) (lf 131953878499386) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218155) (lf 133605092909203) (lf 3195139)) (node (node (lf 118207768879239) (lf 131956831289446) (lf 118207768879239) (lf 118207768879239)) (lf 3825639475) (lf 9150593986187843240136) (lf 3211591)) (node (lf 85837127663781805736280076) (lf 1414163272302936090) (lf 1876195) (lf 9664225296)) (node (lf 1384611) (lf 12101532535098123534344) (lf 132506990739632) (lf 11677319203)))) (node (node (node (node (lf 1105927) (lf 16241279011) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 7315628109) (lf 139104933028053)) (node (node (lf 5570453523) (lf 868419) (lf 5570453523) (lf 5570453523)) (lf 11812593830) (lf 16443416725) (lf 3408159)) (node (lf 119307817394327) (lf 31339772698647) (lf 68725987057755) (lf 3375457)) (node (lf 18144022470673) (lf 103916399665309) (lf 66527500509225) (lf 119856968712216))) (node (node (node (lf 92919001325703) (lf 11677810734) (lf 92919001325703) (lf 92919001325703)) (lf 12416524455) (lf 1646737) (lf 136904835801273)) (node (node (lf 117108257235091) (lf 15369715802) (lf 117108257235091) (lf 117108257235091)) (lf 97318524493969) (lf 53332287348821) (lf 3162419)) (node (lf 50029859659795) (lf 35737953558569) (lf 139103053766813) (lf 3506547)) (node (lf 53328528744465) (lf 581699) (lf 59930564976683) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 133053121708086) (lf 11476885643) (lf 11476885643)) (lf 837764100167843978) (lf 63228026183699) (lf 1711436585663037532)) (node (node (lf 47832446984211) (lf 15436914790) (lf 47832446984211) (lf 47832446984211)) (lf 100617462112403) (lf 136904298930391) (lf 3408193)) (node (lf 120407194820755) (lf 136901614280857) (lf 193520556769312) (lf 3441021)) (node (lf 1008894837821505680) (lf 15503794375) (lf 925743) (lf 10603749406))) (node (node (node (lf 25840603766799) (lf 548928) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 1089990970819895442) (lf 3293443)) (node (node (lf 118209782145171) (lf 16107044970) (lf 118209782145171) (lf 118209782145171)) (lf 7852204085) (lf 1558296054712647754) (lf 3162451)) (node (lf 8117414157133615939732) (lf 12550824107) (lf 1892455) (lf 15369109520)) (node (lf 1482921) (lf 1777865) (lf 1666395641519816754) (lf 12482723875)))) (node (node (node (node (lf 2617368583) (lf 16912449571) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 1810637) (lf 9298276040563618513076)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 12617969311018801217558) (lf 3244321)) (node (lf 119309428072601) (lf 1396146124410372118) (lf 68725718605853) (lf 3514795)) (node (lf 35736342749209) (lf 139100905971869) (lf 132506789404841) (lf 10201415704))) (node (node (node (lf 900812294652502150) (lf 138550143057966) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 16175079629) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 133055537627226) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 53332287348761) (lf 3424567)) (node (lf 50031738707987) (lf 66524279136281) (lf 123709890863261) (lf 3342709)) (node (lf 88521357631641) (lf 630857) (lf 1941613) (lf 126454307012636))) (node (node (node (lf 42333143965709) (lf 12482797626) (lf 42333143965709) (lf 42333143965709)) (lf 7315234859) (lf 120410953392339) (lf 14020088509751603462204)) (node (node (lf 47832446984199) (lf 16108003440) (lf 47832446984199) (lf 47832446984199)) (lf 133603213631667) (lf 136903762043033) (lf 3547567)) (node (lf 120409073868947) (lf 1116994424494424216) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 352291) (lf 14430036103) (lf 1974385) (lf 10604027934))) (node (node (node (lf 10805715081) (lf 827456) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 7852433491) (lf 3514795)) (node (node (lf 118209782145159) (lf 133057014022256) (lf 118209782145159) (lf 118209782145159)) (lf 12685058227) (lf 1558295504352788506) (lf 3359063)) (node (lf 1302559) (lf 35738222026805) (lf 6913024039) (lf 133050571571216)) (node (lf 1876149) (lf 14564270217) (lf 16309313715) (lf 1335363))))) (node (node (node (node (node (lf 1138823) (lf 15033720928) (lf 1138823) (lf 1138823)) (lf 88859811084653856798556166) (lf 12175328511995280900106) (lf 68727597867061)) (node (node (lf 1812111379) (lf 16241279040) (lf 1812111379) (lf 1812111379)) (lf 3154468879) (lf 16443416787) (lf 3277077)) (node (node (lf 7896026205551489900678) (lf 138555109113976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16443187381) (lf 14698569931) (lf 3293529)) (node (lf 87971601793174) (lf 68723570860077) (lf 127558852821158) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 11677491246) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 1663175) (lf 1693419988130267224)) (node (node (lf 14161436819) (lf 126458199326806) (lf 14161436819) (lf 14161436819)) (lf 62126769446957) (lf 119311441649815) (lf 3309861)) (node (lf 7969822190145161576584) (lf 101167352135846) (lf 68725987057693) (lf 3211625)) (node (lf 18143888220177) (lf 1135011022429847708) (lf 8855486620552901755048) (lf 86871887822876))) (node (node (node (lf 5033287691) (lf 119858981978166) (lf 5033287691) (lf 5033287691)) (lf 58827831894059) (lf 16174882961) (lf 2072763)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 32439284441139) (lf 66526963769417) (lf 3391803)) (node (lf 120407194837147) (lf 66524816023577) (lf 9298167940976811344028) (lf 3506553)) (node (lf 123705863954577) (lf 1745101) (lf 139104396091597) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 15369453626) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 133604958691475) (lf 1139544861982818492)) (node (node (lf 100615985504407) (lf 16912449637) (lf 100615985504407) (lf 100615985504407)) (lf 8929061900174174208146) (lf 123709622395033) (lf 3293509)) (node (lf 8043618172539877081226) (lf 32439015923739) (lf 860261) (lf 100065222246416)) (node (lf 1466531) (lf 7047028807) (lf 132507057856689) (lf 133051511095326)))) (node (node (node (node (lf 1335435) (lf 1335402) (lf 1335435) (lf 1335435)) (lf 100616656707719) (lf 119860459298954) (lf 136905641320661)) (node (node (lf 5570224147) (lf 14630469699) (lf 5570224147) (lf 5570224147)) (lf 96768768688294) (lf 14564368533) (lf 3490077)) (node (lf 84628054252200188107210772) (lf 9002857885867424759956) (lf 1810525) (lf 3539291)) (node (lf 10671571094) (lf 68723839311917) (lf 127008761233574) (lf 10201071640))) (node (node (node (lf 891803995751907463) (lf 11677769774) (lf 891803995751907463) (lf 891803995751907463)) (lf 7046832169) (lf 1679505) (lf 136905641238745)) (node (node (lf 10182981059645553156114) (lf 136353804124246) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 91882494582086001678942224) (lf 118761685827734) (lf 3244331)) (node (lf 50029859676187) (lf 1515577) (lf 139103322218715) (lf 3359091)) (node (lf 53328528777233) (lf 1441187618913386528) (lf 7315742795) (lf 102265050841116))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (lf 96218878664843) (lf 63228026200147) (lf 138554707230906)) (node (node (lf 47832447000599) (lf 136354475212896) (lf 47832447000599) (lf 47832447000599)) (lf 92487031301390908245950482) (lf 136903762043093) (lf 3244349)) (node (lf 120407060603019) (lf 101717107875993) (lf 193520556802136) (lf 3375485)) (node (lf 123705863905425) (lf 56630687899719) (lf 1135037413527748780) (lf 100066161770526))) (node (node (node (lf 918828892453732493) (lf 133053390143546) (lf 918828892453732493) (lf 918828892453732493)) (lf 12685025453) (lf 1089990970954121427) (lf 3227907)) (node (node (lf 118209782161559) (lf 133056342933606) (lf 118209782161559) (lf 118209782161559)) (lf 4094074931) (lf 8265118743802991411352) (lf 3342663)) (node (lf 121506572230805) (lf 1414162721943142426) (lf 1908965) (lf 117657408552976)) (node (lf 1417379) (lf 1646791) (lf 1990771) (lf 11678277678)))) (node (node (node (node (lf 1006706695) (lf 16241680498) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 1679563) (lf 139104933028021)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (lf 11745444006) (lf 9003002018649834406036) (lf 3440927)) (node (lf 119307280507017) (lf 1396146674501828646) (lf 53332555816989) (lf 3408225)) (node (lf 35736342749213) (lf 139100906021045) (lf 108807456308923179341512744) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 131953073193006) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 1974497) (lf 136905574121688)) (node (node (lf 99516339626131) (lf 126458467762266) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 48934106603545) (lf 3277107)) (node (lf 32437673615371) (lf 35737953558553) (lf 139103322218709) (lf 3539315)) (node (lf 53330676293657) (lf 614467) (lf 7181459531) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 102157552558725185994768402) (lf 1711436585663037500)) (node (node (lf 30238650327047) (lf 868453) (lf 30238650327047) (lf 30238650327047)) (lf 133602945179827) (lf 123709622509721) (lf 3440961)) (node (lf 102815008776331) (lf 136901614182553) (lf 123709823844512) (lf 3506557)) (node (lf 1008894837821472912) (lf 13490512007) (lf 876647) (lf 117658348077086))) (node (node (node (lf 9961448974183116652550) (lf 14362001472) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 15906349229) (lf 1089990970954113170) (lf 3326211)) (node (node (lf 100615985488007) (lf 16241279082) (lf 100615985488007) (lf 100615985488007)) (lf 4094074901) (lf 12765561280206010400794) (lf 3277139)) (node (lf 8117414157133615939724) (lf 12550758555) (lf 7047274595) (lf 126453501706256)) (node (lf 1876137) (lf 1908937) (lf 1666395641519685682) (lf 12483584058)))) (node (node (node (node (lf 4764852231) (lf 16912769148) (lf 4764852231) (lf 4764852231)) (lf 8486322021408760414342) (lf 1941709) (lf 9150688575524852891828)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 1540279456911474710) (lf 3178789)) (node (lf 6789122479188201341064) (lf 101717107957927) (lf 68725987057749) (lf 3539297)) (node (lf 53328528793625) (lf 139100905906333) (lf 136904835915977) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 102266795671606) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 15101173905) (lf 136904768684216)) (node (node (lf 117110136316053) (lf 136354072559706) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026328720) (lf 66526426882121) (lf 3506487)) (node (lf 50031738707979) (lf 35737953542169) (lf 139103322218653) (lf 3252619)) (node (lf 88521357631633) (lf 11953940565911115726914) (lf 68727060930667) (lf 10469851164))) (node (node (node (lf 86321394720907) (lf 117660227125306) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 133605092925651) (lf 16980549869)) (node (node (lf 87421443301523) (lf 16241279077) (lf 87421443301523) (lf 87421443301523)) (lf 133602945163411) (lf 136904298930389) (lf 3178821)) (node (lf 120409073868939) (lf 1531963) (lf 126459139874978) (lf 85771570872336)) (node (lf 417827) (lf 15503777927) (lf 7584194609) (lf 15369224222))) (node (node (node (lf 11879456905) (lf 1876032) (lf 11879456905) (lf 11879456905)) (lf 3288719403) (lf 5973385237) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 136355548954736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170901) (lf 121510733439179) (lf 3408215)) (node (lf 1288047087694594070) (lf 35738222026797) (lf 128108608643239) (lf 136349106503696)) (node (lf 1026919682631073954) (lf 15638012041) (lf 1099011914909499570) (lf 14362001443))))) (node (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 14698520779) (lf 112434528969722038816768052)) (node (node (lf 3422724115) (lf 16643981376) (lf 3422724115) (lf 3422724115)) (lf 3154436111) (lf 14295916693) (lf 3375385)) (node (lf 7896026205551422750854) (lf 12685058197) (lf 120410684874907) (lf 3359067)) (node (lf 87971601793174) (lf 68723570860061) (lf 1044962122311188646) (lf 95667712540696))) (node (node (node (lf 11208417415) (lf 117659421818926) (lf 11208417415) (lf 11208417415)) (lf 7046766631) (lf 1654982) (lf 1693419988130267192)) (node (node (lf 7748434236364146507923) (lf 14362165334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 118211661586583) (lf 3326245)) (node (lf 7969822190145161560200) (lf 101167352135830) (lf 105181121531399715324264476) (lf 3309929)) (node (lf 35736342732825) (lf 35738222010417) (lf 9150634525732254580904) (lf 10940022812))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 16175079569) (lf 1990875)) (node (node (lf 17044108140563) (lf 15033253984) (lf 17044108140563) (lf 17044108140563)) (lf 32439284424723) (lf 66526963769369) (lf 3440955)) (node (lf 102814874558611) (lf 94300641436780481642561560) (lf 9298167940976811278492) (lf 3539321)) (node (lf 88521223381137) (lf 1876181) (lf 139104396091565) (lf 10603487262))) (node (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (lf 12684992683) (lf 133605361377491) (lf 3162371)) (node (node (lf 118208171548823) (lf 16913309820) (lf 118208171548823) (lf 118208171548823)) (lf 8929061901273685835922) (lf 136904298930329) (lf 3342661)) (node (lf 1286173) (lf 1414163272303001642) (lf 893029) (lf 102264245534736)) (node (lf 1859747) (lf 7047159881) (lf 16175177905) (lf 136350046027806)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 6241755211) (lf 136905641320629)) (node (node (lf 3422773267) (lf 15033172035) (lf 3422773267) (lf 3422773267)) (lf 96768768688294) (lf 16443482325) (lf 3522845)) (node (lf 84628054252200188107210760) (lf 1499191) (lf 53332555817045) (lf 3244381)) (node (lf 1318945) (lf 68723839311901) (lf 1908841) (lf 10201096216))) (node (node (node (lf 40134926016521) (lf 15369355310) (lf 40134926016521) (lf 40134926016521)) (lf 7046897705) (lf 1843401) (lf 136905641238713)) (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 118211594469526) (lf 3326251)) (node (lf 50031738724379) (lf 35737953558581) (lf 121510733455517) (lf 3391859)) (node (lf 53330676293661) (lf 1441187618644951072) (lf 7315742763) (lf 10469507100))) (node (node (node (lf 11476770955) (lf 12214681654) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 63228026216531) (lf 2072701)) (node (node (lf 30238650327059) (lf 138553498501216) (lf 30238650327059) (lf 30238650327059)) (lf 92487031319405306755432466) (lf 119311441764505) (lf 3350935)) (node (lf 120409073885339) (lf 136901614297257) (lf 1585320401323098144) (lf 3391869)) (node (lf 725166411895472272) (lf 12027736542807803314182) (lf 925803) (lf 102265185058846))) (node (node (node (lf 17043571204107) (lf 136351925076026) (lf 17043571204107) (lf 17043571204107)) (lf 11879686285) (lf 981902380739747986) (lf 3260675)) (node (node (lf 100615985488019) (lf 136354877866086) (lf 100615985488019) (lf 100615985488019)) (lf 7852171315) (lf 9150593986187843141784) (lf 3424585)) (node (lf 6936696433977169445004) (lf 12685107379) (lf 1941733) (lf 119856431841296)) (node (lf 1482915) (lf 14564270279) (lf 64329148424243) (lf 12214255651)))) (node (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 14832738507) (lf 136905641074869)) (node (node (lf 12013707411) (lf 16241279043) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 1761367) (lf 3490079)) (node (lf 119309428007061) (lf 1396146674501828630) (lf 68725718605909) (lf 3440993)) (node (lf 53328528793629) (lf 103916399599773) (lf 136905372803303) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 133052584837166) (lf 110511187435657) (lf 110511187435657)) (lf 12416589993) (lf 1843345) (lf 136905574121656)) (node (node (lf 117108525670547) (lf 14630600794) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849681) (lf 53332287348809) (lf 3359031)) (node (lf 50029859659787) (lf 66524816023607) (lf 123709890928797) (lf 3178869)) (node (lf 53330676293649) (lf 680003) (lf 7181459499) (lf 123155772080156))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 102158438002440724053245970) (lf 1711436585662906428)) (node (node (lf 47830836371463) (lf 1876074) (lf 47830836371463) (lf 47830836371463)) (lf 102816485367955) (lf 136903762043081) (lf 3506497)) (node (lf 120407194820747) (lf 833265998702641304) (lf 1859683) (lf 3539325)) (node (lf 1008894837687255184) (lf 127008023060679) (lf 876591) (lf 119857371365406))) (node (node (node (lf 1187857) (lf 14630469696) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 1744981) (lf 3350935)) (node (node (lf 118208171532423) (lf 16643981418) (lf 118208171532423) (lf 118208171532423)) (lf 7852236853) (lf 1558296054712647706) (lf 3293523)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 7047274535) (lf 9664544784)) (node (lf 1482925) (lf 1646729) (lf 1666395090623021106) (lf 524323)))) (node (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 1679501) (lf 9298262528114529304756)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 1540279456911376406) (lf 3195173)) (node (lf 7969714099905612644488) (lf 101717107957911) (lf 53332555767837) (lf 3162467)) (node (lf 35736342749201) (lf 851282596235411612) (lf 136904835915945) (lf 133051108442136))) (node (node (node (lf 1006739467) (lf 12214337590) (lf 1006739467) (lf 1006739467)) (lf 15637749897) (lf 16174915729) (lf 1121530463204868280)) (node (node (lf 117110136348821) (lf 138553095848026) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026295952) (lf 48934106505241) (lf 3522871)) (node (lf 87421711769747) (lf 66524816023605) (lf 139103053717661) (lf 3375481)) (node (lf 123705863954589) (lf 1679561) (lf 68726792478797) (lf 131951865233436))) (node (node (node (lf 95117487743115) (lf 119859250413626) (lf 95117487743115) (lf 95117487743115)) (lf 3288702989) (lf 118211795902611) (lf 16980549853)) (node (node (lf 100615582834835) (lf 16242221170) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 123709622493337) (lf 3195205)) (node (lf 8043618172539944263826) (lf 33539064487979) (lf 1089997568963535010) (lf 86871082516496)) (node (lf 811043) (lf 127008023044231) (lf 7584161841) (lf 126454441230366))) (node (node (node (lf 11879587985) (lf 15435874368) (lf 11879587985) (lf 11879587985)) (lf 26941189316623) (lf 7852433429) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 138554572243056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16443154611) (lf 14832853203) (lf 3424599)) (node (lf 1288047087694594062) (lf 35738222026781) (lf 128108608413863) (lf 138548129792016)) (node (lf 1368103) (lf 1663051) (lf 2007157) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8615082ab1045 0xa843b1829f0ed1 0x241e1f983c88543 0x20c2484c3ed084d) (w 0x20d2485c8eb0ba6 0x242e48585d10bb2 0x1b44348c7590d21 0x1e62487c17d121b)) (q (w 0x24341d64911898e 0x245609c817c9227 0xebc36cc67d0db1 0x23bc48888c4922f) (w 0xebc33d86d69223 0x1d0c3a049198d2e 0x231248ec6d51237 0x13641e4491f8ba2))) (q (q (w 0x24863a1871689b3 0x24962a989238e82 0x68c2a949278c52 0x22d409c88669253) (w 0x24b634887129257 0x18a2497c7590e7d 0x1d643614931868a 0xdac499c7130d87)) (q (w 0x247e48f88c8926b 0xc9a497c92f0d6d 0x8d42d44937865a 0x24ee20a89069273) (w 0x24f621684330791 0x1a6249fc67b0e89 0x14543df46998cfa 0x36448a49419172)))) (q (q (q (w 0x1efa4a2c1a31287 0x1744464494786fe 0x252e06283269293 0x253644185d110fd) (w 0x253e2e785d511d5 0x68c4a8c13902fd 0x255649d842692a7 0x255e0d1819f0ee1)) (q (w 0x1dd24acc5cf10d5 0x22d24adc76d07b2 0x62a4aec89d07b2 0x1d24359495f838a) (w 0x7a4166869d0d67 0x258e07c818c92c3 0x169a4b2c3370629 0xea24b3c3f10afe))) (q (q (w 0xc1431049698702 0x18141c186548c43 0x25b620e85ea92d7 0x25be1f683f30959) (w 0xfb44b8c42b0791 0xb7e17c82de92e7 0xd9c4bac6c30da1 0x68c1c083ab12ef)) (q (w 0x24ee240893a92f3 0xef4387873d0dc1 0x1c3e10985848dc3 0x208c41f887f0b2e) (w 0x6024bdc8871106 0x1c524bec3ad121a 0x62a4bfc74f0ea2 0x1ffc008498181ce))))) (q (q (q (q (w 0x26161a6811c9307 0x1b5c4c3c71b0e31 0x1aea4c5c5511313 0x263618c86bb8cf2) (w 0x1b4a4c7c92d0aa1 0xeb44c8c74f0ea2 0x5240a680109327 0x1c1e3ac8706932b)) (q (w 0x19ec36449978e26 0x1b163a886c49333 0x2664385499b8d26 0x1fd44ca885e9333) (w 0x20064008010932b 0x26540a781470296 0x2656383874c829f 0x424cec98b0759))) (q (q (w 0x1fe4008499f903a 0x201640280108ff3 0x5043fac7f50021 0x1cac35149a1827e) (w 0x2ae05581e90d0a 0x14e429a842f0791 0xf224d2c5551347 0x139426f89a78852)) (q (w 0xf224d5c9a51353 0x13624d6c5390a6a 0x26241d644d9899e 0x584005815e935f) (w 0x58618c883e82bf 0x18a24d8c7590d6d 0x2474314493f927e 0x26d64d886d09367)))) (q (q (q (w 0xb0c1b449b78632 0x26ee33d86bc9373 0x1bfa4dec6970632 0x270634a89bf8e86) (w 0x1d6437d49c3893e 0x1a524e3c73f138b 0x1fc400849c98d76 0x24fe49f87008fe3)) (q (w 0x21d442183371159 0x2736109832a9397 0x211c42184b910a9 0x27464e28712939f) (w 0x1a5a3a7c7510e9d 0x136c31c467b8cf6 0x21e419b88cc8d2f 0x1d2c34f49d3908e))) (q (q (w 0x1ad2360c1e90d82 0x19c635182cf0ce2 0x1ffe45187ff03f9 0x7f24eac6dd0779) (w 0x1a9a40ec8e7103a 0xa5233bc1e90cee 0x1bec24f46a7849e 0x239e06e81868df7)) (q (w 0x182c31c49d782a2 0x276e23484aa93b3 0x27760f081e50655 0x1ae24efc1550319) (w 0x278e1b489e18d8a 0x11044d649e58636 0x27a63a8870893cf 0x27b627b89eb8dfa)))))) (q (q (q (q (q (w 0x23fa4f7c44f09ed 0x182c31a49f1886a 0x22a42cb88a493e7 0x27de2e787e093eb) (w 0x84c2c549f98fc6 0x27f6109829493f7 0x27fe1c0837f0f89 0x2806433837f0f75)) (q (w 0x280e3e0837f10d9 0x192443b844f1109 0x175c4344a058c96 0x20ea504c821140f) (w 0x602505c7a9071e 0x1fb40084a0d9232 0x27764ee80108fdb 0x22c2507c2fd0185))) (q (q (w 0xa42508c7b7025a 0xe740bb4a13849e 0x117c2554a158a82 0x86a50cc4cf142f) (w 0xfd42d3421b83c2 0x174447945a78bd6 0x15c431b4a1b8baa 0x10542244a1d8ada)) (q (w 0x20d250fc42707e6 0x20ca510c8f30bae 0x288651085d30b9e 0x288e41384b91071) (w 0x20ac512c5d7118d 0x233c28d88b0944f 0xf142244a298f6e 0x9141b54a2b8782)))) (q (q (q (w 0xa741d74a2d870e 0x1b1c3a18730945f 0x28c620a840c8e63 0x17aa396c7590e59) (w 0x6ec0c34a338b76 0x28de4c883aa946b 0x264432b4a398cae 0x1cbc3a886b89477)) (q (w 0x28fe39f862a947b 0x1d0432b86790ea5 0x17362b785cc8cf3 0xeac3a0c97506d1) (w 0x29063a486668ea7 0x290e0f480030d3a 0x18a2522c58f0c4d 0x18043f34a47898e))) (q (q (w 0x1cbe3a8872e9493 0x2202525c1530ff1 0x1fa2526c8f7066e 0x199c0014a499492) (w 0xfb41f046678cd2 0x19fc35b83168cd3 0x1ade30085f48cff 0x293e18c892f0c55)) (q (w 0x94a334c669084d 0xa541498a5184ca 0x7840f1829494a7 0xcdc3d04a5394a6) (w 0x25d41b54a55866a 0x296603f81d694af 0x296e43782451071 0x297640f83371045))))) (q (q (q (q (w 0x21e252fc3351079 0x10c41e44a61875e 0x19f633e86ca94c7 0x291a365c6010cad) (w 0x15ac2af4a478676 0xcdc1d7455f83ce 0x7fc120829494cb 0x27864f0831494cf)) (q (w 0x1872534c3370fa1 0x26d418b4a6b8916 0x9b41484a6d8756 0x8c41484a6f84ce) (w 0x29ce164836894e3 0x172a53ac48508e1 0x1d243794a778bce 0x1de253cc6dd0de7))) (q (q (w 0xa861508835053a 0x196241ac1ff0631 0xb0c1934a7b8b7a 0x29fe19d888694fb) (w 0xf22540c0270319 0x12bc25583d10996 0x13441e884ac9507 0x2a161ec842687a3)) (q (w 0x1eba295c52b0791 0x14c0c44a87870e 0x9c01584ae9513 0x2a3624483c89517) (w 0x106c547c96f0956 0x2a4e0fb82c09523 0xf2249dc93b0959 0x13441e44a958916)))) (q (q (q (w 0xf6c2574a978996 0x138e27183c89533 0x187a54dc4830791 0x2a7631a863d060a) (w 0x18a2294c5290a55 0x7c415e452b8982 0x8e431e42bd857e 0xa5412682c1046e)) (q (w 0x10bc4d342bf8526 0xc9c119821a934f 0x1e140084a9f8656 0xc52086dc8f0b) (w 0xb1c52146dd877a 0x7ac0084a41858a 0x2a8622083c883d7 0x2a8e31a85711539))) (q (q (w 0x1552552c41b0aa9 0x4bc3d94aa787e6 0xcd43c34aa9913a 0x7140c44aab903e) (w 0x15762b5855c955b 0x151a4d7c9af0a9d 0x109a2a2c545078a 0x70c4eb454780aa)) (q (w 0x18d411e863893af 0x19c633881e8955f 0x5f2558c9c10939 0x16042af4ab38196) (w 0x2ad616983268abf 0x5fa55bc7510d25 0xe040cf83691336 0xfd41f6858a9573))))))) (q (q (q (q (q (q (w 0x2af64cd836a9577 0x60255fc12b1566 0xeaa560c3171392 0x26cc1d54ac3871e) (w 0x2b164e885529367 0x2adc3844ac7893e 0x139426f83c88e13 0x138e26e84e289cb)) (q (w 0x7f221dc43b1541 0x8541058011049a 0x17ac2e483c89543 0x24b42a945c987e6) (w 0x5f255bc17f125b 0x12ec4e14ac98256 0x12ba565cab30196 0x29c414a4acd87b2))) (q (q (w 0x13dc4cb854e94e3 0x8ee11d8038959f 0x101433a86cf0de1 0x7040c54ad18006) (w 0x2b560a2818895a7 0x1c020c1c1c10305 0x2b5e18b89bb9376 0xc5a56cc1b71045)) (q (w 0x2b760be8adb9392 0x1bfe37f89210a9d 0x248624e89c10301 0x5f256fc92d02f9) (w 0x2b8606c89c39386 0x145441d83990f51 0x1d6437d43998a26 0x1d660da88228df7)))) (q (q (q (w 0x1e1a373c6e70779 0x264432c4ae381da 0x2b9e2f1863495cb 0x2b1a574c3811045) (w 0x1c02575c0cd036a 0x1b6456147018e36 0x1b6c35f4aed8e3a 0x1c6c3aa86588d7f)) (q (w 0xe1c1b447198e32 0x2bbe01484268eab 0x153a578c3d90951 0x265c2a84af38962) (w 0x2bde06c817c95eb 0x2be638b89bf0939 0x167c2c282330c79 0x2bf6107858495f7))) (q (q (w 0x1c4c2a64aff8b3e 0x2c0e1ee858c9603 0x24e62c189390b19 0x208a582c5970c69) (w 0x4e427c4a0b9416 0x127c4e8854c960f 0x1b9637283bc9613 0x18e253cca790779)) (q (w 0x1c6c3854b0b89c2 0x2c3606c83168e17 0xaea587c0bb0929 0x24cc1b442bb8872) (w 0xe040d181390a9e 0x2bb6576854e9623 0x208c52e834515c5 0x247648e83aa95c7))))) (q (q (q (q (w 0x18ac14b858f0bd5 0x208c52e81b7075e 0x283e04b8a0e9627 0xb922aec1e70ab9) (w 0x78410c42e583ca 0x87e0f0821e8433 0x187a30ec5710c39 0x79c2b0461f8ae2)) (q (w 0xb8e0f282e28ac3 0x94a128c1e304a1 0x78410e425383c6 0xb9e0f282e6843b) (w 0x186a4b3c56d12cd 0x794170461b8ae2 0x18862b8862085c3 0x16922e5c56f0b95))) (q (q (w 0x15b42d445a58ada 0xb7e0f282de8b53 0x2942535c57114d5 0x76c1244a5183c6) (w 0x16562b285948493 0x1822202c3b50809 0x15a430346098ad2 0xb3e0ee82ce8c0f)) (q (w 0xb2a166c1dd0599 0x159c2e142cb83ba 0x11661db84588acf 0x115a22ac3b708a9) (w 0x7641024457876e 0xf3e1d983ce840b 0x28622adc1df0ab5 0x19c50a45c381c2)))) (q (q (q (w 0x28562b78a7680cf 0x2a824b0c1dd12c1 0xed45684a1983c6 0x2a8625d8aea94ef) (w 0xa339c6730005 0x19ac00146758cea 0x19b633680028cd7 0x7a2001c66f0005)) (q (w 0x1a7c0f4466f8d3a 0x1a7e35081e88d3b 0x7a2350c6a303d1 0x1b7c1de41e98d4a) (w 0xef637183bc8d47 0x1a2a1f5c6ef07d5 0x1d0c1f5468b8ea2 0x1a3638d868c87d7))) (q (q (w 0x1a3a344c6db0d11 0x1d2438f468f8db6 0x1b6e3a486e88d4b 0x19aa354c7490d51) (w 0x1d2c34e466b8e96 0x1a8e3a586a28d3b 0x1a7a336c73d0cd9 0x1cac001469f8e7a)) (q (w 0x1a8639586a08007 0x1bda1dec72b0779 0x1c4438246df8e22 0x19ce38886728dc7) (w 0x1aba372c7110dc9 0x1b3c33a46af8d9e 0x7860f080108ceb 0x420f7c1ef0021)))))) (q (q (q (q (q (w 0x78c00841e783ce 0x7960f2801083c7 0x420f6c1ed0021 0x1f2400846cf8ff6) (w 0x1bbe40480108dd3 0x4237bc8150021 0x1e9c00847059022 0x1c6e40c80108e23)) (q (w 0x4238fc80d0021 0x240fe40118ec2 0x3600681fc8013 0x156a007c00f03f9) (w 0x15820fec5630772 0x8d44b3455b8ad6 0x1cae20e8a148ac3 0x2b2a39ec191157d))) (q (q (w 0x1b141b44743833a 0x1d2e09787548e93 0x79216fc31f05bd 0xeaa3a8c00d0012) (w 0x16cc32d475586fe 0x27a43a7836b09f2 0x271c24e465b8d8a 0x175441847618c52)) (q (w 0x1a4a3e4c8330f4f 0x4b457b47498e92 0x202621a8a208ff7 0x19da406c70909f5) (w 0x18345824811871a 0x20660a08188902b 0x259e571844b1599 0xeb250ac09f08dd)))) (q (q (q (w 0x243f64abf852e 0x162a565c00d001e 0xf2c568c58f03fe 0xb74077832695c7) (w 0x24de161893695d7 0x2c563e58ab30f0d 0x1d8258bc4dd1029 0x1c2427b4761819a)) (q (w 0x17c42d886529633 0xec22d8c74f09e6 0xeaa3abc7570db2 0xb2456e4b1b921a) (w 0xe3c4c98656963b 0x6ac4c9c6010a36 0x2c86066849c963f 0x1d824a5c2c31295))) (q (q (w 0x19e431447618676 0x2c8e065849c8cf3 0x2c9634e87250b29 0x28ee561851b1475) (w 0x48a593c5790be1 0x6645594b298072 0x26060e189809657 0x2cb60ab81530fd9)) (q (w 0x2cbe0bb812902f9 0x18e2598c44b0955 0x13da599c32d0bfe 0x2b2a59ac12d0a36) (w 0x6bc4d74acb905e 0x16561178594966f 0xf2259cc3ab1045 0x11ca59dc53f0a82))))) (q (q (q (q (w 0x2cf625684a9013e 0xf5c2ccc5990b05 0x282e0dd8a0a87af 0x17ca59fc0ed0431) (w 0xfd42f54b4183fa 0x2d1614b83ae9687 0x165631285950c51 0xbb41888ae90595)) (q (w 0x1a8c3928594968f 0x17c404984548d47 0x2ba432a47258be6 0x2d264bf854e95d3) (w 0x26242a74b4b8cae 0x29e43924b4d8756 0x29e635582048e4b 0xfc62c683f10b09))) (q (q (w 0x5f25a7c37f166d 0x3843f64b51931e 0x2841934b5381d6 0x2d5e2c1883096ab) (w 0x2d6621d84cb0aa9 0x2d6e1e083ed1679 0xeb432c82971465 0x1c7438a86d90e9e)) (q (w 0xcb41d54a338aa2 0x14c429783c896bb 0x1a7c35682488a63 0x28ce2cb8a328d5b) (w 0xe1c5afc7190aa1 0xac10c4b618a4a 0xb925b1c5850b06 0x2d96195832905f2)))) (q (q (q (w 0xf225b3c0f5042e 0x160a5b4c4d7099a 0x13841e44b6b8b3a 0xbfc30f4b6d89d2) (w 0x207c1a88637064e 0x31406580d90f0e 0x2c142478a9c96df 0x106c4834b718b2e)) (q (w 0x168454e49078912 0x2ccc1d54a9d8782 0xeaa599c3810cae 0xcb44118b738702) (w 0x2dde1c083ac96eb 0x2de630a834b0c6d 0x2dee0ce80cb158d 0x18e25bec2d90655))) (q (q (w 0xd3c31e4b7f8696 0xd601a81249703 0x2b2e1cd839d1595 0x19925c1c381135d) (w 0x183c5bf4b859596 0x2e1e57d8b6296ff 0x154a5c4c3811465 0x3240be4b8b9312)) (q (w 0x2e3e4c38552971b 0x2c025c8c3510c71 0x18c0404b938a26 0x2e5e0de8188972b) (w 0x175451085971061 0xf642c14b999066 0x12644e28b929737 0x2c525c9c83b089e)))))))) (q (q (q (q (q (q (q (w 0xf240948b2d09c2 0x241c21584250a16 0x1a644e284990896 0x20bc2a7871d0e26) (w 0xf741e583f30962 0x13840d98786962b 0x10ac21c83c90ec6 0x209c5c98829162a)) (q (w 0xfcc2c18b9b0796 0x156c2ea8a211062 0x20ac4178b991066 0x288258ac4b1106e) (w 0x2cb64178b690856 0x20cc2ad85d516ad 0x1c4c4e284990796 0x209c2278b990a9a))) (q (q (w 0x12c441b882b165a 0x2cb43218828965b 0xeec1e74b15962a 0x22c33a8a770dda) (w 0x13cc27b80210092 0xdb2024c49d0932 0x185c31c408b8096 0xab434e86b08777)) (q (w 0x17545cd8830855b 0x1a76419855b1732 0xf22358c4850791 0x1bfc24c46ed8c26) (w 0x1e1c41184bb036a 0x160c5c383cb06a2 0x2e642ea863d1062 0x209c22788330ab6)))) (q (q (q (w 0x2c5441b882b0d3a 0x2c8625d8b20962b 0x2cb631e8351170d 0x192c4118b891041) (w 0x288421c876315b2 0x20a441586431076 0xf3a58ac7c9162a 0x8624e84990042)) (q (w 0x1e1a024c44f0091 0x12c426384ad16a6 0x18ac2ef83ae96a7 0x29f653e85f28bbf) (w 0x13ca4bfc97f0cad 0x18ac21383ff12ce 0x1c4c38b87071236 0x163c41c882b0a9a))) (q (q (w 0x2e6c58a83d91052 0x1459f49678ab6 0x131c5a984ad0f0e 0x190c41d4b3f8962) (w 0x1c5c48d86250c02 0x8d459f89670a9a 0xf645cd858d0b1e 0x20dc58a88391056)) (q (w 0xffc21349678ab6 0x13cc5abc3cb16a7 0x27143838499170f 0x20a4227854d0e26) (w 0x11445a38b089727 0x17c42f983cb0d66 0x16ac1c185830cde 0x18a42c7822f0b82))))) (q (q (q (q (w 0x180431286530cae 0x192c32188211076 0x1d3c48d87eb105a 0x1c4c38a87170e5a) (w 0x209c5118b930a9a 0x2c5441c882b12ce 0x8be41b88330ab6 0x1e9a228c9230a9d)) (q (w 0x19da117c833045e 0xc5a152c2a50552 0x3640c045c18bde 0xbae17589608ca7) (w 0x181e37287390c0d 0x18aa39cc4171519 0x3cc255496795a2 0x2e244114ad188d6))) (q (q (w 0x2c5632488211056 0x1e1c0d984390ec5 0x13844b84b479056 0x20bc1f98b15168e) (w 0x2c56510822f1076 0x1f225a3c42b14c5 0x11ac2554b15962a 0x298c40a87a69727)) (q (w 0x20bc58a88330856 0x190441c8a21045e 0x259c18c4b15845e 0x1f2c07c881f0676) (w 0xf6456680c5122a 0x191c41088290f92 0x1afc48d87590c92 0x1c5c3c3845d0d32)))) (q (q (q (w 0x153426c83c90e3a 0x20ac417842b0862 0x12c458a8a21045e 0x109c02a81888eb3) (w 0x38c06e87ed12cf 0x31408989150f96 0x1f2c58888228fdb 0x1d2c08e87a90376)) (q (w 0xc9c10b82c30072 0x166c315832d0652 0x2dd4193474b8b1e 0x20843a585830bf6) (w 0x1d2e32388290c92 0x29740c58a0b1671 0x1d2c40f89430f96 0x20841f9883b0fda))) (q (q (w 0x10e432388290c92 0x1c7433e86990db2 0x12c42a687171236 0xdb44b582cc8e97) (w 0xc2dc85ad0d6a 0x4e406b806f09f2 0x26e419342cd92a2 0x63408d8a0b0252)) (q (w 0xc3c16687cb0316 0x1a6441d87eb104a 0x1c4c383871d0cfa 0x12c42a687150e9e) (w 0x16ec589411b818a 0x1f2c0c58a0b0cb2 0x23408d881f1286 0xf2c5848499018a)))))) (q (q (q (q (q (w 0x208441d85ed0e96 0x20cc32388290c92 0x1a6436c84390ec6 0x1d3c38989c50e3a) (w 0x153438b891b0e2a 0x10e43b18ad90962 0xfcc27584ef091a 0x2884117882b0f92)) (q (w 0x2c543118759104e 0x19642d783668237 0x11745a3474b8702 0x1f24417875995e2) (w 0x25ae14b8b768fdb 0x2454166808d159d 0xc9a4dcc9430272 0xd1452e878701ca))) (q (q (w 0x1d2c1d582c3065a 0x26e43e588230702 0x209c2f687eb104a 0x1a6436c84390ec6) (w 0x1c4c383871d0cfa 0x1c543a7883b1066 0x20843118a230a9a 0x2b6432388290c92)) (q (w 0x46c3f684390ec6 0x2c54510822f1056 0x2a6a08dc22f0c82 0x1c1c024422f882e) (w 0x1262a78713138a 0x154a165c6b50595 0x165c5cd46b58972 0x1fae49286248e97)))) (q (q (q (w 0x17544188b9b0b1e 0x20cc34e88390c02 0x20dc415883b0ab6 0x16342cd8b3e8fdb) (w 0x20e43d383d91736 0x20cc41387ed0d3a 0x1a76415855b1442 0x2dbc3c384e11659)) (q (w 0x160c1e58ac70196 0x20cc2ea8b991062 0xf9456347ed8ab6 0x20b449286a30c4a) (w 0x2ba24dcc5db104a 0xc9c16185f30b56 0x1d3c48d8629065a 0x1c4c38a87170e5a))) (q (q (w 0x207c2a980c50c02 0x18042ea89b901b2 0x148428e87ed1072 0x2884419864b1042) (w 0x20ac08d85131052 0x1fb641b869d1076 0x17545cc8b2d1061 0x12c451184bb0f0e)) (q (w 0x156c34e84970fda 0x109a34ec82b1066 0x1c4c2a947ed87ba 0xe041648a6c9373) (w 0x208c40f8aab1417 0x6340dd80c501f2 0x192c41081450312 0x29b6062818c9043))))) (q (q (q (q (w 0x2b141e58a9b893e 0x156c2cb85831557 0x208441381451442 0x14943d4869d0f96) (w 0x46c28988371052 0x2a6a574c82b1076 0x20b431286a307ca 0x27144928573104a)) (q (w 0x2ba441c86011372 0x209c0a28a210bb6 0x1ea434e87cb1042 0x148441b88290a4a) (w 0x20ec08d85130a3a 0x1a8e41987a71056 0x1e1c492c1bb0311 0x208441386a30976))) (q (q (w 0x1a743e58145106e 0x14943d485131052 0x1a76415811b1076 0x162a351c2171605) (w 0x2a6e10b882187ba 0x144c41486470d39 0x1a7608d882b1076 0x2bc241dc48108e5)) (q (w 0x2ba61ec84ad013e 0x1994242848b15e1 0x2b2c21585e30792 0x16342c183d7046a) (w 0x14344178a210ab6 0x20a428a87a90d3a 0x209c1ec882b0236 0x28c04d8acc87af)))) (q (q (q (w 0xf5e1eb87c8905f 0x2b2e2c183f91271 0x864ea86db0041 0x126236dc7010e65) (w 0x160c1e58b11958a 0x178c5c24b138b2e 0x29742c68583041e 0xf9431586250bfe)) (q (w 0x246c24c80210796 0x154c3898717138a 0x20e42b98825105a 0x1a742868a211626) (w 0x14543d4850f0a22 0xf5c227882b0236 0x1e9c2ad8829106e 0x165c51040219066))) (q (q (w 0x1e1c3e4855b165a 0x842588a230976 0x190c41583d7092e 0xf4c5b540218d3a) (w 0xf5e20e83c88237 0x8634e86410041 0x178e2cf834f0c6d 0x61234ec44f0939)) (q (w 0x113c24c47a7827e 0x1f2621c8a208f53 0x20ac0108ad90ec6 0x1d8e30089b28043) (w 0x20ae065844f1241 0x61a010c8090041 0x27ac250482d81de 0x123c1e4483989e6))))))) (q (q (q (q (q (q (w 0x288e35f83189367 0x160a52ec2c913c9 0x10a42714ad98b2e 0x2c5658c8af69627) (w 0x18dc596c48b0c3d 0x2cfe2928b4a9673 0x1a25a5c0e50315 0x4bc27b4b6b8832)) (q (w 0x9c04f81e096df 0x2e160c487cc96eb 0x2e0a5ccc3db0959 0x2240554b838a26) (w 0x97c085847d05e2 0x5ac0b484f70452 0x1a3c38383ab075a 0xdfc38e87130db2))) (q (q (w 0x2ae09f87f08113 0x1162085c52515d9 0x14944d742f18dea 0xd1442a447d871e) (w 0x1bd607387888d1f 0x2dda576c05303c5 0x20fa5cec5131316 0x131c37a4b9f969e)) (q (w 0x1bd62a58855139e 0x10325d0c38f10ad 0xa425d1c427085a 0x2e9e1b58ba58482) (w 0xf6c256848112a9 0x5040554ba99532 0x2b965728b768157 0x213a5d5c1b1107d)))) (q (q (q (w 0xd141d84bad8b9e 0x131c1a28b4c8763 0x2ec62eb884e975f 0x2ece09881350ce9) (w 0x2ed619f83890755 0xe241d582f30cad 0xa6414d866e85e7 0xe0452b8b76976f)) (q (w 0x4cc09b86729773 0x15444cb84f49777 0x14ec29b83c889eb 0x2d3e28a8b4e8a77) (w 0x2ef642785d51099 0x212c007800d0fe1 0x2e865d087aa977f 0x2b3a5e0c6010be1))) (q (q (w 0x245df4bc38a2a 0x2f160da883e977f 0xa425e3c3810d95 0x29dc27d4bc9856e) (w 0x2ac448a4bcb889e 0x15c2064ab1889e 0x160c2f484270522 0x175c40f86410ab6)) (q (w 0x13c421585d5109a 0x2f3642785cf10a2 0x165c42a86010c49 0x214c2ad85830b1e) (w 0x175442685cf10a2 0x2d4c5834bcf909e 0x2d4e5e78649107a 0xa4a5e8c5b906d9))))) (q (q (q (q (w 0xac41484bd38bd2 0x215c2898b5297ab 0x1c1c38b891b179a 0x1d940d085530e26) (w 0x214421a88470872 0x2d4e258884f0b9e 0x215436c83790761 0x2da441f871d02ee)) (q (w 0xa5c2a9878903ae 0xa440c781130206 0x15c0288189031a 0x1034002800b00aa) (w 0x13c45a987cd084e 0x175c40f89070962 0x123421a88470872 0x173c428842b0792))) (q (q (w 0xec642583f3109e 0x12bc07b80f10fe1 0x2f3606e818c96a7 0x4640c54bd782a6) (w 0x1fc410a80e3005a 0x191c2ad411997ae 0x13bc5ecc5970b06 0x109c2058b530232)) (q (w 0x175442685d7103e 0x10ac1e48481086a 0x212c1f985cf10a2 0x46642783b1108a) (w 0x191c5e7864310ad 0x6842a987171236 0x10e43b281190f9a 0x211421a88470962)))) (q (q (q (w 0x213c2e788510762 0xa5c2928b9e8233 0xa443d5883d10ae 0x14c0a6815d0c86) (w 0x211c1e484810a16 0xfcc25884350856 0x21421d8c84b120e 0xec61d884ef975a)) (q (w 0x20f25a9c48108dd 0x19943248857173a 0xeb43d4837910a6 0x1c7438986d9138a) (w 0x179c41f81b70aa6 0x2e7e1e58291052e 0xb343c484e110a9 0x1f340468b7b0342))) (q (q (w 0x1c1c3a7818d0932 0x31434c867d138a 0x2c2438e87130e2a 0x193428985ed0a9a) (w 0x12c43f7884110ae 0x213c42281190796 0x6845c2408d907a 0x27143898553031e)) (q (w 0x23432088530f52 0x210c5cf824f00a6 0x4641e584b107b2 0x10d44238907108a) (w 0xf2424584390eca 0xb3642583f30856 0x2e16538821d0529 0xec427782cd1779)))))) (q (q (q (q (q (w 0x20fa166c119084a 0x27143898553036e 0x207a1d8c8530f52 0x1532166c2cd1762) (w 0x113c4f64bad8a26 0x274449449ed8f52 0x2f3e2d786549253 0x213c2e7843510a1)) (q (w 0x2f76212811897b7 0x25c24bfc60112fd 0x173c42883f31096 0x1d3c3654971909e) (w 0x153c5b6871510aa 0x65c29283870f12 0x5243e687ab0e86 0x1204285812902a6))) (q (q (w 0x215c41e8971078a 0x191c321864b10a6 0xf2c258884b17ba 0xf743f883d91086) (w 0x46442785d5109a 0x241c5ed8847059a 0x212c48347439096 0xa4c2c085fc92e3)) (q (w 0x2e7c0468a510142 0x27143d488530c92 0x12c442b8bad0e26 0x210c2eb881f0796) (w 0x21341ee87f107b2 0x1d0c42282cd0baa 0x10d4423811912e2 0x120424584390eca)))) (q (q (q (w 0x173c428842b0792 0x23642583f3109e 0x1d9404686410761 0x12c421a8439108e) (w 0x210c2e788510796 0x213c2ea884d07b2 0x2363a188450232 0x161208cc2b70525)) (q (w 0xe043b142cd8416 0x1d0e0df81888763 0xa41f0481f8286 0x28562408a1492e3) (w 0x153c4cbc99709e5 0x2eb64258bbe973f 0x5ca272c43d09c9 0x5e25dfc0b5028e))) (q (q (w 0x87204ac175012a 0x82c1464bdd846a 0x5cc139806897bf 0x4bc5164be182e2) (w 0x2f8e096817e945b 0x109a5f2c1ad0f49 0xbfc1714be78816 0x17c451e831897d3)) (q (w 0x18d431e85ff065a 0x12a45ba84ac97d7 0x163c0ff8a4e97db 0x169a5f7c5830b1a) (w 0x6325f8c1f10562 0x295c1d64bf382a6 0x26de4db83ae94af 0x7925fac83b0959))))) (q (q (q (q (w 0x7c41294bf7813a 0x14c5298b85043a 0x28c42134bf9970a 0x2fee0298a529463) (w 0xa525fec2130651 0x2ea25ffc1e303c2 0xcd44db4c0181ee 0x163411a8218936f)) (q (w 0x16445214c038b06 0xdfc0d583ac8b23 0x2a6424084ac980b 0x27841b44c0787b6) (w 0x3026078818693c3 0x302e3c880f10f09 0x260a606c3d90b19 0x55c0a9850915de))) (q (q (w 0x300a577c1890316 0xb941934c0f87b2 0x2d9410d81f30466 0x2fd65fa84ae8437) (w 0x26da608c2c90be9 0x106c224429f853e 0x304e16483148837 0x15ac2b68b9b11a5)) (q (w 0x2a1449d8acc982b 0x158c521493b87b2 0xf642c54c178772 0x306614e8b768b17) (w 0x306e002800b0205 0x24c260ecabb0891 0x3d45fb49318982 0x163260fc329064a)))) (q (q (q (w 0x165c2c24c218ab6 0x309621883e09847 0x19e630084c70cf1 0x1032613c537134d) (w 0xfbc1f04417882e 0x30a606c849c87df 0x21e43e881a10ed1 0x30b62e888d29857)) (q (w 0x1efa56bcad71641 0x30be43587e30256 0x2b02618c5250a9d 0x2437b4ac181b2) (w 0x62a619c8df001a 0x7841464c3581c6 0x30de006800903c6 0xb8a61cc44f159d))) (q (q (w 0x30da61dc3770c92 0x120c2394c37801e 0x3437445018a02 0x1f7400787dd0012) (w 0x3400787f8987b 0x173261fc87d0012 0x632620c5eb083a 0x311606e8c4382a2)) (q (w 0x18a2623c2b10525 0x5543fc445188a2 0xc741ac4c4982a2 0xa5218ec23305f2) (w 0x120c2374bfb97f6 0x31362e38bf09897 0x313e28985150f89 0x21840aa81511009))))))))) (q (q (q (q (q (q (q (q (w 0x314e0e1818a98a3 0x31563e184c70f01 0x315e45e84c70f25 0x1eb23abc7570d95) (w 0x302262cc8610a2a 0x18042284c09827e 0x31762898ace98b7 0x317e57486331735)) (q (w 0x22fa630c45f0791 0x313e62787b50a4a 0x15225fac64917e9 0x30ea2a4c555154a) (w 0x1a72631c377013a 0xdd414a46ff8dfe 0x319e210806898cb 0xa4a514cc4f1451))) (q (q (w 0x8241494c69842a 0x19242ad85848413 0x10f422183c898d7 0x31be013829298db) (w 0x31c615a82b11879 0x175401082130fbd 0x8cc1494c738bae 0x165c2f54c75846e)) (q (w 0x31e62ea87de98ef 0x1f2a63dc5d50fc1 0x161463c4c7d8bae 0x18f43f0855b0466) (w 0x1f7a63cc60b0b46 0x31fe5828c7b98f6 0x185463f4c7998f2 0x31ea63ccc79187a)))) (q (q (q (w 0x1f744834c7f8b2e 0x175c3f04c8198f2 0x31c43e5c7cb1907 0x18dc63a8c7c98e3) (w 0x17141e486130fc2 0xfcc3ee8c710bd6 0x31c663f8c79187a 0x185433283010c6d)) (q (w 0x3341648ad698fb 0x1f5c3e6832d089e 0x190c5bc86370fca 0x1f6430a87cf0c82) (w 0x2db427187d50f06 0x31c463e85c516d2 0x191463c8c7f1902 0x11141e44ad78fba))) (q (q (w 0x245e14b891698e3 0x15262aa848f0a91 0x161263cc5130fad 0x174c3f14c7f8b3e) (w 0x1d8626087609903 0xe92642c05502c9 0x19921d1c3a303ee 0x20e21d2cb3b073a)) (q (w 0x13043c44c87889e 0xfd42d44c8990aa 0x12e426087949917 0x1e8425d88cc991b) (w 0x131c3c84c8d991a 0xfd44d94c8f913e 0xa424d9caa50aaa 0x2a961fa85a50bd2))))) (q (q (q (q (w 0x32460a9815703c1 0x323e6468c8f1159 0x1e6a649c2ff0649 0x232a64ac8c70976) (w 0xb9264bc79f0976 0x32661948325013a 0xf1429a85cb0cc9 0x108e21180689937)) (q (w 0x113c34e86db0bed 0x8e411a82928db7 0x327e0788bfe993b 0xefe1df840d1211) (w 0x2e32650c5a31881 0x1abc3784b8d8322 0x1d7c0db87d88de3 0x144035495792ae))) (q (q (w 0xdfc0d7899c80d7 0x37407187f0933b 0x1cae138872a9947 0x140250ac4a31429) (w 0x1445b545018146 0x255e4ab8c2a96d7 0x2efa615c0e51945 0x3c3a84bbf8726)) (q (w 0x328e0718ad28ea3 0x2d6a626c1f91899 0xf0c54e4ca587e6 0x77e0ef8c168787) (w 0x181a54ec00716cd 0x12ec5bd46078ad2 0x26ce2b689b296cf 0xe9223ec1af08f9)))) (q (q (q (w 0x7c465043a583f2 0x17260fc85c896f7 0x40608080070209 0x2fc2082c64b17e9) (w 0x6d45d74bf183f2 0x2fd65388aa4975f 0x172a044c12f0111 0x1a0403a45cb84d6)) (q (w 0xe3c51c40758cda 0x1ea4300893e8cdb 0x24fe013818a8d03 0x305e28a812f1871) (w 0x30e6015857f17b9 0x328602b826b04a5 0x21e2653c1ff0525 0x30942134ca9958e))) (q (q (w 0x15b42b785ea984b 0x17fc22585fc9957 0x84c10385a6995b 0x32c609f882c995f) (w 0x32ce07782dd0655 0x32d651883bf07c1 0x1eba65bc0570cd1 0x14c1484cb98352)) (q (w 0x16141f885a89977 0x32fe0728186997b 0x307e60f821103c1 0x2ffa4f6ca2913d9) (w 0x18da660c0ef01ea 0xbfc1934cc38612 0x3c5ff4cc58c6e 0x34007871a998f)))))) (q (q (q (q (q (w 0x2d52664c8e30012 0x307c660818d01de 0x332e077818c96ab 0x164285842100d9) (w 0x156c65e44218816 0x22ac30088ae999b 0x33462f48584999f 0x2222669c6110bf9)) (q (w 0x265432b4cd58a26 0x3b41934995966a 0x3400781e6966b 0x32f266bc56b0012) (w 0xb443a84cd98426 0x337600781e099b7 0x23ea66fc4850c3d 0x22f2670c8ff0c02))) (q (q (w 0xc32671c7c30a36 0x2152672c487090a 0x32244214ce78c02 0xe4c16883769913) (w 0x83466d832699d3 0x4241ad4ceb804e 0x33be260869c99db 0x33c616d82d10c3d)) (q (w 0xc9a674c14b19d1 0x33ce16c83770136 0xc9267ac0f3064d 0x25fc2a74cf78426) (w 0x13040668a4e92ff 0x33441494a4f8676 0x33ee2ad8cf98426 0x302a67ec2c9062d)))) (q (q (q (w 0x1e12605c49701ee 0x1c7a67fc0ef01ea 0x235c007800d0012 0x3c00481e29a03) (w 0x341616983249a07 0x341e2ec85d711d1 0x2d8a684c12b0f69 0x182c31b4d0b8b2e)) (q (w 0x342609c8d088c17 0x34360ff82410519 0x343e06c80c90f21 0x1c4440285151001) (w 0x3446006800f0012 0x3400780091009 0x5cc02680689a27 0x94c148404d82f2))) (q (q (w 0x4e43d24069800a 0x4b43d64d15825e 0x1e2406588429a2f 0x230c6894d0f9a1e) (w 0x3c00486ee9a27 0x30ca68cc8d3001a 0x36418c4c33801e 0x2e360958b8c9a37)) (q (w 0xeaa310c48b0c41 0x78a68ec3350336 0x3f268fc0e101d6 0x2c00283530696) (w 0x348e2e788c89a43 0x1942a14d25918e 0x2312032c17302de 0x1cc50645438bb2))))) (q (q (q (q (w 0x113c6084d27853a 0x18e44d9863c9823 0x18d24d9c1c309ce 0x1522694c5710ada) (w 0x26522a4c5550cbe 0x22a232fc38f0a36 0x34ae45389958b9e 0x14340ba4d2d8b8e)) (q (w 0x34c653880209a5f 0x34ce09c807302fd 0x204269ac51d0dc9 0x5044c148118712) (w 0x62269ccc351a6f 0x14743734d3b9a6e 0x148469a451d8a42 0x34f62f68c989a6b))) (q (q (w 0x32f2581c2151605 0x2e5a69fc585193a 0x173c4534d418286 0x35160a389829a87) (w 0xdb2473c13f11cd 0x1aa41024d478482 0x154200fc01f0cde 0x14943d94d498a26)) (q (w 0x2d8e1188b629a97 0x229c6a6c5d51149 0x354610a8a529a9f 0x15426a9c2110525) (w 0x262c1d54d55930e 0x148439687249aaf 0x1b4426184c50a26 0x130e1d587631472)))) (q (q (q (w 0x199a392c1511305 0x165c31b4d59826a 0x357627386389ab7 0x310263fc20b18fd) (w 0x27d46afcc7704d6 0x1ffa6b0c5731152 0x16126b1c2b50562 0x22944fa8d610512)) (q (w 0x359e35f8c129acb 0x35a60d18435113d 0x11526b5c4370ed9 0x17cc2fb86f90c06) (w 0x3542db81391766 0x33f41b38369019e 0x1b444d886c30e5a 0x180e16483810756))) (q (q (w 0x13ec37c851708ad 0x10c2dc867509f2 0x25441b580cf01aa 0x1a443618707122a) (w 0x18342e444578272 0x27d46ad8c410c7a 0xeb419689cb052e 0x35a422b86d10756)) (q (w 0x173c2ea88a9114a 0x193c42187fd1116 0x229c2f688750702 0x67c6b5889e88af) (w 0x115c44e45c98346 0x229a22bc7d50c8e 0x22ac3fe888b0c06 0x21d43ea85c91086))))))) (q (q (q (q (q (q (w 0x1be62158b6c8c07 0x175445489f50c7a 0xcb445188a70b9e 0x180c19a87911396) (w 0x210c43a885d08ae 0x4a43a18aa888af 0x314094818c8c07 0x1b0c67e83691ad3)) (q (w 0x2aa26b5c2c91362 0x1b22492c129124a 0x24946aac3691aaa 0x260a6b6c89d0a26) (w 0x30d43c84d6f80a6 0xa5c6b082909ae3 0x278e4f18cfc9ac3 0x26c1488c6f1add))) (q (q (w 0x16bc492836a9adf 0x153c32c8a33191e 0x22741c0889f0a26 0x1b4436185cf1152) (w 0x1b5c4c386d30e9e 0x24962e788a9086a 0xeac1d68d611395 0xe0432785cf124a)) (q (w 0x13e2492c8a710ea 0x24922d9c6590b66 0x1eca492cd4f0c8e 0x6c40d587911a72) (w 0x63c0c581890136 0x1db415b89949a73 0x62c0c48d6f1a72 0x21d44538925031e)))) (q (q (q (w 0x1b42492c45710ba 0xe046b0c3ab1ad6 0x35b26b9c8ab1ad7 0x32442104d758702) (w 0xf740f081bb0562 0x2bbc5eb829114ea 0x2f246ad8ad90b0a 0x359445489f5114a)) (q (w 0x229c2ad85cf0baa 0x26cc44f864f1aea 0xcb44e583350f22 0x22ac16488751ae6) (w 0x35c44c144219086 0xa5467e8053066a 0x279436381ff0d76 0x314094809b06d2))) (q (q (w 0x10840c7818b0312 0x115c49288ab0592 0x217442188750702 0x115e58b843a8843) (w 0x24960ff80c513c9 0x25924f2c5d513e9 0x3543334aef83fe 0x35c621a88a89acb)) (q (w 0xe1c09585251aa9 0x4e42898b509ae7 0x35de3618ba69aeb 0xa4c2ea820b1149) (w 0x19044574d79914e 0x353a6bec4211af7 0x14545b74d7f8416 0x360e321889c9b03))))) (q (q (q (q (w 0x1b0c1b48d858272 0xb2443a83ad0da2 0x1f5414b88431156 0x182623d86089b0f) (w 0x17cc2fb873712ca 0x10c2db866703fe 0x33c06a85e50b0a 0x254445488a506da)) (q (w 0x173c2ea8139122a 0x190c453855b113a 0x22bc3fe888b0cca 0xdec1bc88ab0592) (w 0x1cb436189b10d22 0x15dc113801e8e6f 0x272c313896519fa 0xb243fe88a1115a))) (q (q (w 0xdec1be88431156 0x350c4fa401f90ea 0x7fc2bd88a50b0a 0x10c0bf42278aae) (w 0x3540ef813506da 0xc6c19981df819e 0x17cc00f82271826 0x1cb448d87370bfe)) (q (w 0x1b5434889b10d86 0x210c45582c90da2 0x15de43a837b06fa 0x18dc45385e51329) (w 0x77c18d457b8cca 0x1b0c39685f3044e 0x22ac16486911362 0x18f4258855283bf)))) (q (q (q (w 0x34aa113c89f0472 0x89c3ff47378562 0x18540ef87130e6e 0x272c199857b0bfe) (w 0x210c2bb83af065a 0xde414b88af04f6 0x77e43a837b06fa 0x228c0ef81c91355)) (q (w 0x22bc6c387d5115e 0x22bc6c28d7683bf 0x229c2e789e4844f 0x31dc6a645778c6e) (w 0x22a42bdc65d114e 0x15de2bb87379a86 0xeac4cac32d1396 0x217411386d113cb))) (q (q (w 0x89e43a8421115e 0x1ffc19680b90619 0xa4c0ff8d7f1826 0x27d642e86651a5a) (w 0x27d42ff8737003d 0x1b4436a89b11236 0x22ac21088af04f6 0x7e1bc885d1086)) (q (w 0x1b1409c8ba506d9 0x27d432186b9113a 0x298a39bc85d0592 0x35e42e287ff0c32) (w 0x22bc6968d2b1146 0x14442a849f58842 0x13140f489870dca 0x189c49382a70e8a)))))) (q (q (q (q (q (w 0xebc44f876d08ee 0x10d421c8b470b1e 0x15ec2f588ad1396 0x229c44e85cf1152) (w 0x1cdc2ff89f50c86 0x228c450888b003e 0x22ac21088af0ffa 0xdec1be83791086)) (q (w 0x77c42e8875044e 0x35f43ea842110ba 0x15ee55f8874803f 0x15ec21089e5115d) (w 0xb241b486c30da2 0xdfc09588431156 0x7c42e88750f66 0x77a00fcd7d0faa))) (q (q (w 0xda409587b30c82 0xa5c1d686d10d86 0x89c3ea8875115e 0xb0c3ea842110ba) (w 0x71c21141df803e 0xbfc0b981770cca 0x2c050809703ee 0x1ecc32082e705c2)) (q (w 0x7c0ef837906fe 0x21d421088af10ba 0xb246be88aa803f 0x2e320efc84310ba) (w 0x360a113c12b0e92 0x33f435e867b122a 0x343c19a8d7d1156 0x210c42e801f0f22)))) (q (q (q (w 0x1f5443a8421115e 0x227c09c8d54803f 0x1f54299853d113a 0x4ac3a044238a1a) (w 0x35401f86668af7 0x4ac564817f019e 0x19ec0b5825f0cde 0xcbc1b486c90d1a)) (q (w 0x222c1d683ab0666 0x21d442187fd1142 0x1ecc2bd812b0a1a 0x2c1a01fc7d50846) (w 0x10c022836d1332 0x5fc06780d50cce 0x132212fc13902fa 0x1c4c27b854f089a))) (q (q (w 0x97c349869113d2 0x7a437189d91156 0xcdc19984e90cde 0x2284445832d1396) (w 0xf8c08488430ffa 0x22a2211c8750272 0xa9c154876d088a 0x2284445825f0cde)) (q (w 0x108c1d7898f0ffa 0x14f444e889f1316 0xdec3d985331676 0x228c01f837d06fe) (w 0x14343ea88751086 0x227c09c8b50807f 0x1434299853d113a 0x1ecc1bf822684bf))))) (q (q (q (q (w 0xfc3c88d0f04be 0x210c42e81df003e 0x1f5443a8421115e 0x7e43a87d50b92) (w 0x62201fc6411155 0x1b4436183690252 0x89e0dd8297075a 0x97e45789951ac1)) (q (w 0x21d400f81df044e 0x35f4455885d0842 0x358445541df9086 0x7c21088af0c82) (w 0x77c3c88227866a 0x77e42e88751086 0x108e21d84dd0aa9 0x11364738c351a75))) (q (q (w 0x278a264cd6f0311 0x227c4af8603018a 0x11343c88335036a 0x2b546be88ab0592) (w 0x77c0c78d390eda 0x21d400f884310ba 0x11360dd844c83bf 0x4a46a344e9803e)) (q (w 0x3140ff818d052a 0x22ac1648cfd1826 0x1b444d886c31af6 0x1e4419a8297075e) (w 0x15ee5c786bc8a67 0x323c14981ff1826 0x180e44f8791066a 0x87463b8d2d04a5)))) (q (q (q (w 0x63454088a91836 0xdb41d781290556 0x1ae44d886c50da2 0x9040ff8d7f1826) (w 0x180c16482910526 0x22ac0df81bd0eda 0x14cc3c883351afa 0x22bc43a801f09d2)) (q (w 0x180e42e88430842 0x180c264c4c90315 0x13a442e84210a66 0x13a6421801f10ea) (w 0x1e4299c48d02f1 0x6d444f855518da 0x63c451844d0f22 0x63c2648d390eda))) (q (q (w 0x21d40ef837909d2 0x190c55441df803e 0x190445582c906d2 0x1b0c1bf88430993) (w 0x7043b68c050da2 0x22bc3d98875052e 0x77c42e801f0842 0x180e28a899c89d3)) (q (w 0x6240948a73007d 0x7c21088af1086 0xeb436886c309d2 0x21740ef87b306fe) (w 0x155201fc29710ea 0x13a644f84e589ca 0x63c69c81af0eda 0x7c43a88a3007e)))))))) (q (q (q (q (q (q (q (w 0x210a01fc1df0f66 0xfc3c881a7044e 0x21740ef87b306fe 0x108412f403f90ea) (w 0x77c3d9837f003e 0x22ac421803f10ea 0x1e4201fcd7d10ba 0x69c0d7876d09d2)) (q (w 0x228c01f818f1a72 0x77c3d9801f10ea 0x77e22189ac807f 0xfc21088af1146) (w 0xa5c4c583ae844f 0x227c0da850d04bf 0x110e22687910a7a 0x228c59d86611685))) (q (q (w 0x11343c883350886 0x21d400f803f1086 0x110e6958421115e 0x2672274c05714a5) (w 0x1ecc44f803f0a1a 0xa5c43a885d0886 0x1b4436184c88dc7 0x3012372c3ad0993)) (q (w 0x1b8c113876d0992 0x10844578843052e 0x217422187b306fe 0x13241d546e390ea) (w 0x22bc421889f035e 0x110c3d9837f0842 0x13264e5887510ba 0x6ac1d58d770da1)))) (q (q (q (w 0x14b41138aa90eda 0x108445789cb0992 0x110c3d9837f007e 0x1326371887510ba) (w 0x22ac6b0832d0aed 0x227c0d7837f0c82 0x108445788430f66 0x21d442e8443003e)) (q (w 0x1b9200fc4c90dc6 0x228c21d88a90556 0x1db43d981ab06fe 0x110c00f8535044e) (w 0x1084457884310ba 0x29ca00fc03f10ea 0x106a01fc6d10d86 0x1b1453942279212))) (q (q (w 0x10862eb88a68837 0x7e00f8443904e 0x2e5c651813f1a6d 0x6dc3d987910eda) (w 0x3562264c1af036a 0x33c6b2452d8262 0x1b8e3098b468aef 0x7f42f986090bed)) (q (w 0x19bc33b86a50e76 0x1a9668787d48c13 0x355a372c9ad0aa9 0x68c323889d0a26) (w 0x1cde44f885d0702 0x1cee14b82411771 0xdac32c85af114d 0x1b4436986c30e9e))))) (q (q (q (q (w 0x1ecc55481af1586 0x144c5d78791089a 0x21741c0889f113a 0x63c5a547418c8e) (w 0x1d0445647498f22 0x1cde45787370faa 0x1c842d5857503f9 0x246c69a86550c4e)) (q (w 0x1b4c36a84c50e9e 0xeac51c87630986 0x1d2451c41fd8346 0x21741c0889f175e) (w 0x6d43b144c3803e 0x22b444f8791191e 0x130c2268d4a8e43 0x22ac0fe87d5113e))) (q (q (w 0x228442e889f0702 0x22ac66787211116 0x217445783810e6e 0x1cec14941fd915a) (w 0x113609c821313fa 0x191c2ea889d114a 0x7c0d1885d114e 0x110c3ea84c3913e)) (q (w 0x63c6b64721915e 0x307c0c6818b02ae 0xb0c42e8381113e 0x110c00f80e5064e) (w 0x22bc00f872115d6 0x7f41a28791065a 0x17a465e4721915a 0x156c149870f0e6f)))) (q (q (q (w 0x353c1098c9903e6 0xcb43908443003e 0x13245c441fd83fa 0x229c44f85d5114a) (w 0x350c44e88a90a26 0x110c26187d50c8e 0x7f4457889f10ba 0x130e2d9836a83fb)) (q (w 0xbaa264c43f18e1 0x23e1b58367011e 0x7f400f8cfb1a99 0x7f66958827114e) (w 0x7f2175c2130525 0xda20fec8750842 0x1a4436189151296 0x16ce09c83ad0da2))) (q (q (w 0x1754452864119f5 0x22a40fe88a7003e 0x1c8606f898283fb 0x7f64138d4303f9) (w 0x7f239dc23d15f9 0xc0419241fd8842 0x173c6b8442185f6 0x32620fec8a703fa)) (q (w 0x138c2aa4741840e 0x7360e684e48e93 0x13964a78a1b11d1 0xcdc1d547fd9882) (w 0x252e19b87aa9143 0x22f24a7c44f0d6d 0x23ba4cac9050a26 0x113c2fa49d98baa)))))) (q (q (q (q (q (w 0x1bbc2ea871e8beb 0x1ef42e787be93c7 0x27d62eb88f693cb 0x1282554c5d511ed) (w 0x8255fc3b3076e 0x7fc13f8afd8526 0x173c45c427f852e 0x2e961488020971b)) (q (w 0xccc602c2a7075d 0x31c62eb8020983f 0x2b6e06c8adb15ed 0x19fe36880d90cfd) (w 0x82695c4b1135d 0x144c32b4d2d9426 0x25f6039897c9a6f 0x34e613a826d18ed))) (q (q (w 0x231a69dc5cf1105 0x8544104d478b9e 0x25f614e897c9043 0x352e426859710a1) (w 0x22021fec3fd0071 0x144c37f4d4d8bae 0x92c15782909aab 0x295434787889aaf)) (q (w 0x295453f878c8d1f 0x343c066878294ff 0x27f40104d59892e 0x359610382929ac3) (w 0x346814d6d8566 0x35be1a986389a07 0x30ca6b8c32d145d 0xcdc3b24c3391be)))) (q (q (q (w 0x7841924d778efa 0x1dfc289876e9af3 0x31e663c87e89af7 0x35f63df838f11fd) (w 0x35fe3df812d1171 0x1b441b5827d0759 0x360e34986910d8a 0x1cc653987311821)) (q (w 0x2d3625c83371699 0x2ee264cc20f1931 0x360c4a88283050a 0x295a6c2c3810272) (w 0x1892142c283050a 0x360a6c3c5690aca 0x144c5794d8986fe 0x362e2cb863c95e7))) (q (q (w 0x363644e80d91089 0xebc6c7c9b51a35 0x26326c9c1a31b23 0x60450686950502) (w 0x36560628b50931b 0x14726a2c14b1a89 0x184c31c4d979022 0x14bc05d81709b33)) (q (w 0x367605c811c9b37 0x23da6bcc1e51af1 0xd3401a4a5b94b6 0xd2416a8b34806b) (w 0x2d163688b449b3f 0x1d72678ccf10c71 0x1ba26d0c1af036e 0x183c31c4da381be))))) (q (q (q (q (w 0x12e43154da586a6 0x124408f4da7866e 0xe4c3ff4da98912 0x252e4a587c29b57) (w 0x2eb65d683371991 0x1c120c1c1410305 0x36b60068009001e 0x36be2f582751881)) (q (w 0x36c647c8513116d 0x9ce1d0827302e1 0x4ee09d813d0ce5 0xd1a6d9c5d910fd) (w 0x65c3d743478d82 0x36d628a87ae8d83 0x36de09b840309f5 0x340a6dcc14b0ff1))) (q (q (w 0x34cc3bb4dbb84ca 0x2f8a699c8690fc2 0x1d725f1c515131e 0x1d7a6dec1970342) (w 0x2b225f2cdbd17ca 0x64c3db4dbd832e 0x34ce69988b69b7f 0x37063ce81b51105)) (q (w 0x370e0d1819d0f19 0x37160d181b50f05 0x3c00680091001 0x6740cb87809003) (w 0x1e0c0d487a49b8f 0x236c6d64dc79b8e 0x200645988009b5b 0x37263d184c71209)))) (q (q (q (w 0x1efa6e5c5250f85 0x22ba6e6c8ff0a4a 0x24126e7c7a30976 0x6a43df4dcb9b96) (w 0x1840bb4dd18f3a 0x1dbc09c87669ba7 0x37560c0817d00e6 0x2e6a6ebc14d0a15)) (q (w 0x7cc64c4dd99916 0x376e2b685829933 0xf6457884851679 0x377e1ec84ac9bbb) (w 0x3376006800919b9 0x310262ccc5910bd 0x37c55a459b8b36 0x4842438a0e956b))) (q (q (w 0x283e0768b350956 0x2cd656489150f69 0x83c6f0c2390b09 0x378e2058d78841f) (w 0x37963ce84bb1151 0x21726f3cc95114d 0x6226f4c78b0976 0x3d40c54deb82ae)) (q (w 0x2041fb803a9bdb 0x302e0738c0a8077 0x356267fc0e519fd 0x6f440c4d59861e) (w 0x33161a58cc49bdf 0x25f22d3ccab0b4d 0x67c693497d833e 0x37c665589729a4f))))))) (q (q (q (q (q (q (w 0x29026b9c1971ae5 0x7e426441dd83ba 0x42e0d7810a9483 0x78a5f1c19717c5) (w 0x2f0a6f9c0f501de 0x14045474bc3825e 0x1c3433e83688a03 0x27a439785b09beb)) (q (w 0x37de0658ac88b63 0xdda6fccdef1009 0x12042854dfb8586 0x14dc29985549bfb) (w 0x1f8c0c887be8a67 0x137e26f843a9bff 0x2afc4454e018aaa 0x229c260879a9c07))) (q (q (w 0x381e16c81e49c0b 0x217642e84b910c1 0x1efa165c0030595 0x37de3ce87e31bee) (w 0x382647c85d511e1 0x23b2639cc730fc1 0x1f62476c8f50baa 0x2f965f287711b7e)) (q (w 0x36fe4548df710d5 0x37de46784b9115d 0x382e43485d510cd 0x38363dd85d50f79) (w 0x383e45a85d5116d 0x1e72708c0730eed 0x6443db4dff9bfe 0x385662a87b69c27)))) (q (q (q (w 0x37623a0c1f30e81 0x8d65cd8c0d046a 0xe1c6ecc12b06d1 0x332425c8d129c2f) (w 0x12e44644d138ffe 0x21ba70cc8fd1152 0x145445e485d90ba 0x38760ff8a529c37)) (q (w 0x2d9a70fc2d919e9 0x6842a94e218796 0x388e1258d028343 0xa42712cc910311) (w 0xb7467a4e2780ae 0x276e07989da9c53 0x38ae6e18dc50fa1 0x1e2a716c1b30ed1))) (q (q (w 0x20b2717c859036a 0x3cc54f482d837a 0x3b44ee4a9f85b2 0x144c5a48d3693bb) (w 0xcac0528b649693 0x23ac2ea88f29c63 0x1ebc0a38db89c67 0x65e62487d1032e)) (q (w 0x368a390c0ed0e41 0x50c3884c4981ca 0x28044d7471182a2 0x36e6716878c9b47) (w 0x1e3271ac18f0311 0x62c3d780e50352 0x1f420d4c18f0282 0x12ac0fe46c18d82))))) (q (q (q (q (w 0x1e1271bc4b10972 0x1e02390c09b0e42 0x1e1271cc14101ca 0x1e1271dc09b1892) (w 0x1c1c4dc49dd93ba 0x19a41ff89b989f6 0x1b6448d85de9c7b 0x177e2a9871d0e2e)) (q (w 0x35e40f581ef19d9 0x36d443b4ced93ba 0x6bc0d187a49b6b 0x68c3ef46c18d82) (w 0x68c3744e3f90fe 0x1b040cb81471c83 0x390672087f89c87 0x16425d3c67d174d))) (q (q (w 0x13e43158019008a 0x1c1c48d8953122a 0x1c5c1be837b0d32 0x153c5d7871d0e26) (w 0xea2c8c3450272 0x2bd427b41d183a2 0xd6a4a9c4ab0896 0x29c1038303022e)) (q (w 0x11ac7148ad10656 0x188208bc0f305ba 0x1c6a310c5fd0c82 0x2202722c15102aa) (w 0x75a723c87f0baa 0x6240c680e50872 0xe646fd4e498a96 0x209c2ac86ff0db6)))) (q (q (q (w 0x341c41888371066 0x15c0dd80c5191e 0x152c3348819031a 0x15660dd8cbe8733) (w 0x1bfc28986451039 0x31467487ff1866 0x63402b8a710562 0x323c33483991426)) (q (w 0x13943248e490ab2 0x341c01043998a96 0x33a415888008db7 0x20061278a1314e2) (w 0x22d440085d91051 0x31ec2728e490732 0xe644b18c7a8733 0x1c1c5c387a88733))) (q (q (w 0x113c2a78713138a 0x144c3228e089003 0x23b46a784b91002 0x20a67078649104f) (w 0xac4036c42b00d9 0x284c1ff80591792 0x153c389870709f2 0x20c60968515049e)) (q (w 0xa5c322899311f1 0x47a419c5d51426 0x2f2401c848703a6 0x12ac5388b5b08e6) (w 0x391c419891101da 0x23b470688310962 0x13942a586db049e 0x20a41cc817b0016)))))) (q (q (q (q (q (w 0x20a62ea8d008733 0x284c53882b10019 0x20c612785d511ae 0x284c53882b11a31) (w 0x1b6c1278ce91062 0x383c324839909ca 0x17c42bc88e88733 0x271439685b10f52)) (q (w 0x113c2a787130e2a 0x382447685130c02 0x12e46a745b19a9e 0x316a2d8c5b11063) (w 0x20ce70488ed0a26 0x20de1d782971be1 0x1b5c4c38d491c11 0x12b422f8e47106e))) (q (q (w 0x3cc41984b10956 0x33b43228e1f065a 0x19241cc84e5104e 0x2b1434e43999c1e) (w 0x26e241bc4b9104f 0x35c068813914ee 0xf42ea880b0fc2 0x29de09c8e3c9373)) (q (w 0x6344dc8b5b8fbe 0x113c2888837018a 0x12e470588ed1002 0xd0c602480183fa) (w 0x26e609c8ade906f 0x26e43ef4c058fc2 0x26e60628c050baa 0x2f1e47c8db1178d)))) (q (q (q (w 0x12ac2c884d90f35 0x4e4567844b08a6 0x224c46b88d51016 0x13c395829088a7) (w 0x2fc1cd81770cca 0x164628685151c1a 0x3134006861908a6 0x154c38a874f178e)) (q (w 0x175446b842b168e 0x144c300865a978f 0x7540b9465b8702 0x136424683791402) (w 0x16e42558a8f06d6 0x152c5678b070896 0x18642c888d30272 0x196c7048c4d001a))) (q (q (w 0x1c4c38a867d0e0e 0x10ac5a385530e3a 0x2f1c46988e90872 0x2d941038c730272) (w 0x20044b1800b1372 0xe6470586db09ca 0x322c8c8ed1c8e 0xe415881230692)) (q (w 0x2ca232dcbc90522 0x93468184390692 0x11cc24382070cb6 0x3b44b78e3716ca) (w 0x175446b879b1403 0x2ca626384b10016 0x2ca44698a011221 0x152c40085910962))))) (q (q (q (q (w 0x139436d83990016 0x76c2d786ac8b23 0x361c1a18261011e 0x246c1d58659176a) (w 0xe0436c867d0e9e 0x1c7438a87171706 0xd0e289854f1c8e 0xc3c25c88019c12)) (q (w 0x9ec01e88009403 0x24442ea879a9003 0x254e09c8952978f 0x1f82602c5d50fbe) (w 0x2f1c0768c0512a6 0x12c44b1854b0a26 0x7f44008e09098e 0xf41878e0b1402))) (q (q (w 0x1b6c320827b0bda 0x35922c8c5910732 0xe045a44801856a 0x1f824a9ce090c02) (w 0x12e42ea8ccb14ee 0x113c2c889e31c16 0x2d6a53bc39903fa 0x278c2278a771996)) (q (w 0x12e42c88e0b11da 0x29f253bc39903fa 0x18943148575065a 0x1c4c38b872d1236) (w 0x21c428986010a9e 0x391a2bac86710da 0x23b4079857512a6 0x29c416987508aeb)))) (q (q (q (w 0x117c70680b7014e 0x10ac22983c90a2a 0x235c665896f0fc2 0x391c62680f30baa) (w 0x346463a874088a7 0x12ac24680a705a6 0x25bc21583c908be 0x382c476845311a6)) (q (w 0xe642ba8c4d04a6 0x164467680f309ca 0x28e2169ca770db6 0x391c28986010702) (w 0x25ca229c32d1c12 0x12b4272845311be 0x3462229c0f30962 0x2f1c1a485759052))) (q (q (w 0x81c7058453189a 0x117c0528e3119ea 0x3cc16984c71c6e 0xe642a58a7719da) (w 0xb4e27286db0b22 0x1c1c58383ff0cd1 0x153c66587130fa2 0x2b3a229c8890a26)) (q (w 0xe0409e8b49195a 0x15747048a011b62 0x9ec2ea88298bda 0x278c16e845303fa) (w 0x19041cc85911c16 0xdaa4a9c6db05a6 0x20a433e813d048e 0xe042a7871d1402)))))))))) (q (q (q (q (w 0x114c4a988f10a26 0x9ec0fe89e305ba 0xb4c70586410bda 0x4f61cc85910db6) (w 0x4f208bc11719d9 0xb4c08b81fd0972 0x45e1cc85910db6 0xb9417f82fb0cc9)) (q (w 0xad4103828c827b 0x45e08b8e0e85a7 0xe66476897f1c11 0x482229c64b022d) (w 0x116c5a34591838e 0x175446b88298cd2 0x23c4469882891e3 0x9d40bb48298a16))) (q (q (w 0x340413acbf104ee 0x1e6c6f180af156a 0x9d400748f18baa 0x1e646f180af156a) (w 0x1d0441488f111a6 0x149419683451c1a 0xe041cc87630a1a 0x1b6c7238e0b11da)) (q (w 0x3824272811708a6 0x102c27f882884eb 0x33b45e380ed1c6e 0x12e426381fd13b6) (w 0x13942a582750962 0x28fa13ac453022e 0xdfc1b544538e5a 0x45c321827489ff)))) (w 0x383208bc1170c8e 0xe647048e47071e 0x9d608b814b189e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,117660227911766),(16,1425454),(26,65288746528717261354746001),(29,53198934889711963091337350),(31,11843327642267988451354),(36,156547503123621811077211596800598703620128),(38,544755279439118145865691332752),(50,41875225666782005104206695762565955729),(51,9334975834338937225364),(52,837766299459616903),(53,918845935957803149),(54,1085462078666440845),(58,163421989087055435124835434502),(68,58654213782778251633642296189116481565),(69,11584893080700599877643),(70,14564114486),(71,52174511276858908223245567086349860904),(74,8117414157133615882380),(85,6715331001493094449206),(128,963870386419859607),(130,968382784086392978),(133,4612122915974116999197),(139,614087779472378416523222196256),(140,132502896558225),(141,136904701657289),(157,122407096840672632358789126),(158,76473487377727441545355410),(167,707150362641645626),(175,981886983952629915),(176,11437801016020233928726),(193,5866771764703841624203),(203,6899780415183403876385),(208,1585320401054195729),(212,55314223010119089190862881),(230,1026944424863801489),(232,4543695556892516926407780821205126),(238,2028404386284037923462673126735878),(239,1139536065151606929),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(254,14362820694),(258,10847144907794660253702),(260,96768768680071),(263,1040455771018895529),(268,819750800968704134),(269,599232499111764944048062873734),(270,1035927981128999046),(271,1035927981531652230),(275,1080987070703943824),(279,1026942225236975816),(282,1117024664487215319),(285,900821639964467334),(292,10994736874783114616842),(296,102266259734699),(297,102266125508746),(303,6530584301838933622816),(313,5111711970866114490478215791067284),(314,23021416409797889665353173992481800817308450095136),(319,3288653839),(322,19647258443764787920977935),(335,279794095952418218034696757270),(336,1080959577744744497),(338,123616834470152191827386402),(342,2271877479334687806636249575604240),(349,1085464828653699240),(350,131953275027600),(351,75264487681039784630943883),(357,1338782651207984607975840436797446),(358,1044962122311000233),(359,11289920815357093109778),(361,1085468127255675049),(367,837771247530205330),(368,1089973376620331187),(369,1089971177462849682),(370,1089973376486105234),(371,1089973376620322962),(373,127005875372207),(376,14757908718808822603794),(377,114859759342597481028821024),(398,136351858450599),(417,2564755859121368001637882087409394415632121866),(419,2434136759790973803798492227059736),(465,138551150198940),(466,9335151509361906786461),(472,309521584070535900715809177632),(477,1121515068766748853),(478,14794739153262386675778),(479,14631379082),(481,9298280542513911234761),(487,1468229558448218118),(488,123709488177302),(491,130307430449352),(501,15532626932808100134920),(503,1035947225669755014),(504,127008761258150),(510,1049431081818857606),(514,1486246156249423882),(523,121510666264714),(525,15385102504420222361626),(528,103916131229862),(529,9187564041576979857568),(541,132506453811412),(545,14362722390),(550,4685689757393031021134186086137887),(552,36574286124867380446691360),(553,1670901989187977272),(554,12470404365078758055954),(555,9187573055923462897889),(556,12470512453668838203410),(574,4612122915974116933661),(609,63145348290970494991996903881989120026),(612,132506453704849),(620,1026940026482163865),(623,1085492869623128217),(625,1121521666642092236),(626,1966310),(628,914332990683046054),(631,16107618358),(634,29319845736436971077894170),(639,11584848044703789326362),(640,73148424797396405465604246),(654,123315045737123898500644930),(660,1026944424931451080),(661,13872496542762007986201),(662,117570471193471488694116358),(664,1026942225773822109),(665,8301994203254759858316),(669,1026944424931295389),(673,126458870366255),(674,1135030266232520860),(675,13288824971),(676,9039918025895102906524),(684,824246153520562329),(685,1982691),(686,1884387),(687,133056142303399),(688,136355079839911),(691,13429734148749316948012),(698,126455918198952),(699,117570471175457090184601610),(701,170980568399904),(709,127558852731046),(712,65288783368158364753363089),(714,931039717331005828323848421448),(716,1085494518957547718),(717,9298244507665215881385),(722,1080992019110232232),(723,9150670557827942449320),(724,1117024664621220008),(728,623994928298384454367843147808),(729,3732416480631746550397719739105311),(736,93696068076206599713513494),(737,118211795427475),(740,963817603619627039),(741,131957301805227),(742,138554371571884),(751,36574175444400737622622240),(753,1121530463137489065),(762,13651113095329869389874),(769,3579078213603831447581),(771,297140974714950986839901093940),(772,4125806661722910743014263376384913609589063714),(773,1139547611231748280),(781,1135043461982863540),(782,1117027414004367540),(783,1135041812513849524),(784,74962366951659658565591218),(809,10551929453568162258958),(813,22016410991286557128180881061402050336618215202950),(815,37783211917454912755327005),(819,14351864145614343323654),(820,126458200146054),(821,14499438098204019736582),(822,37783211921949165929889821),(823,14315123789751604543522),(824,2312442300355490579888528234397714),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,309521584070576447955929595929),(829,3514655),(830,3547451),(831,11843201539279130345503),(832,309521584070549424160954171448),(836,3547417),(837,3416349),(838,3514653),(839,1116992773347090489),(840,3383583),(843,1121530462063755417),(844,3547423),(846,12618090910408166268950),(847,14647165183078376472610),(848,14794739135668052885538),(849,127008761110663),(850,7896026205551489368087),(851,102816082608267),(852,3186983),(854,2150183021712667094620374800023562),(855,3350827),(856,1103507267192979656),(857,3186995),(858,1585333595798167584),(859,13651153631026661179442),(861,3449143),(863,3547447),(864,86871888371745),(865,3383611),(866,3416379),(869,14020088512500852293692),(871,80273610948675),(876,3547457),(877,1884334),(878,2028448957264014187361744988487686),(879,3318099),(880,12876277769596593307714),(881,1139547611366039780),(882,9335079445721628868768),(883,15052993570294320398402),(884,711649014735487006),(886,9335174032309725266120),(887,1035908187906162790),(888,2711851),(889,3187027),(890,74960116147105199498666038),(891,1089951383434608754),(892,1121528813668999321),(893,1860035030454681622),(895,284755528881373903497283764246),(896,3514711),(898,1080944184179867760),(899,3383643),(900,2842911),(901,3514715),(903,1044962122311065775),(904,6899798441129537486876),(908,1589839395187032124),(909,1116972981198831736),(911,80273610948714),(912,55314075418151553732362264),(914,64684431147823790384267350),(917,1941681),(918,3383667),(919,3416435),(920,287236849089221411937397956634),(923,74961998039301128099004582),(924,1026942225639629000),(925,1040455771153162409),(926,26296350451642499535708185),(928,8929061902373466005673),(929,123705729720474),(932,9187505493132220924064),(933,1121528813870399703),(935,3416445),(936,1026919683100868776),(937,19647258443769736931311642),(938,11806208973589243494429),(939,2535600816705977672617048215519264),(940,8966203114341933973719),(944,4464634531228745654297),(962,684627416971264024),(979,720663362091008147),(980,12618090910408166268998),(996,1425553),(997,11678236702),(1013,4464634540575601393696),(1014,15503802503),(1016,819735405792378934),(1018,837749804301860922),(1020,80273610948672),(1021,86441553801710807428620317),(1022,1135034664882667692),(1023,963869287847886934),(1024,132503433502889),(1026,1008886590141939808),(1028,1843374),(1030,1292583126337929242),(1032,123617277192009961460531234),(1034,9187573055923462799573),(1036,87971601817739),(1038,1135006073687965820),(1039,123707608785053),(1040,127558852403335),(1043,34760196392146838866886678),(1045,284753715345052483775252078606),(1046,6752224489640446550161),(1047,127008022683795),(1048,1035945570160353369),(1049,5111766452616934247693971297337376),(1050,1396207697464320022),(1051,11806461178465904492561),(1052,27808651550416138681237526),(1053,1089990971155439762),(1070,9150593984536695742522),(1104,11806461178467179749408),(1139,720663362091032723),(1142,16242229362),(1155,15302631641),(1156,1654985),(1157,16108011694),(1158,2629919),(1159,1445673074652561430),(1160,9150621011629736509529),(1161,1292568831210160160),(1162,10551947470165694996502),(1163,1950155949793017888),(1164,1292568830941724704),(1165,3449209),(1166,1697892797673570336),(1167,131956832206944),(1168,26599578134303431016497166),(1169,3088737),(1170,50478224155869445255217178),(1171,4464634536726706454560),(1172,1544788004408139807),(1173,8486484160886587252763),(1174,157786428866592),(1175,3088695),(1176,13872496542762008059929),(1177,2892091),(1178,1589803657770385434),(1179,100615380738099),(1180,74962256293719262832951494),(1181,127008895590550),(1182,15302557841),(1183,91819959640199),(1184,8855419025868775497821),(1185,86441553801713007995387935),(1186,708131022280062442320593084447),(1187,8855139778499468304443),(1188,131956428562528),(1189,9150404801458388541468),(1190,16108011584),(1191,111830250545370408986271794),(1192,10551947470165694996494),(1194,125358889926854),(1195,123155906691105),(1196,131953878458426),(1197,896295497529737232),(1198,981894127019573334),(1199,123705729663121),(1200,282280554095039643588122443794),(1201,118209782210714),(1202,11437526296992653131814),(1203,108862389870731),(1204,11806479192865622130736),(1205,11806713413031996907552),(1206,132506722082992),(1208,1035945575462789271),(1210,2629947),(1211,1445688469694595114),(1212,309514328670813196232205615135),(1213,68308736531263476317208622),(1214,2398346971400487747601),(1215,309521584070576447957808676896),(1216,123709487833241),(1217,963850593868234838),(1218,55314591967526261657600136),(1219,3514721),(1220,2892097),(1221,176478126571552),(1222,160949132097927575430135726094),(1223,157786428899360),(1224,3121473),(1225,309521584070549411513952895005),(1226,9298276025712023183453),(1227,1589821252104241226),(1228,2842939),(1229,2580767),(1230,3579082717203458818077),(1231,1134987379708313724),(1232,6862904954082770862138),(1233,139103523578077),(1234,1139536065151565984),(1235,15302664404),(1236,125359426838681),(1237,1139536065151107225),(1238,1139536065151606984),(1239,29319845722916825407553568),(1240,3383607),(1241,1121520014622711961),(1242,2629943),(1243,19647073926779507122053142),(1244,569500176212503313763822690336),(1245,2810167),(1246,1292563883072208918),(1247,3449175),(1248,2810143),(1249,26599578080260235488083990),(1250,3383639),(1251,3088727),(1252,2547999),(1253,1117010367546572857),(1254,1040432131183337622),(1255,9150593984536427307062),(1256,2892119),(1257,1117015865104793657),(1258,14315123807345938333762),(1259,1013412731167121555),(1260,136354877866091),(1261,986407080079843475),(1262,7932924190700526944280),(1263,102815008735371),(1264,18136064262251954405949466),(1265,126453636219014),(1266,16107405340),(1267,1139543212178546909),(1268,3416411),(1269,2842967),(1270,41875225666765077449196669880588877850),(1271,12765664863547799822362),(1272,138553565610096),(1273,1139547611231748312),(1274,16643981359),(1275,10604126238),(1276,16107421726),(1277,1044962120432017583),(1278,127005875364010),(1279,1134992872366907451),(1281,8929061886975671803965),(1282,102810176348224),(1283,12482723887),(1284,12483674170),(1285,309519768837001462063827255318),(1286,19647110820264355939139598),(1287,65289927187904618030137497),(1288,8265123215508995563547),(1289,102816149790859),(1290,119861331779735),(1291,972895731307430035),(1292,69823878608786598065922194),(1293,1966183),(1294,16711983288),(1295,1080987070435475600),(1296,1966254),(1297,1950089428668301334),(1298,15033172015),(1299,15033811040),(1300,1135030266030686301),(1301,131956429463696),(1302,94905289007702009469853725),(1303,11806208971939372072977),(1304,14631354506),(1305,5050916748228279694518374927663136),(1306,716158662750707862),(1307,1715907196183052320),(1308,37783211921949166198521888),(1309,309520072027714081350872203293),(1310,3039543),(1312,132505379643537),(1313,2028404384168011861222355525255174),(1314,1693481561117065272),(1315,13872496542762679066649),(1316,9298275992726473170974),(1317,8080390061846948790336),(1318,136346555850807),(1319,4464580488031405129753),(1320,102266461053066),(1321,102266326794378),(1322,1116976274834137143),(1323,19647258443765338347929626),(1324,1008903634115854488),(1325,1116994973847191595),(1326,34758831188952051053969430),(1327,6863008486290155315225),(1328,11806925066270960648224),(1329,132506453704908),(1330,11806461178466844147744),(1331,11744403495),(1332,711635265403674654),(1333,1117027414004408500),(1334,10671570967),(1335,12685009069),(1336,11745444009),(1337,11585073225236054728730),(1338,1103514963975757970),(1340,14905428604010761609222),(1341,14020088508102268911676),(1343,136349642858551),(1344,91819892490375),(1345,8412728725739308417174),(1346,15503909066),(1347,702630265642000443),(1348,94018982895755),(1349,118211594215559),(1350,1026942225639637192),(1351,8412710711340798935190),(1352,1026942225505468566),(1353,1080963428250878096),(1354,1103507267595632840),(1355,1026944424662982860),(1356,118211594076295),(1357,127558852468871),(1358,8929264565456209174663),(1359,69521167570066619963170950),(1360,3579060201954503745561),(1361,9298280542513307254996),(1362,1049465168759963816),(1363,123709823721632),(1364,16643981415),(1365,60149926284050915914342432),(1366,123705729695889),(1367,136905573990569),(1368,284753715345052498618726211606),(1369,10551929440923711389721),(1370,828762948898070675),(1371,3579064684661128249358),(1372,309504657042854804172140847118),(1373,15503794342),(1374,1292566082363932698),(1375,188022327369750),(1376,26296202859679909463449614),(1377,11806479192865420607517),(1378,188572754444320),(1379,3579064714900315308054),(1380,10551803340134145040406),(1381,74962256293719262833090758),(1382,127008023134358),(1383,29319845736440270149648410),(1384,1094493471136735379),(1385,87421443293329),(1386,120407261962397),(1387,9335174030106943537182),(1388,1121528813870399686),(1389,26296202859679909463449626),(1390,16926990841650492131721238),(1391,3579064684661128249366),(1392,26599578080272879938953242),(1393,127000640020519),(1394,309517654212968340240143351840),(1395,1121530463809020120),(1396,127008090284179),(1397,1094475876803010707),(1398,94018647244934),(1399,11437733493362508881970),(1400,127008090284242),(1401,12987485177736650776608),(1402,190771777732640),(1403,10551929453568162258970),(1404,1589819052812550166),(1405,1121523315976634537),(1406,11812519982),(1407,1121523315976364201),(1408,226505905635416),(1409,127008761045127),(1410,1121530463808970968),(1411,12765561280205473407007),(1412,3579082729849721765910),(1413,1121530461929537689),(1414,11437373169657520209951),(1415,73752592536779443454320793),(1416,3579064714901120925728),(1417,136904500322521),(1418,227808473501008997628787286042),(1419,9187573055923462873301),(1420,1292583676697788442),(1421,1292568831210225696),(1422,284744042757759830836367278102),(1423,309521584070549411513952870417),(1424,12618009843415447429145),(1425,12617969311018800898073),(1426,2271889873848535090615370251567138),(1427,13651113095330674655303),(1428,22107899801188280308345673132255136871301266546777),(1429,10551929440373620023313),(1430,1135041812513890484),(1431,5801313897086969774706298305372182),(1432,118761685434451),(1433,7708108006276379231926934898696224),(1434,86446239585456102966550550),(1435,29319845722916825407553565),(1436,76171514204269013099806900),(1437,1139536064882999453),(1438,8929206035155875692742),(1439,37783211944479808718897181),(1440,111838699131638170830815282),(1441,132506990485680),(1442,1855580357618237472),(1443,16175104212),(1445,100616052662425),(1446,299610809352780439751368302624),(1447,29319808829428677921341469),(1448,3579082699059637731350),(1449,981904030141407378),(1450,828762948495466634),(1451,614471),(1452,8892357587952868188320),(1454,1441253589946695712),(1455,4612172460519632371744),(1456,4612172460517417549853),(1457,70126220951324129169359015),(1458,8929061901822569136274),(1459,436896997308620825),(1460,1121521666105204940),(1461,111611974123661),(1462,1121521666105114777),(1463,12765561280206010277917),(1464,623997044361412295409798979800),(1465,11806479192865622130720),(1466,116009685147786),(1467,11806479192865622065184),(1468,1139547610493149365),(1469,1135044011469701289),(1470,842273746773524627),(1471,1121529912375042229),(1472,1121523865061089449),(1473,309514329630174497402702397472),(1474,1035927981598785670),(1475,1558296054712647751),(1476,5050916748228279694518374927654944),(1477,176478126538784),(1478,131956025942106),(1479,235851754438688),(1480,1121530462130856089),(1481,1094493471136465043),(1482,6494033124652764766344),(1483,87421711761553),(1484,118761685434503),(1485,127558852821207),(1486,37782510941170765541015584),(1487,29319845736440270149992480),(1488,9297978754048064987190),(1489,119860056170634),(1490,11812552750),(1491,15975673097578183352346),(1492,125358755201159),(1493,819684821210177553),(1494,74960116241692341310070841),(1495,4464548965583463874585),(1496,12214255663),(1497,123615100291544634567647238),(1498,11806479223652350337056),(1499,117269494144196338226946082),(1500,37781330205425513064038426),(1501,122407096840658888262115334),(1502,15436529718),(1503,8117409665079062012051),(1504,13651153631026661310546),(1505,29319808829438023770046493),(1506,819708462119526425),(1507,9150621011629736402968),(1508,132502896590993),(1509,470969905621178990970151087914569603039238),(1510,87421510426771),(1511,14020088509751536091179),(1512,11585037204685372932122),(1513,132506788946086),(1514,132502896615594),(1515,120407194804371),(1516,1121528813870342342),(1517,15100985398),(1518,1049465169229701254),(1519,1040428282691272873),(1520,544755278406032920444406988938),(1521,436899193714614286),(1522,1008893188419747873),(1523,14698463371),(1524,1103514961828012178),(1525,5050894460773731803735194545209366),(1526,972895730300936330),(1527,571996609764109550677930729494),(1529,120407194779795),(1530,128108541108394),(1531,98416425255046),(1532,8486340043504388104326),(1533,102266326794395),(1534,1040432681274695830),(1535,96217066455174),(1536,125358755274887),(1537,8523413684433464967302),(1539,118211795402887),(1540,968361891486474387),(1541,968361341193633816),(1542,127008761372838),(1543,8523413693779313803398),(1544,111829918476942290041921591),(1545,11437499272096421175334),(1546,15369691238),(1547,284755528844466903999347687453),(1548,96718677547955175890878481),(1549,963870386017198219),(1550,8855477610053501239440),(1551,11806208971389213605905),(1552,133056410730662),(1553,1121528813870399654),(1554,1085493968396435590),(1555,125359426871453),(1556,12617969311018801094687),(1557,716156463526002742),(1558,15436914801),(1559,8855274911783164182555),(1560,12987070831177165439005),(1561,1089970077414260850),(1562,87971601784967),(1563,8412526042313250930856),(1564,128106460790951),(1565,56826413423925238221193362),(1566,810742502202261534),(1567,98967590600768),(1568,1135039612819210412),(1569,102815008735379),(1570,102815008759955),(1571,132502896615590),(1572,6752197464743073595422),(1573,995415378779332754),(1574,9335169526511208620205),(1576,8264857502583775559738),(1577,123705729687702),(1578,9150287705671201398812),(1579,9150566928848098377817),(1580,8265123232005697019962),(1582,37782510941183411468107802),(1583,9187519004480523149459),(1584,8412683687543608770707),(1585,56826413423925238221193367),(1586,102816082608283),(1587,995390085313699978),(1588,127005405601927),(1589,127558852501670),(1590,125359426797713),(1591,96768768532615),(1592,1425515),(1593,100616522416158),(1594,12416573609),(1595,1121528814205984944),(1596,9298140884736309698590),(1597,15436333086),(1598,9335174027362191507637),(1599,1121523315976298665),(1600,131951998918686),(1601,10603585566),(1602,8043694749126906568850),(1603,34760011924705551143452694),(1604,9150548930945954291766),(1605,136355549880488),(1606,1117015863091470423),(1607,1117015867252736089),(1608,986380138286637190),(1609,1103483076057931942),(1610,1008889886528970839),(1611,8929233021562488823895),(1612,8929264565456276480169),(1613,76473561182720885484126380),(1614,15637799081),(1615,7932888169051206008966),(1616,130305752514731),(1617,87421443252359),(1618,133055538454729),(1619,11812593703),(1620,67703092917227861448065046),(1621,16175112368),(1623,614091105974070521880817033383),(1624,824246703410618515),(1625,1094475325906346131),(1626,1035947775425069190),(1627,1035945573516140678),(1628,702614872478982169),(1629,96768768565387),(1630,9150666051479267508390),(1632,824254949747777674),(1633,1121523863249158325),(1634,1121523862846480534),(1635,68915413334124902462079110),(1636,1116991675178483832),(1637,100615985512595),(1638,9150675063626660118694),(1639,9298249001915302977622),(1640,1085494518957351078),(1641,8966135550450710519986),(1642,1134960438653182016),(1643,124806650757288),(1644,74962256293718160435437736),(1645,8412557571359201657000),(1646,1026919682631073959),(1647,1135041812513841332),(1648,9298249016208954138736),(1649,9150566931049000927325),(1650,7859263338288086687922),(1651,9150404784419448447030),(1653,68915671629080378624761991),(1654,9150553435094935224454),(1655,103367622207080622914215958),(1656,623997043402050974995499638963),(1657,6936818046012461760659),(1658,968375087236792467),(1659,1040432681274720431),(1660,1085494518957400239),(1661,1090003616478453935),(1662,11437499272096421175318),(1663,824246153117777944),(1664,98967590600810),(1665,1026919682631098536),(1666,828762948898177171),(1667,1884207),(1668,981870484633411611),(1669,75264524642109965081100456),(1670,96768767647783),(1671,963870386016215063),(1672,564568365803622983227350941789),(1673,74961665921321318558793817),(1674,711654509138894875),(1675,6862891406993494630427),(1676,1035926881885814886),(1677,11437373169657520111647),(1678,11806208974138932191257),(1679,968367938397724810),(1680,9187311814154826997899),(1681,131956428595296),(1682,16107962464),(1683,2398328957001978265617),(1684,16711983320),(1685,65587804796810836253736992),(1686,102816149495854),(1687,6936696433977169379421),(1688,11409891374),(1689,708167595791306957865349406752),(1690,122408351372412926619615298),(1691,14020088509750865256508),(1692,1121528813870096557),(1693,16107003968),(1694,6863017558368784269427),(1695,9150666051479267565734),(1696,102815008792721),(1697,14362222678),(1698,7896048723000072126550),(1699,15033311328),(1700,1585335794821455904),(1701,9187527987483609186358),(1702,524335),(1703,15436791894),(1704,1040433780249149575),(1705,100617126535303),(1706,309519770017737215563647942678),(1707,102816082665617),(1708,711652309847171095),(1709,1121530463808970936),(1710,1121530462734844057),(1711,76171514199765414411894955),(1712,127005875322926),(1713,8892294512816187367510),(1714,100617126535337),(1715,15975398314228970872870),(1716,10670530583),(1717,393702715667657787947958591520),(1718,100617059377297),(1719,1121530462130839705),(1720,11806749408842458857489),(1721,4612122900030191558685),(1722,37782510941167465194053654),(1723,9150404794861318774800),(1724,828762946549137542),(1725,9298140877039728304144),(1726,9298239962829606625341),(1727,8855419025868774957083),(1728,12765583798204147130397),(1729,86742825904327641916506138),(1730,37782289463144991374442527),(1732,86742825899817444212711450),(1733,1121528813870317752),(1734,8043744286519219970071),(1735,11843201539279130247199),(1736,215421213946507966182341214239),(1737,240186664156269352916145717279),(1738,5571353610003822141466),(1739,20771215915288153484462613428554760226),(1740,1139547609419653304),(1741,66196547657538609962229900),(1742,55617266144289887205113992),(1743,1094492919233421465),(1744,702640713217089569),(1745,38219077793270734001204855832526061600),(1746,1121529912375025817),(1747,113643491624268673533354039),(1748,8154420235271450837128),(1749,64684505060910222651138134),(1750,1080962878159519856),(1751,1135039612819316912),(1752,1135026959979126877),(1753,15435563055),(1754,981870487184056384),(1755,12765628834200420605963),(1756,684626314707599393),(1757,1026919682966642856),(1758,10551974491763392094230),(1759,5801363422547628973613459480379424),(1760,1080947480969617441),(1761,83569393541151),(1762,711652310518341665),(1763,711654513232846881),(1764,9298275989428407902297),(1765,9298275991627162722397),(1766,9298239962829606887517),(1767,9298122867041077305433),(1768,8855139800492855271457),(1769,66497856833785376934101131),(1770,708167595791243854139286085654),(1771,8117553796212875042955),(1772,11584825526706189361181),(1773,127008962789574),(1774,9039994594235728462039),(1775,127008090284182),(1776,1040455770616176806),(1778,8855401009271242760281),(1779,1008923974476578905),(1780,7896044216647773003834),(1781,120407261962379),(1782,100616052662407),(1783,87421711687819),(1785,824252750724522122),(1786,1562782060006227994),(1787,9298167937122211668057),(1788,67705712670180088998838368),(1790,8117553800061904306330),(1791,8855148809893817745441),(1792,8892357587952867737753),(1793,188030850195478),(1794,963853891262038105),(1795,842273747645841542),(1796,16913318012),(1797,15436562490),(1798,15436316700),(1799,15436824666),(1800,648576623611994127),(1801,8264843959342521901081),(1802,9150593952648576835612),(1803,11585118260681968443421),(1804,9150666047630171045977),(1805,9150566911255912357917),(1806,102266326564903),(1807,968376736571383955),(1808,896269657999400985),(1809,8412557569709665771688),(1810,986380138353778822),(1811,111612242813067),(1812,1094492919300546707),(1813,86871619936289),(1814,648571676950536217),(1815,837753100084658209),(1816,8929174493463661822102),(1817,16108011632),(1818,10671570977),(1819,7748470262960195641433),(1820,55314223010125689078906904),(1821,55314075418151553731903512),(1822,4665484087679292375581851732148250),(1823,1035914782559707169),(1824,5829828728713110102049),(1825,56523111936245023673950241),(1826,9150427321111833264248),(1827,1884224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2532761,get4 s2532761 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2532761 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x383a1ccc5b11c1d 0x33b470f832d1066 0x1e3213ac2750732 0x37243cf8e151326) (w 0x20c425580ed0f26 0x14c0a58291052e 0x12c436d81170a96 0x12aa2d8c275098e)) (q (w 0x45c2d883990e42 0x9d426384b90962 0x38244c98e0c8733 0xa5c7238e0f11da) (w 0x2774029814b0522 0x131c1cc80a308ea 0x193436d811704ea 0x56c0ae89e284eb))) (q (q (w 0x391c23e8e0c8733 0x8414882971c12 0x16c6029814d1a0e 0x383430089ff167d) (w 0x23b47048e0b1c8e 0xe642d889e30292 0x74c1968a0e8b63 0xe042928bc91472)) (q (w 0x38345e380210c02 0x23b47048e0b1c8e 0x14c0ab814d1a0e 0x12e40fe84c70a96) (w 0x7f44ed89e30962 0xe642d884b10972 0x9d608b84e504ea 0x9d21ccc38712fd)))) (q (q (q (w 0x33b44c145b18c8a 0x2d3c14b82908e43 0x341c7058e0d0042 0x58c0298e471c1e) (w 0x278a0b1c5b1022e 0x58e08b81630282 0xb9409e81fb0a01 0x1b641d7832d064e)) (q (w 0x1cac4dc85530e3a 0xa4414b86690856 0x341c7058e470042 0x32140b280531c1e) (w 0x139413a811702c6 0x196c0eb41638b62 0x2f240c583c7090e 0x50423982071212))) (q (q (w 0x2d9410d805500a6 0x152c07c87211c6e 0x86e25c81fd0962 0x234c68c80b90cb5) (w 0x3b462688011652 0x341c5e380211212 0x57c642816500a6 0x12e426381fd0436)) (q (w 0x13942a581630962 0x57e2d88275022e 0x383c476844f1c79 0x28c71b812903fa) (w 0x45c0af809b0b62 0x5960ea804c82c7 0x154c14889170e39 0x313467a8253065a))))) (q (q (q (q (w 0x58c6838e470042 0x28404d80a31c6e 0x45c272815f0016 0x19a20afc5b104ea) (w 0x190c0af416380aa 0x86e324815f84ea 0x249a13ac16313c5 0x17f419385ff065a)) (q (w 0x9d4050809b0146 0x57c08b81fd0972 0x382a13ac21b0aba 0xf47078e090686) (w 0x20746cf8dc885cb 0x382c5ce8e468687 0xa5c17283431c1e 0x14c400829117aa))) (q (q (w 0x17b408b830f19da 0x1b6c320827b04ea 0x86e10d84e502be 0x2b44172c62119e9) (w 0x9d410d80a10146 0x191c2ae815f022e 0x6d43ad411782be 0x68c61f415f836e)) (q (w 0x5540d787108437 0x6d471c4275832e 0x63c0d4818b035e 0x6d471d818a8353) (w 0x6a40bd818f0ff2 0xd0e04d818a8353 0x390a0d4c18f0352 0x31ea1e3c6c10296)))) (q (q (q (w 0x45c71a8e470346 0x1ebc0d687688a03 0x10e44ab45b19b42 0x14040d4854b0c43) (w 0x21f208bc4e5022e 0x23ba0d4c7dd0346 0x196e08b85019552 0x1b241d5893706d1)) (q (w 0x84452947118dae 0xa5411b8e228e43 0x11cc54c47638526 0x632414c007180e) (w 0xb54669483182ae 0xf446308a829067 0x23c6243811e87a3 0x35e419580e506b5))) (q (q (w 0x7bc0f581e103ca 0xd6e6ed8aca83cb 0x2ba45f681e71819 0x116c4d3491787b2) (w 0x1cee39d8c98926f 0x1a924a9ca370ca9 0x31456646a59ab2 0x25ce0d5875a92df)) (q (w 0x1d724dcc0f70315 0x2e4a4edc1a70362 0x25cc3c049dd81e2 0x1de40d8879c92e7) (w 0x7840f58cbc9403 0xe3c3008a38941f 0xcb42ff8a38946f 0x287251fc63d0c6a)))))) (q (q (q (q (q (w 0x29de0fd81f506ae 0x161453ec23116f5 0x1552541cd0b0b2e 0x5543824a998386) (w 0x93c5c24acb82a2 0x2ca6206842695d3 0x2ab259fc8db0791 0xc0c0614b4982aa)) (q (w 0x22da061c11f024a 0x173c6d64b5b971a 0x25ce4ed8972971b 0x22025c9ca7f107d) (w 0x173c3ce4b9d9a76 0xcd45f8c79b178f 0x67c0ca875c980b 0x313e2e787e28ebb))) (q (q (w 0x1c2462dc13909ed 0x173c46b4709922a 0x231c0d1888098c3 0x1dbc0db8876990b) (w 0x32b60db87769933 0x1f4265fcc850fc1 0x6463d7878d0322 0x1e6a669c19b0f01)) (q (w 0x2fba674c881036a 0x3244874ced8676 0x32b44634cf59a3a 0x1e540d88770995b) (w 0x19f4047415f82be 0x2e062d18b809b0f 0xb7a6d0c3811105 0x2bd458342df813a)))) (q (q (q (w 0x6546694b078346 0x33a667488c699a7 0x21e43db81950fb1 0x26f40be46c18d82) (w 0x372619f866e937b 0x2c6e1bf8b1b1591 0x36e60af8db910f1 0x376e2e985d711e5)) (q (w 0x220a268c4d11359 0x1a3c1d74947928e 0x1e0c0d387a49bc7 0x21a20c8c19119a6) (w 0x7c42cd495992b2 0xf7c10a858c8b37 0x334e12781e287bf 0x37c63d281ab0ebd))) (q (q (w 0x37ee3df81af1191 0x385646681a30fcd 0x388e42381a30f99 0xc9a71bc297136d) (w 0x1d746f84e3b942a 0xa5c0ff828e8ebb 0x1b6435f83af0632 0xcb41618752851f)) (q (w 0x1d4e1098bfd0656 0x1a9668786a50f99 0x17f2687c1bf0f5d 0x27042504df19c76) (w 0x5f448a8d169c77 0x38f603981809a2f 0x2c146c5830519bd 0x390e02e817099bf))))) (q (q (q (q (w 0x31aa724c30506ad 0x2dda53ec59714fa 0xbac0104e4b8da2 0xd2c64986389c9b) (w 0x85c1ee8c209c9f 0x285e0798a169ca3 0x1ac25ccc0fb1731 0x1ac631e86390b42)) (q (w 0x5da729c0790581 0x4ac0bf427784ee 0x395e11b87409cab 0x324e1a58c931ab5) (w 0x3fa72cc0571509 0x1b7272dc0050016 0x2b32048c4790122 0x184c582447988d2))) (q (q (w 0x39765c58a2e8dbb 0x31c086808502f9 0x61c09f86f6810b 0x60e0c18ca3018f) (w 0x1dea72fc5d311f5 0x6bc3e081b70306 0x68c3f281b50f3e 0x37bc37b4183831e)) (q (w 0x1dec0c180dd01c6 0x6dc3f2879f0f82 0x60e0d181b5035e 0x398607180dd0ded) (w 0x5e20c1c1831109 0x309c3e04e6380f2 0x60c46588df0356 0x232a732c77b110a)))) (q (q (q (w 0x39967328183086e 0x63c2aa88df1351 0x399e0c188cb1cca 0x397a29bc53718d9) (w 0x1dec0c188cb088e 0x2214733879f0362 0x39a60138a529cbf 0x207c0c4809b0dee)) (q (w 0x63c72f802112be 0x6c43bd81a70f82 0x399c3cf819b0fca 0x397e0c188cb110a) (w 0x5c229bc5370aa9 0x397c735c05d0282 0x14dc7328c6d091a 0x69c3f2877b0f82))) (q (q (w 0x399c3cf819b0362 0x63c0c188cb110a 0xd24619418391be 0x39962eb88f49cbf) (w 0x21da733c51309e5 0x6643c64e6d8d3a 0x1b603680589cdf 0x33bc30089c70a55)) (q (w 0x21e428d8d0e8a57 0x274424f4cef8a26 0x39c6109858c9a1f 0x28c2632cc650319) (w 0x1fc2244e738056 0x3dc07887f89ceb 0x39e61648ada9cef 0x13ea73dc7010f51))))))) (q (q (q (q (q (q (w 0x246634e7d889e 0x99c6814cc7801a 0x39fe31c8301155e 0x32de1298005196d) (w 0xd561aa83531a05 0xa8614b82910541 0x149e25f86e10a4d 0x1b86332862d12d9)) (q (w 0x25b63c680cd107d 0x98e131825b06d5 0x27825c9c68f1725 0x72c2aa49e18592) (w 0xb2418d4e818a7a 0x3a1638780209d07 0x18d2372c4410dc9 0x156c57d4e878c26))) (q (q (w 0x29022d1c5a313e6 0x2bee2e383a50c26 0x2d1a744cae70cc9 0x1b7658286dd0ae2) (w 0x1b6a745c2930db5 0x17544634e8d8522 0x261c2a88e8f918a 0xeac7234e918dae)) (q (w 0x10d44ab8e911d27 0x3a561bc86dd0872 0xe7a74bc39d0ae9 0x36645a34e998c8a) (w 0xcb474b8e9903f2 0x1eda74ac6dd1d2a 0x3a6643c88610eaa 0x3a4c723837f1c19)))) (q (q (q (w 0x18e4748832d1c16 0x7e45a386130c8a 0x15d421c843512ae 0x2cec3098e888aeb) (w 0x34a4748c431168e 0x15d636e8e950aea 0x7d45a38613155d 0x345c42f45758aea)) (q (w 0x185418086389a2f 0x345e59a8d169d27 0x154438e86990c8a 0x31454886a49d2b) (w 0xdfc32288609d37 0x211c3ca8a1119ea 0x3a6c74a88790f6e 0x18e424183530696))) (q (q (w 0x3a4c74886431d12 0x7ec30a8ad7168e 0x10d44ab857503ee 0x15c437145758872) (w 0x1e545088cf48ae3 0x3a32508c879108e 0x3a5c688826704da 0x10d43218301155e)) (q (w 0x14342b88e890c72 0x15d636e85751a52 0x30e4688c0051461 0x18d42f4829317ba) (w 0x190c68380210ae2 0x3a360eb818a9d13 0xa4c61b8321074a 0x10c421a84390db6))))) (q (q (q (q (w 0x17a45738b811a52 0x18e41a8834b0c6a 0x1b742ba85711d12 0x3240cd89b68dbb) (w 0x33d60cd8cf495cf 0x922591c4c11645 0x2aca202c4050de2 0x2d244c146f18336)) (q (w 0x227c3ea89d71946 0x21d40fe81af032a 0x260e43a81a70f22 0x275e4c18b970f65) (w 0x275c2e4c5c90fa9 0x50c2e449d790ea 0x260c3d989d710ea 0x6dc43a45c983fa))) (q (q (w 0x227e2e4876d113e 0x1106220853b1c01 0x67c3d9881f0fa9 0x227c0fe88750356) (w 0x15522e4c5c90eda 0x3a44c2481f984e 0x144c2a740338066 0x246648c817e913f)) (q (w 0x330a4c1c3971b55 0x392431e49858602 0x37845ef49d78c6a 0x70c4d54b498416) (w 0x77e0ef81cc9987 0xa526d5c645003d 0x82c1494de1842a 0x2c92700c7ff1ac6)))) (q (q (q (w 0x5543924b25845a 0xa2457383770faa 0xbe46208875052e 0x1c960ff81f7130a) (w 0x358c700824b0521 0xd4c39287909ac7 0x160c01586371ac6 0x1c9645685970b0a)) (q (w 0x2d1a3c8c3051ac5 0x1c943c88d8b0916 0x36ac4518843003e 0x1c966a188a9115a) (w 0xddc63582c315dd 0x37843138d450b1e 0x1b544c189b11236 0x2c7c1d787b30da2))) (q (q (w 0xad43b688751396 0x22741488297056e 0x22a442185c90c96 0x22bc311801f1a86) (w 0x189c2c78c6a8f23 0x272c1d786d51236 0x7c14b828910ea 0xa4a3d9c6230b92)) (q (w 0x11022b0ca310ac2 0x192c2b044418392 0x22a4620824f0c46 0x1ecc00f824b1a86) (w 0x22ac3928ccf0f22 0x1c962ad8d4f1b56 0x1e466ad8b2d1b15 0x1252221c7250885)))))) (q (q (q (q (q (w 0x192422147258a8a 0x16b427c401f803e 0x12dc37344438cb2 0x12ec41344b38966) (w 0x82615a8208896f 0x5412e82f51485 0xebc042810d0456 0x372200ac181021e)) (q (w 0xeb41d582a3054e 0x23ec3d488b8810b 0x220a115c6410c86 0x2cc427b42f58346) (w 0x209e0ca87548f67 0x1c12421c21309c9 0x1392451c1470296 0x236c3b148af97fa))) (q (q (w 0x210c45782d10ec7 0xeaa457c8430656 0xc843b14015802a 0x33342724763915e) (w 0x7cc45783210c92 0xd3c6d648af8ec6 0xeaa457c8af0696 0x7dc3b1490f921e)) (q (w 0x27f42724763915e 0x260e4218324915f 0xc9466d820f09c9 0x156c12588db0526) (w 0x210c45787630c92 0x272e59c863c8ec7 0x3ee07980fb0e09 0x1ea424f8d8d0fad)))) (q (q (q (w 0x21bc19b885895df 0x221c0ca87c2963f 0x1f940c18652965b 0x4e44354b3190a6) (w 0x370c43c4b399172 0x2a142f48e26999b 0x2f3c1b34ccf9736 0x169a5e7c6c50e9e)) (q (w 0x385a2d3c1f10b8e 0xad45ef4d439336 0x35164dd8cfc97bf 0x13046b1c0cd093e) (w 0x36ae0298aa49b1b 0x258c5fa824f196d 0x7cc1a58b551b56 0x2f745e94dab83ee))) (q (q (w 0x10326e1c0051b5b 0x30e454084270a12 0x36b421585e90526 0x36ae2cb8dab1b86) (w 0x1e2c43680cd096d 0x29826d6c85f10c2 0x26c44c386d10aa6 0x39940104a618d7a)) (q (w 0x372649d88aa9b87 0x7a2700c5cf11e9 0x2db46c54e4986f6 0xcd419b879f1202) (w 0x3722732c8df065a 0x372646f80c501b2 0x8a418a835f0755 0xa5401042238446))))) (q (q (q (q (w 0x4841fd8a8c862b 0x1fc731435f823a 0x2a360cf8e3c87f7 0x194a71ec3cb158d) (w 0x33c2731c0d91c76 0x272c2d283c107f2 0x1d421fcc2d105b6 0xb4c14685a58562)) (q (w 0xdcc14a42d385a2 0x1f640cd8ccc99e3 0x34da666ce2b0f2a 0x1d6a4c8c3ad1322) (w 0x30844744e2b8976 0xa419185d90bae 0x82610ce0705b6 0x30861918c2119e2))) (q (q (w 0x14ec21e81cb0e91 0x1ae20c806a8e93 0x21d220ccb131349 0x93c16949a59cda) (w 0x2da45b680fe85a7 0x19143c886da9c0f 0x287416982d105b6 0xb4e1918c21063e)) (q (w 0x11ca3c8cde51191 0x8e41fc4473890a 0xb6c4e589fd0516 0xb4c191831f05a2) (w 0xeb2145cc21049e 0x18e2168c8831afa 0x366216dc83b08e6 0x31e43ec431f89ba)))) (q (q (q (w 0x6a60d488c28647 0xf821fcc55b1819 0xb4c51044a5894a 0x115a145c6450516) (w 0x183c6ad42d383f2 0x37c45bf44578696 0x183e1a582d50c1e 0x122c1f9843b09d9)) (q (w 0x2dfe6558d5b1b16 0x12ec610c0cd093d 0xd0e1a1818898f3 0x58a6ccca6f06ed) (w 0x27f40b14df1800a 0x1fc65d416380a6 0x30de6b28c369cdb 0x2b2220ac415084d))) (q (q (w 0x17bc69b4d439a86 0x27a43a7836918b6 0x254409c86930d8a 0xa2c1944c5b8a26) (w 0x11ac07984ae8653 0x33fc0c544af87b2 0x143b489570366 0x12e42a741b3831e)) (q (w 0xca619483249a6f 0x1b726b2c20d069e 0x64c3b44e8996d2 0x3a463ae87af0fa2) (w 0x2ad2624c0e91891 0x1c54f4ab58692 0x20b609f882c953f 0x2f5271cce3919fd)))))))) (q (q (q (q (q (q (q (w 0x6f47354e93849a 0x137626e8e869cd7 0x241a53ec64514f9 0x37fc6df4e879956) (w 0x76e0ed86ac9b7f 0x36322b2c5651649 0x171437046ad8676 0x2461db80908dc3)) (q (w 0x2bba29bc1bd0a6d 0x188c08b4aef892e 0x2c966948e7e822f 0x5fa0b1c00502c5) (w 0x244e039829d1226 0x28d26c6c0e30319 0xa5c5d24a35828a 0x3a5625c84509cff))) (q (q (w 0xa4a534ca690f99 0x24241eb4e97852e 0x3a6e09787b687af 0x3a763eb894f0fcd) (w 0x13ec27981291a5d 0x16f62de8b609a5f 0x3a7e0058e070d61 0x12ec6e785130f25)) (q (w 0x373e24b85530aa2 0x1e52717ce2f10c1 0x23126e3cdc71c26 0x9cc0b94e139c7e) (w 0x3a866ab802084e7 0x3a8e0c781750d81 0x1f9a70ace15110d 0x2c7c41e4a6994d2)))) (q (q (q (w 0x220c19b88fc963f 0xcdc5b94ea590a2 0x3aa61c08cf49d4f 0x27fc3d6838f10e1) (w 0x169615a85a49d57 0x2b92756c1bd1bd9 0x20643fc4ae58702 0x292a758ccb11d5f)) (q (w 0x2e4c5114a4b82ae 0x1d642a88b690e3a 0x21dc2ad81ff0a26 0x15c2058ccf052a) (w 0x3c4542883f0ff2 0x21f407380f712c6 0x1d66010818d018a 0x2f40dd81130e49))) (q (q (w 0x22146638c1b0c22 0x112c2278a7113fa 0x10342798e9300ae 0x21d4010887d07fe) (w 0x2054443461189e2 0x113c25884b9110a 0x109c1e584a1093e 0x1c4c4e287070c22)) (q (w 0x152c0c785130aa2 0x184643a80c50c9e 0x1e3444381111b15 0x1c9625884bb0972) (w 0x2e4c3258e1d0631 0x36345eb87f89447 0x36345ec8a229b1b 0x109c2058cc1107e))))) (q (q (q (q (w 0x2b1c38e83cb0d7e 0x184443b87250aa6 0x2d1c215875910ea 0x31472385cf1106) (w 0x63c010887d031a 0x294c10a8e468c23 0x1d663258a528e4b 0x5643924a239502)) (q (w 0x24d42a847259446 0x173c21a8882926b 0x2222540c8811447 0x62413d86430c22) (w 0x292c4408a8110f2 0x21e2392c1570e4a 0x220444486111446 0x1c9613d87250c86))) (q (q (w 0x56452581571cd1 0x1c9639281890316 0x292e18d89bb0941 0x21e46c08db515e9) (w 0x6ec0e1818f0f5e 0x292c062896d0316 0x8745cd8875089e 0x7fc0158c390abe)) (q (w 0x109c14a8a710796 0x221441f82c910ee 0x63c0d98eb08abf 0x1da40d687af12ae) (w 0x44c0c441b390f2 0x80c18a4a81831a 0x6ac3b84bd983fe 0x16c62d887b710f2)))) (q (q (q (w 0x21626c6c4db0955 0xacc4ab4eb19d56 0x3ad60dd8ad49d67 0xd9c023825703b5) (w 0x34c5214eb786d2 0x30f2069c33901b6 0x3332521c2af0566 0x10e46274eb9886e)) (q (w 0x2a9c54a4c4f8fc2 0x130a54ac53d1d02 0x18c42fe44c3870e 0xb9456882dd1c52) (w 0xb7423584af0aba 0x241c5b842e595a2 0x2a9e21a89f88c63 0x1d824ccc99914e5))) (q (q (w 0xd446ae4ad1889e 0x29a456187d096e3 0x2cfa714c7a50fd2 0x14e429a89ad185a) (w 0x2cfe21a84e48a6b 0x14d621a842f0a69 0x19141608749073d 0x15b431786650602)) (q (w 0x31b4160439f8472 0xe7c18f82390ada 0x16742cb856d135a 0xfd43768c8a873f) (w 0x582317c1f903e2 0x5865c98de30d4a 0x330c6f1855f10b1 0x73c3528b2e8abf)))))) (q (q (q (q (q (w 0x31468b46ed831e 0x63c37681c90246 0x213c53288f68ddb 0x1d5444147499102) (w 0x1d242e787bf1d4a 0x1aec36881610392 0x27e437686950d22 0x8aa0b0c959031e)) (q (w 0x8ae3ce88fd0982 0x213c47b86ad0f35 0x271411585cf1c02 0x584661855f0da2) (w 0x7c1ac803912b2 0x37841e5842503fe 0x288449c858515e2 0x121426e849309ca))) (q (q (w 0x7c40fb82970782 0x1914132826f03f2 0x63c320855b0c86 0x10a4317855500fe) (w 0x269c13682710cca 0x1c3c272416183f2 0x10a43178161057a 0x1fc320855b0cca)) (q (w 0x10d413682710aaa 0x5840fc89a282c3 0x494181811e82c3 0x4b468a87ac824b) (w 0x2c8a115cd0910be 0x2c640be42719382 0x157e2738d8a857b 0x21dc45e89310f25)))) (q (q (q (w 0x6543df462f913a 0x13043c146ad8fc6 0x27ac5b746ed8fce 0x233244ec44f0d3a) (w 0x6bc3d0877d03be 0x238e47181a70356 0x24c646681b70ef9 0x2f521e1c5ed0785)) (q (w 0x107463b49ad8496 0xb7404d89cc9383 0x117426784aa93d7 0x1e540d7878c9633) (w 0x69c3db4b238f02 0x211c56d87d8965f 0x2e140158d1096df 0x3ac3fc4c2d852a))) (q (q (w 0x3745764d0981c2 0x2b4c0c48bc9186a 0x63c0cb818895a7 0x8c4685419790b2) (w 0x255a118cc2318ee 0x2b560c785b115aa 0x61e0c3813f0ff1 0x1f8a11fc23f07f9)) (q (w 0xff64418779033e 0x21f43b484411cdd 0x1d6c3b9844095db 0x2bb6576819b033e) (w 0x3332657ccaf0525 0x82688c18f1bda 0x34563fc8d4d0e42 0x391a737c3491b75))))) (q (q (q (q (w 0x3454324855b0d46 0x17543cc4d158ff2 0x17544624e818f36 0x39463248e509d77) (w 0x1dfa75ec4b90931 0x253e3b7877d129e 0x3afe0c78ded12ad 0xcaa728ce510db5)) (q (w 0x844518802919e2 0xcae32580051ca2 0x156a678c5d90f31 0x1e40b74e518c92) (w 0xcac5294ec180fe 0x1e72108c0050422 0x3b0e3f18b390de2 0x288254dc5971535))) (q (q (w 0x85c002864914a6 0x341c351855b1536 0x243448a42178042 0x14390490d96e6) (w 0x85e10882168e43 0x33c22d9c5b31169 0x1b6a54dc1fd0976 0x6a449e4cf18422)) (q (w 0x3a4603818f1bda 0x36761a48d9c980f 0x2ec08f848907f5 0xfee5ca826d127a) (w 0xb405d83d509d5 0x241068033006a 0x1b040d48d9d07f6 0x3afc0188c071bda)))) (q (q (q (w 0x34440748217031e 0xb60028ae88013 0x28742548485168d 0x1b0421b8e908067) (w 0x6a60da8e38806b 0x82106c6c306cd 0x7cc54943d59042 0x161411e8cbc87f7)) (q (w 0xea42f08654847b 0x17860c7818a8753 0x2d7a410c9a90aa9 0x5040c245dd8bba) (w 0x26264c48b72830b 0x303c64e8ccf1915 0x22024d4c0f71736 0x308a549c7770556))) (q (q (w 0x2e6a574ccdd19ae 0x9c5d44b5f8bd2 0xf225cacc0d181e 0x32448a4ba9882a) (w 0x335e0de8184980f 0x6f46f78c9f0315 0xf6460a8ba8993f 0x34466c087bc9753)) (q (w 0x3676578845d1751 0x1d5e42a868f0ead 0x38e6660824f13f9 0xa4275fc4bb173d) (w 0xf645184ec584ce 0x5dc02782909d8f 0x173c47b4ec99976 0x3b362e788fc9d97))))))) (q (q (q (q (q (q (w 0x3141d689b50635 0x6240c681ff031e 0x27f447749b5852a 0x23dc4da85d510aa) (w 0x221c14887e7052e 0xd940948a5b0482 0x23ba1b1c86f06c6 0xa362ea828d0426)) (q (w 0x6040be80710a59 0x14cc0318c9a86cb 0x18e21e8c6d152a 0x1bda299cdc910a5) (w 0x12e461849b582a2 0x2a561ee86f694b7 0x6d41a284c71cb9 0x326e6ef88aa9863))) (q (q (w 0x30d440c8e61018d 0xf2c68740c78376 0x343e45d8a31113e 0x192c68786451205) (w 0x22ac64b80c50306 0x39842a580f71a1f 0x46608c81d69cbb 0x152c73080f11a1d)) (q (w 0x2402687ce5d0dee 0xcdc0898e5d9b16 0xc6460d8885065a 0x23ec35f8853199e) (w 0x23b42e7871d1c72 0x23d448188bb113e 0x7fc322864b0ab6 0x39866e180c50d4e)))) (q (q (q (w 0x306c25c81111cb9 0x38e447d8ccf1156 0x156c25888ed0b9e 0x6247308dc311ea) (w 0x343e0c18d0f02aa 0x27f447d8b5f020d 0x156c6e188ed0b9e 0x2c002829111ea)) (q (w 0x343e6878dc3049e 0x1c7271cc3ad1109 0x214c69b8337051e 0x1e7c07080df1156) (w 0x144c5198901175e 0xde448188bb110a 0x26c1bb86450c96 0x378447d86f717ee))) (q (q (w 0x3146e188ed0b9e 0xad4149428f91ea 0xf2c5184baf8416 0x34dc38989c5093e) (w 0xa246204e5d8972 0x24042cb8c231cc3 0x3b1c28988ab1cba 0x1914481864b1176)) (q (w 0x31447685cf11f6 0xa3c12588f50ab6 0xa3e6878dc30306 0x173c2c385e911f5) (w 0xa447a855b11da 0x31be6e18c6f004e 0x232c2e7843511f5 0xc62147c8f5051e))))) (q (q (q (q (w 0x2ebc47d4d0f8676 0x92c47a8c330b9e 0xac46194ecf9b86 0x23d42e788fb175e) (w 0x266c72a4ed19b86 0x37245644e179c2e 0xdac42986c90cf6 0xa4414982410426)) (q (w 0x4ac1c3818f1b86 0x240c3e087e511da 0x14cc5644ed390da 0x1b44120869113fa) (w 0xe1c6e183ad1772 0x23b444282970256 0x1f94481818f1da6 0x38e2299c86d0f82))) (q (q (w 0x1abc3944ac9852e 0x16bc124c2490ace 0x196412c804100b6 0x10d4465456782d6) (w 0x1f0448185250d5f 0x1a2c3a785668e53 0xa4414b83ad0da6 0x1aba2b3c27b0482)) (q (w 0xdac36489870aa2 0x23ec6e183870ace 0xcdc25c810a870f 0x2e2407389011156) (w 0x1f040c788cb03ae 0x23b41098853086a 0x1dec1c38129031a 0x1f040c787290872)))) (q (q (q (w 0x370c299890310da 0x14944ce438791f6 0xa4c14b84351196 0x1f04481886d070e) (w 0xe1e44288fb1b86 0x964020805b0809 0x27a40b5836b09f2 0xe1a020c68b0d8a)) (q (w 0x1304610405b9c02 0x9661a9830c82d7 0x399419b89c11201 0x5f2186c2eb10a6) (w 0x380447d43879b92 0x214c2158e64880b 0x10146e188ed0426 0x1b0c36883ab0526))) (q (q (w 0x2ee41c0829706d6 0x23b2299cdc3110a 0x22146e183ab061a 0xdac36186d11592) (w 0x22ac72c8916861b 0x240447684b918d2 0x12c46e186dd0522 0x261c21a88cb0aa6)) (q (w 0x1a2e06688aa8acf 0x314063893b0f3e 0xe1c73287e50632 0xa4c0ff821310a6) (w 0x370c46f88ed0856 0x2ec76489169593 0x131c25c879f1156 0x154c25886dd1202)))))) (q (q (q (q (q (w 0x2d1c63488cb1676 0x237c47684350862 0x1a4438988cb9b86 0x280c2b386bd1592) (w 0x19922b3c88506f2 0x10c45a38b3b0c32 0xac461988df0bce 0x22145018dc3056a)) (q (w 0xd7418683790ace 0x1014186c5331206 0xc9e1a883268a67 0x23b21a6c34d1cbd) (w 0xd345fe45679d9e 0x32c06c879f10a6 0x364a1a6cdc3018a 0xd4c6c545e7866e))) (q (q (w 0x12c464b84b91202 0xbe44e646198a96 0x2ee60728bfc9593 0x308621380571461) (w 0xf843348057077d 0x30ce2cb8d5e877f 0x1bda5bec21316f9 0x357e6e18c6908f2)) (q (w 0x2d3c39486431175 0x22ac5018619166e 0x3b4447d8b5f110a 0x156c47a88ed0b9e) (w 0x1ca61ae829702ce 0x2d7c442868b136d 0xa544fe81ff10a6 0x23d447685cf11f6)))) (q (q (q (w 0xa5c0c18dc30ab6 0x1f04063868b8f3e 0x60c29982410e52 0x54454a8a308a67) (w 0x277c476818d02b2 0x33ec60d4729851e 0x333c09787c1018e 0x21b42998129031a)) (q (w 0x23ec2ad8dc30e52 0x280e47688f50b9e 0x22ec2058e3d084d 0x333c45586191406) (w 0x3b442ad81830dee 0x23d42e788fb11da 0x4a40c68c6f018a 0x370c394886d0a66))) (q (q (w 0x374528868a9407 0x4a40c68a030016 0x14ce394886d0a66 0x62445d864300b5) (w 0xc34094805b825e 0xa44120818306ba 0x632345c7c11b86 0x370c1478a13136a)) (q (w 0xde446589028e53 0x261c36883ab16e6 0xcd418c86bd1362 0x1a2c0948a6d110a) (w 0x214c394886d061a 0x173c634821311f6 0xa4c0ff88f511da 0x60c6e182910482))))) (q (q (q (q (w 0x632345c79f0a66 0x39cc1494729851e 0x1ca40ac81510dee 0x1ca62998dc31426) (w 0xa4447d82410619 0x60c6e188f50b9e 0x14ce394886d0a66 0x16c29948cb8252)) (q (w 0x1f04394886d1196 0x41a02dc68b018e 0xa4c02b8213150a 0x14c2063cc690016) (w 0x9a40bb85338862 0x1bdc12980af04ce 0x4e43e088bb018e 0xa3c436830d0256))) (q (q (w 0x16c3f2818311be 0x23ec6e188ed18d2 0x1a2e12088f50b9e 0x4e40bb85331175) (w 0x94c186826704d2 0x9040c188df10da 0x22ac06c8e5c84d3 0x22ec76389010a26)) (q (w 0x192c4818c3310a6 0x159c16b8645139a 0x1f940c180af04d2 0x23d42e788fb00b6) (w 0x23b463486f70d16 0x2c5445542699b86 0x60c45d8ec7025a 0x14ce476805b0fca)))) (q (q (q (w 0x36430c8af914b5 0x24042998d5f1156 0x30cc429844b0a4a 0x19144e680a71206) (w 0x60c2b382d70162 0x173c47d805b0fca 0x31a437b868b11ea 0x9a43e08dc311da)) (q (w 0x21b4095830c8163 0x60c13487c10162 0x173c47d805b0fca 0x2b1a058c24111ea) (w 0x22ac1e58dc90c32 0x84c49d842710a6 0x2c14980571432 0x370c46f868b0162))) (q (q (w 0x23b402d87e50306 0x2c647a85cf11f6 0x24ec2138e211155 0x370c46f8057018e) (w 0x9a6476805b0fca 0x308400184f105e1 0x604614801d00de 0x39c434c89c510a6)) (q (w 0x1dec1e5871d0e26 0x10e45b3855308ee 0x237c44b8813168e 0x23b42ad81831b86) (w 0x32c47a85cf11f6 0x152c64b805b0fca 0x1e7c13486f70106 0xe6e188ed18d2))))))))) (q (q (q (q (q (q (q (q (w 0x357c42980c519d9 0x3b1c73884b11202 0x22ac1ec89170e96 0x2c43cf82690006) (w 0x370c4768c690ab6 0xe47a85cf11f6 0xc00ec2911b85 0x240c30c889e8007)) (q (w 0x56c32285671176 0x74120830d10da 0x1a44389882f1156 0x2844e68853070e) (w 0x32ec63486f70136 0xc09481831b86 0x23ec02d87e511da 0x2eea001c8f50b9e))) (q (q (w 0x22ac0f48b3100e2 0x2ff44298b5f183e 0x1b6434c83af065a 0x227c4d7871d071a) (w 0x60c46e88971026 0x156c14b805b0fca 0x22144768ed105d2 0x173c47d82b70ef6)) (q (w 0x144c0018dc311ea 0x12c430c8c9a803b 0x23ec00188ed1da2 0x240a058c8f50b9e) (w 0x192c32288bb003a 0x22ac1a6892d02fa 0x237c14780b11276 0x7dc02d87e50306)))) (q (q (q (w 0x7600188ed1da2 0x240a058cb8b16ed 0x245445d80b10c86 0x221414b8183125a) (w 0x23ec30c801d10da 0x7dc1a688f50b9e 0x16c3f280031da2 0x2d7c455401d91da)) (q (w 0x23b42e788fb003a 0xe001855b11ea 0x134c0b0872b073d 0x762ad8b9b046a) (w 0x1aba02dc07f07f5 0x922001c4050006 0x13e412d804b0822 0x2ddc368870715ca))) (q (q (w 0x188c2e7897a82c3 0x156c4408573061e 0x1cec14987370307 0x208c2ad870f0426) (w 0x2f4c11e424986e6 0x156c1248cf70e1e 0x27f40c188230426 0xb542d241839046)) (q (w 0x32a211eccf705d6 0x109c21a818f0796 0x21d407f84c10312 0x14062878d150a) (w 0x221c02b80530016 0x21f411e834908ae 0xad461f82d5139a 0xa4c4fe8265173a))))) (q (q (q (q (w 0x92641181830426 0x84c124864914a5 0xe82124c1831046 0x1b646f1425b9a72) (w 0x9a61e08b4684cb 0x2fc2147c5cf0f35 0x14f42aa42e9886a 0x1e1c2eb879a85e3)) (q (w 0x50c7348784861b 0x20640c4818b0136 0x275c646430d861a 0x14444ea434d8962) (w 0xc3459143738a1e 0xc360c787951b8a 0xa1c3c6410005 0xc343c6439f8c8e))) (q (q (w 0x1e740668850880b 0x1e4c26088bc8823 0x130624f84a1089e 0x134637284d116b1) (w 0x1a1a26fc4df0dc9 0x1924001450f9362 0x14f606482e88a67 0x292a2b3cb630b09)) (q (w 0x151c38d45a5889e 0x23322a3c82f07b2 0x113c15e8515086a 0x23dc2e788fd0a66) (w 0x2734456885501b2 0x2cb455488ef105e 0x56c3f387c3117a 0x26c0508151028e)))) (q (q (q (w 0xe2c33846198252 0xccc197844f0126 0x221c18d84a1075a 0x1a4435d89bf0da2) (w 0x36457b89bd0d2a 0x109c42a81ff0796 0x2cb445e87c3052a 0x52c02a8163115a)) (q (w 0x1c6c2a387e702ba 0x205c4708de11c8a 0xa4414b835d0252 0x17bc2d684f28127) (w 0x1c1c3a786570cb2 0xe4c36886d319c6 0x29bc14b8bad075a 0x22f444383790522))) (q (q (w 0x23dc32586490006 0x24144d8831b0632 0x33241d683950da2 0xa54537829703fe) (w 0x215444383790522 0x151e4fe8500872b 0x16944564395872a 0x28c40ff8acd0796)) (q (w 0x29404e8295170a 0xc2a388550016 0x22f41bb82c30c92 0x13ca320c3950c96) (w 0x17d42fb86510b6a 0x221c45683ad089e 0x1b442e788fd16be 0x1ae44d8870b0e5e)))))) (q (q (q (q (q (w 0x7fc14b831b0d7a 0x1c6c14a8291005a 0x23dc2a388550c82 0xb0c32480030ab6) (w 0x22f4322890506ee 0xa521cac3950c96 0xe5400285f59ce6 0x378428043958c96)) (q (w 0x18642a38093170a 0x3641cac3950127 0xf641c988ad165a 0x29c45378a311992) (w 0xdbc67b88550c96 0xdbe55488ef0016 0x67c70a84370ef9 0x22b406c8887072a))) (q (q (w 0x21545fb80a5159a 0x23bc1b78cf306ee 0x2c0038a711552 0xd621b7c17b0c32) (w 0xa3216cc2d905ae 0xc04664835904da 0x29c41b782d906ee 0xe52146c8f70c32)) (q (w 0x6240c6818f018a 0x1864538828d0fce 0xb662fa871a851b 0xdbe2c185e91915) (w 0x31406c89df0fcd 0x221c46681b7072a 0x23f403c84350efa 0x215421285cf00b2)))) (q (q (q (w 0xdbc1ec88ad0426 0x2764538855b0522 0xa3416c82950126 0x1e6325864911ee) (w 0x2d40b78c67177d 0x24e0fb81470726 0xa364f4874f0885 0xb66066830d12d9)) (q (w 0x290a1cacb8d1a01 0x110e67b82eb05aa 0xabc159821b1485 0x1fa44b487ce8437) (w 0x3b0c44145478fa2 0x5e420f804c8beb 0x1d6a026c3030602 0x1e0a180c75f0336))) (q (q (w 0xc0618081b1033e 0xda230cc44f0cbd 0x3ada320c1390702 0x191e11482c9065e) (w 0x192620585311bad 0xa233c4670005 0x17f400142d585aa 0x18762f6861c8bfb)) (q (w 0x156a30fc5ed0c3d 0x17e4001455b8bda 0x17ee2fd80028bf3 0xa171c5ed05c5) (w 0x1184001445d88ba 0x1196232800288c3 0x11c2236c5ed08d9 0x17b423a44718bda))))) (q (q (q (q (w 0x11ae235800288eb 0xb9a326c5ed0c99 0x17b430d42e78bda 0xb862f682e08c37) (w 0xa306c60d0005 0x17b453a42dd85ba 0x1a1e2f68a6a8caf 0x2cf2345c5ed1545)) (q (w 0x205400146af8bda 0x1ca658b80028def 0x2a7239bcaeb0005 0x17b4652475b8bda) (w 0x1e162f68b648ef7 0xa3c3c5ed19c1 0x367c001460b8c16 0x1f062f68ddc8f3f))) (q (q (w 0x38c23a0c5ed0e81 0x17b441447e58bda 0x4f62f6813c9027 0xa39dc5ed0e75) (w 0x277400148159066 0x20a62f68cde9047 0xa419c5ed1cad 0x17b45f4485393e6)) (q (w 0x21d62f68dac90db 0x272a22bc4570005 0x17b416d48858bda 0xb4e169800285b7) (w 0xfe241dc5ed1075 0x17b423943f98bda 0x183e307800288e7 0xa257c4af0005)))) (q (q (q (w 0x17b431842e585ca 0x225e6ce80028c63 0xa455cb190005 0x32cc00148ad93d6) (w 0x762f6801c9177 0xa0c1c5ed0305 0x3694001423d847a 0xe22180028bdb)) (q (w 0xeb2221cd770ed1 0x251c435425784ae 0x23760da8e2c9197 0x1c632802b0209) (w 0x386c466410581ee 0x4140a88bfe91bf 0x4145ff48ed82aa 0x23d619b8a3691df))) (q (q (w 0x23b447780f10319 0x18043a5807891df 0x1e8c2e789910f3a 0x26dc3cd87950f26) (w 0x2e4c33c48fb8ab6 0x220a33cc78d110e 0x1ae43a78a7b0e96 0x356c69d49019102)) (q (w 0xddc5378cdd0612 0xc6c18c82c3065a 0x21e467786791202 0x21f444088771112) (w 0x277c07380c511f6 0x4145c28189031e 0x1914299855b14e2 0xa5c32588ed12c6))))))) (q (q (q (q (q (q (w 0x93c14a81ff1426 0x29ec428430991de 0x1b4c3ab874f1466 0x215c42383ad0a26) (w 0xc2441f884f108a 0x6240c789df01ce 0x4141278b850a66 0x192c47689630c8a)) (q (w 0xc264778a13052e 0x134c53d8d4b13ad 0x146c36988550e9e 0x215c3d583ad1326) (w 0x19e641f884f108a 0xcb461c82db0951 0x2404269831913ae 0x33bc4d481ff0ab6))) (q (q (w 0x19e44db88771112 0x2c184874305d2 0x63c4ef80e7018a 0x14cc2ad8a710312) (w 0x284c14b864b0c8a 0x23b44b18b850ae6 0x93c14a81ff020a 0x333c1fd430991de)) (q (w 0x4145c28aad0953 0x30ec2998a130ab6 0xc241bc800b12c6 0x19e647688ef049e) (w 0xe3c3d58def0951 0x284c322883f10ae 0x14cc2ad8105170a 0x258c18483791876)))) (q (q (q (w 0x23bc127800b11da 0x1e6c6ad8bc68953 0x21e23abc9b71bc6 0x220444486118c22) (w 0xc6c4d886d10eae 0x21b417c86790952 0xde41bb8c3b0586 0xa5414b81ff0612)) (q (w 0x14cc3228a13170a 0x62406280e7031e 0x2c12789df12c6 0x9ec08288ed11de) (w 0x4bc28d84c2820b 0x10d402a86108613 0x2e741ec8a8512ce 0x12a6440888904f6))) (q (q (w 0xabe15982af0019 0x24ea159cd510ff1 0x12a643e84a91cee 0x2c8a261c1410319) (w 0x10dc3db461185d2 0x18440d389db036a 0x327c008461181ce 0x184440c8c0b0362)) (q (w 0x62c0c780f101ee 0x2e9c38e4611831e 0x19e64d7854f052e 0x21f65428e2717fd) (w 0xa5c22489b705d1 0x102c3bd807f03fe 0x303420a887d199e 0x31407383d9150a))))) (q (q (q (q (w 0x2c0028189031a 0x15454246118c22 0x7422446118c22 0x259c205877b00fe) (w 0x2a1420a887d199e 0x76005800507b2 0x112636889b119f9 0x3c41ef861117fd)) (q (w 0x87439582928c23 0x1dee00281f3150a 0x1dec23a808d0929 0x12e445e477b8016) (w 0xa2461948ed9162 0x39842c248ef9846 0xa4c2f2858491f7 0x240e05f81769203))) (q (q (w 0x25a622b855d0c1d 0x1736135842b0b99 0x1aec12c89651179 0xd9c3c986c7017a) (w 0x21141bf82c91542 0x217c3da88b110ee 0x226044855092f7 0x221c3e185151786)) (q (w 0x21bc4708817119a 0x34dc4e887a89323 0x27824c9c5150972 0x21e4423812f06fe) (w 0x26a64c9886113a6 0x12e44b289bb0f51 0x1eac3db87af0592 0x113c4c889a90f5a)))) (q (q (q (w 0x1c0c6b388749353 0x2db419687a90ef6 0x1b746ad84b1091a 0x240c2d8897b1352) (w 0x84c50c81fd05ce 0x190c1c38241150a 0x171432e86610cc6 0x10d402780530016)) (q (w 0xf2c21c856f07ae 0xa4c0ff8ca1084e 0x191412882530e56 0x24d232ec26b0b9a) (w 0x382c097837f0a2a 0x391c2d88e8f1c1a 0x143e287810c8ef7 0x231c3cd8319098e))) (q (q (w 0xc6243ac8f7109e 0x21343cc89110a1e 0x2e4c06288750baa 0x121c05d818f0956) (w 0x5d461b80a9091a 0x2572287c90302ee 0x143c3bd88b70baa 0x197433484971d12)) (q (w 0x10e4395829303fe 0x13c21a842707ae 0x944650800500a6 0x198c33085c504a6) (w 0x15bc2e686450c86 0x172a128c26b0482 0x2d6a128c251083a 0x36043e1426b8c86)))))) (q (q (q (q (q (w 0x241c33243d7919a 0xc360da830c883b 0x1392287c9b91bf1 0x113c138456f981a) (w 0x5143a142719566 0x1736249861c8b97 0x1d9232ec19b107d 0x6bc42381ab086e)) (q (w 0xe82330c7ab107e 0x37bc61543a184da 0x20fc33084371c46 0x2ec425893c8cc7) (w 0x2340c78663023e 0x2ac0c446638cc2 0x19840c7883f1c46 0x198e21b86630062))) (q (q (w 0x20fc0db8821108d 0x198c3b2818f1096 0x6dc61388468e57 0x1d94330884b107e) (w 0x17b2331c72b0cc6 0x2eac3b245ed89ce 0x198c32e87888e57 0x1f3429b872a8cbb)) (q (w 0x1e24330884b0cba 0x211a29bc08d0cc6 0x198c3c48537178a 0x8c21c80388a6f) (w 0x7dc1ac8121024e 0x18ba011c1f1061e 0x26c4380873f0d3a 0x323c16c8cfd0d7a)))) (q (q (q (w 0x7c0c780231c5e 0x7e45a342d9861e 0x190c16c83598782 0xb660c781f90dca) (w 0x255c332816d0311 0x2d0c15c826d0b62 0x171c0fb83c10c3a 0x10fc2d8416d831e)) (q (w 0x7dc30e83c9074a 0x1f0a136c5c703f2 0x16c221fc88711c6 0x19761d2862f8872) (w 0xb640b6826d0926 0x63c0fc86e50b8e 0x1b942e3865c82db 0x5b42ff818f03f2))) (q (q (w 0xfcc1d2416d86b2 0xb660fb86870b8e 0x5b416c84350c5d 0x24c4443416d8c8a) (w 0x5b60b6838686b3 0x13441d2c39d0c5d 0x134232ec18f03f2 0x19860b6818f03f2)) (q (w 0x14fc59d83ed0d5d 0x19942e681788a7f 0x9bc2d882d90a7e 0x63c0fc81f70572) (w 0x1f020bcc5c7070e 0x14fe0fb86650d0e 0x14fc743848315e1 0x5e45a185a704da))))) (q (q (q (q (w 0x19840bcc5c7070e 0x5b6321816d0cba 0x63c0fc84d102f1 0x63c0c2843e82f3) (w 0xe1c6da889c84db 0x1dc66b81970372 0x21dc2d8817b0212 0x1a7c069869b030a)) (q (w 0x12e443d88730fee 0x9b419b83390662 0x29fc12a81ed007a 0x274c3218179003e) (w 0xf6187818f02da 0x4fc033835f02e5 0x7e421c85b1015e 0x63c0b68a7f065a))) (q (q (w 0x17fc398838680cf 0x2cea069c5c70cca 0xe4406981858862 0x1a7c0f486cd0276) (w 0x21ec43987f7163e 0x6dc32283390662 0x16c41ac8c99035a 0x9540fc864f0886)) (q (w 0x274c3218179003e 0x328c0b6830f0026 0x5b453f8067007a 0x17c54482788027) (w 0x36ca01ec5c70572 0x1840ba8b3b1576 0x110c2d881b70282 0x3a4c0108219007a)))) (q (q (q (w 0x4c07180dd03da 0x274c53f81f903e2 0x1884187818f02da 0x63c0fc8a7f09be) (w 0x137c317401382da 0x29fc1ce818f03f2 0x2182009c01302da 0xf642c87ad035e)) (q (w 0x17e0c789e70845 0x18600981f9074a 0x7b2033c44515f5 0x2540ba8141186a) (w 0x7e43718664812b 0x2db436e40d38b8e 0x101409dc0d30a82 0x18bc03081f9036a))) (q (q (w 0x7e40c2416d8026 0x9bc63b41758c5e 0x10140ba8e47012a 0x255c2e3816d11ba) (w 0x4c030862f00ce 0x4ec0af4095831e 0x18bc033809510f2 0x17c009806103f2)) (q (w 0x342a009c1f90026 0x17e0f88c770562 0x7e40c2839d01a5 0x1662033c2d900c3) (w 0x7e459d409587da 0x249a069c55b012a 0x1e2c220886110ba 0x261c35a413b963e)))))))) (q (q (q (q (q (q (q (w 0x8a0bac73302db 0x10d43ec87950376 0x1cd434c894302ea 0xc3c568813b1822) (w 0x19c322801303f2 0x124c2ff855b012a 0x199403081f70c3a 0x125c2e3839d01a6)) (q (w 0x22c425c89268047 0x8c43b8337086a 0x19942ff86430026 0x8e2e3839d01a6) (w 0xc3c0118af1003d 0x7dc30e848500ce 0xe74069866500c2 0x3a4c2b040238b8e))) (q (q (w 0x19e63882b10bd6 0x171c321802311ee 0x313436d402380c2 0x82011c0610046) (w 0x8c1c340618562 0x2561eb88bc8047 0x34e68d8c130f9d 0x4bc3aa837f007d)) (q (w 0x22dc3de888110d2 0x19e2e380668277 0xa420bac2b118e1 0x190c0334179849a) (w 0x19c526813a80cf 0x191401180130c86 0x99c3704067870e 0xac41488b6d1d0e)))) (q (q (q (w 0x1e6c68380210dba 0x7e4440813b066a 0x191401180130c86 0xe1c2ad806700be) (w 0x1072009c30f0b8e 0x7e476286dd0c5a 0x31c42e385eb00ce 0x4e00981750026)) (q (w 0x22f2011ce9b1161 0x2474313405f825e 0x17c3e14067866e 0x48411d8da880bf) (w 0x2064377413b8922 0x6bc71f87bb0686 0x21fc0c78435118a 0x6d461a879882eb))) (q (q (w 0x5d421a88c51c7e 0x12940c64175831e 0x2d543218c211976 0x6161f98d530522) (w 0x22d40fe80cb096d 0x2da432283870c86 0x6143ef842b11a6 0x34642e385ea830b)) (q (w 0x6141a7834b0c66 0x138c4628b6d0f32 0x22d20c2c8d30856 0x213406684b70c86) (w 0x22944628387030a 0x2db45b484e30f32 0x31c40ba88d30856 0x29b20c2c8e90dba))))) (q (q (q (q (w 0x7c3ef8c0117f2 0xc3c46980cd0192 0x65c67e8386832f 0x65e43388e918e2) (w 0x6b632183790b65 0x17946d586650fbe 0x65c4268b790696 0x153c286864510ce)) (q (w 0x1b4436b89b1130e 0x5d436e84b1075e 0xad468c8615052e 0x31c443f81850562) (w 0x6b4332419791d2 0x2cec6d188c4835b 0x219c0d6850d0a6a 0x16846d586450fbe))) (q (q (w 0xcd44268b790bca 0x1b7425888d3065a 0x346430a829702ea 0x21fc0c282b1056a) (w 0x5d64748c7109ca 0x5d40cb84351189 0x1be43cc417589ca 0x139446986dd02ea)) (q (w 0x1b041cd8ea282eb 0x65e0da8b2e830b 0x10140cb8cb910f1 0x339c3938594832f) (w 0x215442088491a6a 0x327466341ad9236 0x866240846c8373 0x1d8211dc2fb05c1)))) (q (q (q (w 0x23d447b42678c02 0x23e43de8881109e 0x20140db87f884db 0x2f0c3df42798022) (w 0x27041e442b990d6 0x38ac3b842d989d6 0x2c141828ae885f7 0xac615a82b11b16)) (q (w 0x28c2182c9951199 0xd7e0ac8e4507ba 0x128462282650e05 0xf2c1ee844f19a6) (w 0x6340628a31117a 0x113c133426586be 0x228443b878d1112 0xf2c26087030db2))) (q (q (w 0x173c3c842679462 0x1b444e2849f1bce 0x1fc160435f875a 0x221c32582648723) (w 0xd0c0c783910b2e 0x16145ff82970472 0x2c0c35382950526 0x192c26042398ab6)) (q (w 0x2e4c18c86bd0e02 0x334c0c68c45018a 0x99642a80791c8a 0x1c0c35f8c050631) (w 0x275c258808d093e 0x82c0ff82891866 0x261453b8cdc8723 0x30cc5ce439b86ee)))))) (q (q (q (q (q (w 0x2fdc1cd82890722 0x544622818d018a 0x82c2ad8b030016 0x18f21c8c57f0796) (w 0x306c0c48a810222 0xe445ff89df02aa 0x2c0c1e5857f04ca 0x8e611c81ff0ab6)) (q (w 0x284c4b385e900b5 0x23e42ee88c680b7 0x192c51842658b9e 0x160c2b681b900b6) (w 0x334a02dc55b0472 0x27f43538df316fa 0x34fa11cc2130656 0xe462ad829319a2))) (q (q (w 0x1c0c35f831909dd 0x17ac1e584c10737 0x192c1288a310ac2 0x2e4c1c881ff0512) (w 0x2c0628623188a 0x1a021c8c151031a 0x99c42288571912 0x192c1b783790796)) (q (w 0xe44538829106ee 0x63c0628bf70ab6 0x31141a1818d1726 0x188c003800b02a2) (w 0x99e11c801f00b6 0xdba1c8c55b1605 0xb04036836f884a 0x6240e081bb0ab6)))) (q (q (q (w 0x277c0aa8a711836 0xe445ff8cd31426 0x7c02d862304ce 0xe6c24f405b8472) (w 0x99e3008a448473 0x841c8c64500b5 0x3aac54388888737 0xe9628d89ee873b)) (q (w 0x235c21a85cf11b5 0xfb62ea88d687af 0x28745d6441d9a32 0x318446d443f865a) (w 0x11b663888d6888b 0x346a20ec70f0839 0x16143ff8c3d03fe 0x234c5cd805b1362))) (q (q (w 0x6dc1d783ed0da2 0x15b414b82b70ee6 0x7e40fd81f5187e 0x32ac2b583d71186) (w 0x7d461f830f087e 0x212a02dc1f903f6 0x15b42b5805b083a 0x11b40fd81f903ea)) (q (w 0x1c8408b405b8a66 0x344c1f68c14887f 0x261c2a984b11a52 0x1dcc0db8b770dae) (w 0x30fc6558297056e 0x7d440e83d71186 0x16c43281fb03f2 0x7d415d8caa80b7))))) (q (q (q (q (w 0x11b202dc05b03f2 0x7d42b581fb083a 0x1ee215dc56d03f2 0x1f740c581bb0c06) (w 0x113c52580c501b2 0x2a8432187971166 0x160c3ff81ff0796 0x17544698c150b0a)) (q (w 0x15ac43282c911ae 0x7e40fd81f5187e 0xa5c2b683d71186 0xaec425805b1956) (w 0x7e6322805a83eb 0x16c0fc81f5070d 0xcdc25c85de80b7 0x16e02d844483eb))) (q (q (w 0x390440241df83be 0x14cc325847483f3 0xf1474f8a2a83f7 0x3a41a8800300b6) (w 0x61410d40039892 0x2c24563832312ae 0xf2c00187e70972 0x27f41498c21009e)) (q (w 0x1f5406281630426 0x11bc62587d91892 0x1f2c63d809f08ea 0x173c2f487e28007) (w 0x1f841cf855b0b0a 0x31ec10982930006 0xc10880fe8007 0x271c3154003813e)))) (q (q (q (w 0xc3e54185893a 0x16c4d34003954e 0x86e4cb85508423 0x1540b887a50a2a) (w 0x75421383ff00a2 0x2e6437484a70896 0x33343ec809f0946 0x120c24380ed154e)) (q (w 0x10e4001845b0fae 0x16c5a3400393f2 0xe00189f90577 0x22dc3de8be3144d) (w 0x4e4406432398e2 0x1dbc3b38dd507af 0xfe455d889687db 0x34bc19143f98ae6))) (q (q (w 0x10d463888b703aa 0x1a4c1bc89e91442 0x9ec546807312fa 0x107663887768647) (w 0x102c0288d4d0646 0x112c13d8d07122e 0x2e64076842707fe 0x3b606280030946)) (q (w 0x3a3a191c3d71229 0x10d435883d78cb6 0xa544fe832109ca 0x3b40108bff00ae) (w 0x128c5cc8427082a 0x3ea076c05b013e 0x2ffc21c80210ba6 0x3b404f84a31732))))))) (q (q (q (w 0x21dc1918858888b 0x10e41fc890a88db 0x3b419084a3052a 0xfe6213844500ae) (w 0x10e427289fd1441 0x35e4213805701da 0x27c2518b9907f2 0xfe639086da81db)) (q (w 0x3b404f8cf101fd 0x111407489e2888b 0xf1459440e9813e 0xf22248c46f088b) (w 0x10542ad8abb08c2 0x1244252c05b0b1a 0x2dd4076809f01d2 0x14402a817081d3))) (q (q (w 0x63c01a84270923 0x2f9c625846f090e 0x22c419188608983 0x18ec32d8b3f09a3) (w 0xa545388aa50642 0x1422580c513fa 0x12145a980030982 0x27c07681fb08de)) (w 0x137e074805707fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,950360137293553694),(4,123157584338977),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,139104395567159),(10,239478555724302879372056982676053456799775627191435274),(14,626467483683381855388337004659),(15,14362787926),(16,1425454),(17,8265123215508995792923),(22,1035930730847658123),(25,75264672261093055687868600),(26,10604478497),(29,53198934889711963091337350),(30,1008908581581832225),(31,11843327642267988451354),(32,567608602161276513951392656056229189337105),(36,156547503123621811077211596800598703620128),(38,66497746189357978435690640),(45,229),(47,9150566931048664883227),(48,132503030833198),(49,626470203840308007741984841873),(50,41875225666782005104206695762565955729),(51,36574286156377732552253472),(52,837766299459616903),(53,111611974221965),(54,596748156035889490339682189451),(58,163421989087055435124835434502),(60,1116995523670524024),(66,7870367244415686452791706793541649),(68,16617317568851476198048126065996726301),(69,11584893080700599877643),(70,14564114486),(71,52174511276858908223245567086349860904),(72,2028471242300489109506482273075206),(73,56523960509000858683441290),(74,856729468851422472749632340027),(85,6715331001493094449206),(88,37782510927659966658904096),(97,534854175943384603354314457224),(99,69821960124882734239899787),(105,767579045237236939775961128998),(116,7785417812447568519306),(118,7933050320080415735959),(125,8855405529915917942896),(128,963870386419859607),(130,118210050777247),(133,4612122915974116999197),(139,1035928528602734689),(140,72846045561347634715918488),(141,136904701657289),(146,7969808679346279465096),(157,4482947376886669760739649415938182),(158,76473265944722270825103475),(167,707150362641645626),(175,1008889889078911009),(176,1393949039022681677936019624959045249339228186),(177,963870937316548747),(178,37222846517226809697148522232261279888),(181,12618117929805699014681),(182,1932110767105695776),(186,139104932905062),(188,96768768712843),(193,1040432126954569774),(194,36573843362474465589395478),(195,48362899556348220757033024),(200,86871888822305),(203,123155772538913),(208,1585320401054195729),(212,453134114898949621847144275996),(214,4694644454641154232316379653527020616353906742),(217,1008906931509133345),(220,1049464069583921324),(230,1026944424863801489),(232,4543695556892516926407780821205126),(237,262473513392659557448776220682),(238,2028404386284037923462673126735878),(239,139103321661585),(240,91819019944070),(241,94018043199622),(242,9150409306712719835270),(243,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(250,36574175444400187866800160),(252,8264852994036614610977),(253,117661905674386),(254,14362820694),(258,10847144907794660253702),(260,132502896582791),(262,1860019635412680746),(263,1040455771018895529),(264,1843412),(267,16711606407),(268,981904030141407347),(269,3579082731498653696032),(270,1035927981128999046),(271,1035927981531652230),(273,6491138615640113003696900110884896),(275,1080987070703943824),(277,8043618172539943247899),(279,1026942225236975816),(280,75264524664630714949877934),(282,1117024664487215319),(284,594266228228793806206156455958),(285,851282596369686643),(286,72846304054465343981478002),(287,128102769434758),(292,127005874454574),(296,1941675),(297,102266125508746),(299,11806208974138261200928),(300,75264635128894884081246356),(301,76171514199764861837590708),(303,6530584301838933622816),(305,1414190210337841178),(306,76170591286023999340290080),(307,13873000950870357991480),(308,16175104201),(309,16980508762),(310,623996739915965233159169867808),(312,299616249482075199291347124249),(313,623988277582909994478114914452),(314,6899798441129268748321),(315,71636972226331059042861204),(316,8264798949741574537249),(319,3288653839),(322,19647258443764787920977935),(325,1121499123834839191),(326,126035128862779262621941786),(327,10201473048),(335,279794095952418218034696757270),(336,1080957378721488945),(338,123616834470152191827386402),(342,2271877479334687806636249575604240),(343,8412526042863006523531),(344,75264524642111066874454191),(345,8523233527801570213952),(348,4868238865723254535751849076211744),(349,1974484),(350,27808651527870649867649046),(351,75264487681039784630943883),(357,1338782651207984607975840436797446),(358,1044962122311000233),(359,11289920815357093109778),(360,96723363809133163582980128),(361,9187564043226246914162),(362,100617462112370),(364,4888632711695239254635956904984752),(365,9187460449436949430387),(366,100617327632498),(367,102266997989527),(368,837769598330101875),(369,819754100241612915),(370,118209782112370),(371,837769598262722675),(372,15100739608),(373,127005875372207),(376,1139534415279685789),(377,114859759342597481028821024),(378,1080925489729904671),(381,8264825971336050040848),(384,711652313672458273),(386,9298276029017134923869),(388,940939013525403961419945697309),(390,1008889885924794401),(394,11409866798),(398,136351858450599),(399,1139547610023633080),(401,27506087995559712257204246),(403,1121496924475826326),(404,1121499123901980838),(405,12550856839),(417,10738720915),(419,2434136759790973803798492227059736),(422,70125962498741015371522135),(426,9187505471138766872729),(428,1117015862554853409),(429,9150666051479267909830),(431,326708294968794917819400569615934678106134),(433,9150422796064212107291),(434,7890565457472423925014783756255249),(439,9150625516332298674344),(441,117269494288334069109948482),(451,2072690),(456,69823362131477731657113715),(458,131953476337832),(460,2535600816706162261670368614023197),(461,69823362131476081516896302),(462,1135009371148230715),(463,1794162),(464,1135011022429913265),(465,138551150198940),(466,104576695600647841765367834),(468,7708107968795989421022639869624376),(472,309521584070535900715809177632),(477,1121515068766748853),(478,14794739153262386675778),(479,8486484176286260748422),(481,9298280541962477576307),(483,6899793937529641377825),(487,1468229558448218118),(488,8412728725738905321619),(490,127558852075566),(491,1117019166458962054),(495,1040455773166362759),(501,15532626932808100134920),(502,36225235769876753771149025336174493712),(503,1035947225669755014),(504,127008761258150),(508,126456320942215),(509,131953543487632),(510,1080950781652107297),(514,123155503128600),(520,8855256894083166822423),(522,1679558),(523,121510666264714),(524,1139547610225057952),(525,15385102504420222361626),(526,11678122000),(528,103916131229862),(529,9187564041576979857568),(541,132506453811412),(543,8486340044054143639649),(544,1085492869622636697),(545,1116992772810154000),(546,119861063237770),(548,11843327641718031310870),(550,4685689757393031021134186086137887),(552,36574286124867380446691360),(553,1670901989187977272),(554,12470404365078758055954),(555,9187564043223428407410),(556,12470512453668838203410),(558,118211795902578),(560,120410819158130),(562,117112149532786),(563,120410953375858),(565,118211661160562),(566,539798075204637209759953707030),(568,963886882650996851),(569,1103501769634365555),(570,981902380672106611),(572,1040451924875460755),(574,4612122915974116933661),(584,8117481711128026448011),(594,1040451924607418534),(596,9298199462872781938752),(599,1040449723704696946),(601,123314123386405015691821122),(603,34760196392146285420027926),(608,64685316767181363714547745),(609,87421711728779),(612,132506453704849),(616,4543799549293695357042302686322710),(620,1026940026482163865),(622,1139547610493493461),(623,539805635455680378814340513943),(625,1121521666642092236),(626,1966310),(628,914332990683046054),(631,16107618358),(634,29319845736436971077894170),(639,11584848044703789326362),(640,16644882552),(647,554662123266328911722218397792),(654,123315045737123898500644930),(659,168796671290074395025922142542957067337753),(660,1026944424931451080),(661,309521584070549423609117614102),(662,117570471193471488694116358),(664,1026942225773822109),(665,1532018),(666,139103657795805),(667,12214255649),(669,1026944424931295389),(670,1013393482733314071),(673,126458870366255),(674,1135030266232520860),(675,96723363565939879458504734),(676,9039918025895102906524),(684,824246153520562329),(685,1859699),(686,1884387),(687,9187564043226247004313),(690,277330306866150144393750085666),(691,8560329705972183736494),(695,131956563697830),(696,139104933028081),(698,1139547611097399454),(699,117570471175457090184601610),(701,170980568399904),(709,127558852731046),(712,65288783368158364753363089),(717,1135039612752101545),(721,9335174030110903435433),(722,284753715308082447079826571286),(724,1117024664621220008),(728,123155772473377),(734,37783101309056310470508573),(736,93696068076206599713513494),(737,118211795427475),(740,14362001441),(741,123709756268701),(750,37783101264017565484982304),(751,36574175444400737622622240),(752,10671538209),(753,1121530463137489065),(755,299610809168213914324107051039),(758,1121520014421336178),(762,708174246064032567532456902743),(764,15235440754),(765,15235178610),(766,1099002567986659442),(771,297140974714950986839901093940),(772,4125806661722910743014263376384913609589063714),(773,1139547610493157490),(774,136905641074802),(775,9187496482082192269426),(776,4685796232327512740683547532599351),(780,309520072913274905323253260317),(781,1135043461982355571),(783,1135041810500321395),(784,132506184826913),(792,76171514199764864455123059),(800,94905288935630121780789279),(803,427413762655321143917864083924467887513646),(804,8412701701392093651083),(806,138553096355955),(809,10551929453568162258958),(811,1103499570611110003),(813,1117019163707097185),(815,37783211917454912755327005),(819,14351864145614343323654),(820,126458200146054),(821,14499438098204019736582),(822,37783211921949165929889821),(823,14315123789751604543522),(824,2312442300355490579888528234397714),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,3549661868815204458824508392079386),(829,3514655),(830,3547451),(831,11843201539279130345503),(836,3547417),(837,9298280537014675341427),(838,3514653),(839,1116992773347090489),(840,3383583),(843,1121530462063755417),(844,3547423),(846,12618090910408166268950),(848,14794739135668052885538),(849,127008761110663),(850,963870386419859479),(851,102816082608267),(852,3186983),(854,8855148809891133005857),(855,8043753311868605218931),(856,75264524628593670587252920),(857,3186995),(858,1585333595798167584),(859,13651153631026661179442),(861,3449143),(863,3547447),(864,123155906789409),(865,3383611),(866,3416379),(869,14020088512500852293692),(871,80273610948675),(876,3547457),(877,1884334),(878,139104932995288),(879,3318099),(883,15052993570294320398402),(884,711649014735487006),(886,9150296712869919252510),(887,1035908187906162790),(888,10551929459065653248025),(889,3187027),(890,74960116147105199498666038),(891,9187564043225643262066),(893,1860035030454681622),(895,284755528881373903497283764246),(896,3514711),(898,1080944184179867760),(899,3383643),(900,27808651527885493341773846),(901,3514715),(903,1044962122311065775),(904,1059731987518848873676346228762),(908,1589839395187032124),(909,1116972981198831736),(911,80273610948714),(912,102266863739015),(914,120408268595264),(916,9187564043226247241842),(918,3383667),(919,3416435),(923,828762947421626482),(924,1026942225639629000),(925,8523413677836462268531),(926,26296350451642499535708185),(928,6863017558368448749683),(932,11807033199944372977696),(933,1121528813870399703),(935,3416445),(936,1026919683100868776),(937,4685689757393953241241532473016346),(938,11806208973589243494429),(939,3568451385740205330898688794044256331059429398),(940,120408268652682),(941,8523233532200489115763),(942,711654512695713825),(944,4464634531228745654297),(945,1080966727188471920),(962,6863013045421294633075),(963,9298239943588489093232),(968,8855446079355061403737),(975,968374537346556018),(979,720663362091008147),(980,12618090910408166268998),(985,104580053358461655569883162),(996,1425553),(1010,7785363769252576936051),(1013,4464634540575601393696),(1014,15503802503),(1016,819735405792378934),(1018,837749804301860922),(1020,80273610948672),(1021,86441553801710807428620317),(1022,1135034664882667692),(1024,132503433502889),(1026,1008886590141939808),(1028,1843374),(1032,123617277192009961460531234),(1033,981902926334189683),(1034,8338887703498350567538),(1036,87971601817739),(1039,1026944424595423389),(1040,1026944424863858841),(1041,972895727683526770),(1043,11806208973589243486237),(1044,76171514199764863649734771),(1045,284753715345052483775252078606),(1046,824246153520504977),(1047,127008022683795),(1048,120407194779787),(1049,6863013051470286495859),(1050,1396207697464320022),(1051,11806461178465904492561),(1052,27808651550416138681237526),(1053,981904029939548275),(1057,131953677688999),(1065,1139547610493419634),(1070,9150593984536695742522),(1078,1103481976277581939),(1086,8523364132742465994886),(1090,9298280537012527595635),(1103,12987070831177367224352),(1104,11806461178467179749408),(1105,8855279414832968810608),(1109,968391028141899890),(1110,8523220017003292156018),(1111,131953677689002),(1117,824250001945419890),(1125,1080966175620202557),(1134,79171347030041),(1135,9150593986731289845789),(1139,720663362091032723),(1142,9150593986729276547159),(1143,76171514199764864320528555),(1144,65289853522512868277403784),(1149,623994626140793145928648589483),(1152,8892398123648451731622),(1153,66498779238556251163148428),(1155,15302631641),(1156,1654985),(1158,309512515282083774287235506198),(1159,19647258430245742634549270),(1160,9150621011629736509529),(1161,19647258389713345988214801),(1162,10551947470165694996502),(1163,1040450275607920774),(1164,19647110820264355939172366),(1165,3449209),(1167,131956832206944),(1168,26599578134303431016497166),(1169,3088737),(1170,50478224155869445255217178),(1171,4464634536726706454560),(1172,1544788004408139807),(1173,8486484160886587252763),(1174,157786428866592),(1175,3088695),(1177,2892091),(1179,1026944424797200595),(1180,74962256293719262832951494),(1181,127008895590550),(1182,15302557841),(1183,91819959640199),(1184,8855419025868775497821),(1185,86441553801713007995387935),(1186,708131022280062442320593084447),(1187,1080949679992578107),(1188,131956428562528),(1189,9150404801458388541468),(1190,16108011584),(1191,7505115550092362133623752429551632),(1192,10551947470165694996494),(1193,37783211994006760236449824),(1194,125358889926854),(1195,123155906691105),(1196,16107651130),(1197,896295497529737232),(1199,123705729663121),(1200,282280554095039643588122443794),(1201,118209782210714),(1202,11437526296992653131814),(1203,108862389870731),(1204,9187564036076602826866),(1205,11806713413031996907552),(1206,819738700904136727),(1207,127008023134231),(1208,1035945575462789271),(1209,702645114417717281),(1210,2629947),(1211,1445688469694595114),(1212,309514328670813196232205615135),(1214,2398346971400487747601),(1215,309521584070576447957808676896),(1216,123709487833241),(1217,1080965077921054895),(1218,136904768463029),(1219,3514721),(1220,13023964301730452537376),(1221,176478126571552),(1222,160949132097927575430135726094),(1223,157786428899360),(1224,614085966194338458522377404448),(1225,299616249703454172813558284317),(1228,12802558334100885135386),(1229,2580767),(1230,3579082717203458818077),(1231,1134987379708313724),(1232,6862904954082770862138),(1233,139103523578077),(1234,103371201321300479883870230),(1235,15302664404),(1237,1139536065151107225),(1238,132503701938349),(1239,29319845722916825407553568),(1240,3383607),(1241,1121520014622711961),(1243,19647073926779507122053142),(1245,2810167),(1246,16926990787607296603275286),(1247,3449175),(1249,26599578080260235488083990),(1250,3383639),(1252,2547999),(1254,1040432131183337622),(1255,9150593984536427307062),(1256,2892119),(1257,1117015865104793657),(1258,14315123807345938333762),(1259,9187523502580377649304),(1265,126453636219014),(1266,16107405340),(1268,3416411),(1270,41875225666765077449196669880588877850),(1271,12765664863547799822362),(1272,138553565610096),(1274,16643981359),(1275,10604126238),(1276,16107421726),(1277,1044962120432017583),(1278,127005875364010),(1279,1134992872366907451),(1280,8855121781696299016225),(1282,102810176348224),(1283,12482723887),(1284,12483674170),(1285,309519768837001462063827255318),(1286,19647110820264355939139598),(1287,74962256293718157952106630),(1288,4543799548086983461980589080707103),(1290,119861331779735),(1291,972895731307700371),(1292,69823878608786598065922194),(1293,1966183),(1295,1080987070435475600),(1296,1966254),(1297,15100371008),(1298,15033172015),(1299,15033811040),(1300,1135030266030686301),(1301,131956429463696),(1302,94905289007702009469853725),(1303,11806208971939372072977),(1304,14631354506),(1305,5050916748228279694518374927663136),(1306,986375740105891990),(1308,37783211921949166198521888),(1309,309520072027714081350872203293),(1310,3039543),(1311,616564265231213465769741877280),(1312,132505379643537),(1315,13872496542762679066649),(1316,9298275992726473170974),(1317,26297162157928486757777430),(1318,136346555850807),(1319,4464580488031405129753),(1321,102266326794378),(1322,1116976274834137143),(1323,19647258443765338347929626),(1324,1008903634115854488),(1326,34758831188952051053969430),(1327,6863008486290155315225),(1328,11474883668546142208032),(1329,132506453704908),(1330,11806461178466844147744),(1331,11744403495),(1332,1116992773749678110),(1335,12685009069),(1336,11745444009),(1337,11585073225236054728730),(1340,14905428604010761609222),(1342,1121528813870080169),(1344,119307683184793),(1345,76171514199764864320585902),(1346,15503909066),(1349,118211594215559),(1351,8412710711340798935190),(1352,1026942225505468566),(1353,79172421369905),(1355,1026944424662982860),(1356,1013430876934234265),(1357,69521130672057825318608943),(1359,8486470650642897944723),(1363,15100788766),(1365,60149926284050915914342432),(1366,123705729695889),(1367,136905573990569),(1368,284753715345052498618726211606),(1370,100617461899411),(1371,3579064684661128249358),(1372,309504657042854804172140847118),(1374,1292566082363932698),(1375,188022327369750),(1376,26296202859679909463449614),(1377,11806479192865420607517),(1378,188572754444320),(1379,3579064714900315308054),(1380,8523229028602338467990),(1381,8855279415932480438384),(1382,127008023134358),(1383,29319845736440270149648410),(1384,36574286205931623916429337),(1385,8892118861434395500689),(1386,123160000331809),(1387,9335174030106943537182),(1388,1121528813870399686),(1389,26296202859679909463449626),(1390,16926990841650492131721238),(1391,3579064684661128249366),(1392,26599578080272879938953242),(1393,127000640020519),(1395,2398324453952576544793),(1396,75264524642111064458494120),(1398,8892344039765488967711),(1399,846816880043695580120248672326),(1400,127008090284242),(1401,12987485177736650776608),(1402,190771777732640),(1403,10551929453568162258970),(1406,11812519982),(1407,1121523315976364201),(1408,226505905635416),(1409,127008761045127),(1410,1121530463808970968),(1411,29319845736432572427624479),(1413,1121530461929537689),(1414,11437373169657520209951),(1415,73752592536779443454320793),(1416,3579064714901120925728),(1417,136904500322521),(1421,19647221536757595215470614),(1422,284744042757759830836367278102),(1423,1116994974383554617),(1424,12618009843415447429145),(1426,1121530462130905259),(1427,13651113095330674655303),(1428,119860459257994),(1429,10551929440373620023313),(1433,7708108006276379231926934898696224),(1434,86446239585456102966550550),(1436,8855419042361449373723),(1437,1139536064882999453),(1439,1884385),(1440,111838699131638170830815282),(1442,1855580357618237472),(1443,16175104212),(1444,1040455770481967273),(1445,100616052662425),(1446,299610809352780439751368302624),(1448,3579082699059637731350),(1451,614471),(1453,16107913306),(1454,1441253589946695712),(1455,1085494518957662385),(1456,4612172460517417549853),(1460,1121521666105204940),(1461,111611974123661),(1462,1121521666105114777),(1463,4543710409148386094868209466605594),(1464,1121530462734835865),(1465,11806479192865622130720),(1466,116009685147786),(1467,11806479192865622065184),(1468,1139547610493149365),(1469,1135044011469701289),(1471,75264524642103368145567896),(1472,1121528812863414441),(1473,309514329630174497402702397472),(1474,1035927981598785670),(1475,1558296054712647751),(1476,5050916748228279694518374927654944),(1477,176478126538784),(1479,235851754438688),(1480,1121530462130856089),(1481,136351656902713),(1482,8523422707028097155246),(1483,87421711761553),(1485,127558852821207),(1486,1966144),(1487,29319845736440270149992480),(1488,9297978754048064987190),(1489,119860056170634),(1490,11812552750),(1492,1040449725651288166),(1494,74960116241692341310070841),(1495,132506654728361),(1496,12214255663),(1497,123615100291544634567647238),(1498,11806479223652350337056),(1499,117269494144196338226946082),(1500,8523224525002308313241),(1502,15436529718),(1504,13651153631026661310546),(1505,29319808829438023770046493),(1508,132502896590993),(1509,470969905621178990970151087914569603039238),(1510,87421510426771),(1511,126035128903319903525101618),(1512,11585037204685372932122),(1514,132502896615594),(1515,120407194804371),(1516,93465401024551),(1517,15100985398),(1518,1049465169229701254),(1519,1085494515534741673),(1520,544755278406032920444406988938),(1522,1008893188419747873),(1523,14698463371),(1525,5050894460773731803735194545209366),(1526,972895730300936330),(1527,571996609764109550677930729494),(1529,120407194779795),(1530,128108541108394),(1531,98416425255046),(1532,8486340043504388104326),(1533,102266326794395),(1534,1040432681274695830),(1535,96217066455174),(1536,125358755274887),(1537,8523413684433464967302),(1539,86441553675610017862246425),(1540,968361891486474387),(1541,968361341193633816),(1542,127008761372838),(1543,8523413693779313803398),(1545,11437499272096421175334),(1547,284755528844466903999347687453),(1548,96718677547955175890878481),(1549,963870386017198219),(1550,8855477610053501239440),(1551,11806208971389213605905),(1552,14631354539),(1553,1121528813870399654),(1554,1085493968396435590),(1555,125359426871453),(1556,12617969311018801094687),(1558,1035947773277888682),(1559,8855274911783164182555),(1560,4464548950738848653329),(1562,87971601784967),(1563,8412539555311223431340),(1564,128106460790951),(1565,56826413423925238221193362),(1568,1135039612819210412),(1569,102815008735379),(1571,132502896615590),(1572,824242854582894622),(1573,995415378779332754),(1575,10604388382),(1576,8264857502583775559738),(1577,123705729687702),(1578,9150287705671201398812),(1579,9150566928848098377817),(1580,8265123232005697019962),(1581,2535585955985303143781221217329166),(1582,37782510941183411468107802),(1583,9187519004480523149459),(1585,56826413423925238221193367),(1588,127005405601927),(1589,127558852501670),(1590,125359426797713),(1592,1425515),(1593,100616522416158),(1594,12416573609),(1595,1121528814205984944),(1596,12618009843414642122777),(1597,15436333086),(1598,9335174027362191507637),(1599,1121523315976298665),(1600,131951998918686),(1601,10603585566),(1602,123152416120863),(1603,34760011924705551143452694),(1606,1117015863091470423),(1607,1117015867252736089),(1608,986380138286637190),(1609,9187564043223428407462),(1610,1008889886528970839),(1614,15637799081),(1617,87421443252359),(1619,11812593703),(1622,1008885488482263073),(1623,74962293209725405503029423),(1624,824246703410618515),(1626,1035947775425069190),(1627,1035945574523044011),(1628,702614872478982169),(1629,96768768565387),(1630,9150666051479267508390),(1631,123155906379809),(1632,824254949747777674),(1633,1139536065151099033),(1634,1121523862846480534),(1635,1026919682832433320),(1637,100615985512595),(1638,123155906756641),(1641,842269349062525062),(1642,1134960438653182016),(1643,716158662482206859),(1644,74962256293718160435437736),(1645,8412557571359201657000),(1646,1026919682631073959),(1650,7859263338288086687922),(1651,9150404784419448447030),(1652,123155503726625),(1653,68915671629080378624761991),(1658,2398346975798534291481),(1659,1040432681274720431),(1660,1085494518957400239),(1662,11437499272096421175318),(1663,824246153117777944),(1665,1026919682631098536),(1666,828762948898177171),(1667,1884207),(1668,968358042658750528),(1669,75264524642109965081100456),(1670,96768767647783),(1671,11437526291493953937430),(1672,104577839258251313914986555),(1674,100615112966208),(1675,86446239720617418101612566),(1677,11437373169657520111647),(1678,11806208974138932191257),(1679,968367938397724810),(1680,9187311814154826997899),(1681,131956428595296),(1682,16107962464),(1683,2398328957001978265617),(1685,65587804796810836253736992),(1686,102816149495854),(1688,11409891374),(1689,708167595791306957865349406752),(1691,12987052816778924843040),(1692,1121528813870096557),(1693,16107003968),(1694,6863017558368784269427),(1695,9150666051479267565734),(1696,102815008792721),(1697,37781108803955435071840278),(1698,12654984380961251581974),(1699,15033311328),(1700,1585335794821455904),(1702,524335),(1703,15436791894),(1704,1040433780249149575),(1706,309519770017737215563647942678),(1707,102816082665617),(1708,711652309847171095),(1709,1121530463808970936),(1710,1121530462734844057),(1712,127005875322926),(1713,284752808613717738307371589657),(1714,1121499123834757255),(1716,10670530583),(1717,393702715667657787947958591520),(1718,100617059377297),(1719,1121530462130839705),(1720,11806749408842458857489),(1721,4612122900030191558685),(1722,37782510941167465194053654),(1723,9150404794861318774800),(1724,828762946549137542),(1725,9298140877039728304144),(1726,9298239962829606625341),(1727,8855419025868774957083),(1728,12765583798204147130397),(1729,86742825904327641916506138),(1730,37782289463144991374442527),(1731,71946777714159531832689697108019986472),(1732,86742825899817444212711450),(1733,1121528813870317752),(1734,1121514518809354390),(1735,11843201539279130247199),(1736,215421213946507966182341214239),(1738,5571353610003822141466),(1739,20771215915288153484462613428554760226),(1740,6899884020519922909338),(1741,66196547657538609962229900),(1744,1080932637562347579),(1747,113643491624268673533354039),(1749,9187564044322805768351),(1751,1135039612819316912),(1752,1135026959979126877),(1755,12765628834200420605963),(1756,123155504037921),(1757,1026919682966642856),(1758,10551974491763392094230),(1759,708174245916458614943049252976),(1760,1080947480969617441),(1763,8264852999535111446559),(1765,9298275991627162722397),(1766,9298239962829606887517),(1767,106394770266968805148909600),(1768,8855139800492855271457),(1769,66497856833785376934101131),(1770,708167595791243854139286085654),(1772,11584825526706189361181),(1773,1966127),(1775,127008090284182),(1776,127005338452103),(1777,96723215973969593341706272),(1778,8855401009271242760281),(1779,1008923974476578905),(1780,7896044216647773003834),(1781,120407261962379),(1782,100616052662407),(1783,87421711687819),(1784,126458199761035),(1786,1562782060006227994),(1787,9298167937122211668057),(1789,8855446047466539458593),(1790,8117553800061904306330),(1791,8855148809893817745441),(1793,188030850195478),(1794,963853891262038105),(1795,616563056342643159948204327046),(1796,16913318012),(1797,15436562490),(1798,15436316700),(1799,15436824666),(1800,648576623611994127),(1801,1035951070201561121),(1803,37781108803955435071840270),(1804,9150666047630171045977),(1806,102266326564903),(1807,968376736571383955),(1810,986380138353778822),(1812,792357796619683900137452863518),(1815,1008908581313396769),(1817,16108011632),(1818,10671570977),(1819,53497365842395795596451862),(1821,1292580927314640918),(1823,1035914782559707169),(1825,66496823744058005491163275),(1827,1884224),(1828,1000285777286429109445917474850),(1829,15200680102428179562528),(1830,127005875372078),(1831,1121515066753458342),(1832,1859771),(1833,1080961228892078221),(1834,10551803340134145040398),(1837,963857191877664907),(1841,26297162157928485549760526),(1843,12765709902292852555850),(1845,8117283551094550700171),(1846,788218455878934667),(1847,68915597837597185557201049),(1848,1040455772025577647),(1849,119857975738503),(1850,8855446073860725022881),(1851,968361341193633856),(1852,284752505349182113926925770778),(1853,15827824379233628250182),(1854,12765664862997775466522),(1855,11408908334),(1856,15436283928),(1857,11437499272096353927190),(1858,1044962122311065646),(1860,9335174030110702100684),(1861,15436480678),(1862,8264857503134739775632),(1863,15436873824),(1864,86871888756769),(1865,132502896615563),(1866,36574286124867380379582496),(1867,11745411121),(1868,96722330548270654896406560),(1870,7505105637502890508614596360028190),(1872,102815948218414),(1874,1117024661197946937),(1875,96718677800160054364004384),(1876,37781330205429360616488985),(1878,824246153520488583),(1879,5903674262249270198336),(1880,1135009371148230714),(1881,8264938578374533824545),(1882,120407194837145),(1884,86871620329505),(1885,126458870456416),(1886,12618117935304398225478),(1887,240188176272914189469111025689),(1888,6936772995170834743441),(1891,127008224501898),(1893,16643981425),(1894,136355548954731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2532761 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa275c1c90921 0x22dc42f87b5048a 0x1b144f484fb10ee 0x91668b822b0d26) (w 0xde41f6897d08d9 0x9142488177038e 0x14402a84df0042 0x130422580c507fe)) (q (w 0x121c62580031cb6 0x3b407481fb08de 0x31c445b40ed813e 0x21a46c487bc848b) (w 0x109a1f6cc711102 0x3a60748be701da 0x3b60108c711c21 0x1c3c66c85e9018d))) (q (q (w 0x2e4439d80ed13fa 0x31e06281810ab6 0x31c0c7855512ad 0x11b639d8cd8818f) (w 0x10e42ad8a211722 0xf843818699018e 0xf0424084830942 0x7f41cf84710cae)) (q (w 0xc22580c503f6 0x27c01480ff0796 0x390a063c0e9094e 0x14cc68b44c1838e) (w 0x137e0be81290982 0x321227fc53303f9 0x130402989fd18e2 0x1c0c34c84df006a)))) (q (q (q (w 0x112c27f84370942 0x11d42438c4b0796 0x137e23783c107c2 0x92227fc5cf0eed) (w 0xff427f819f1a9a 0x5c402789fc89ff 0x345c09480210392 0x13fc71d817d1baa)) (q (w 0x112c21a81fb03fa 0x5c623784871896 0x7f40108e3b1ba9 0x2004737823c89ff) (w 0x13fc4fe82130526 0x255c1e5844b1456 0x137c0b8853300b6 0x11bc23a83c107c2))) (q (q (w 0xf2c00180c5018e 0x129c04f802901fe 0x31c438f400381d2 0x1c6c08b89fd018f) (w 0x35e20b8c80503c6 0x269a0b8c17106a2 0xc0b88b71090a 0x3a4253802901fe)) (q (w 0x32f226fc05b013e 0x5c426f89e3086a 0xc5ba81eb03ce 0x3a4253802901fe) (w 0x37dc4824003813e 0x3fe1ce8eb081d3 0x41c0148505084d 0x12720b8c003013e))))) (q (q (q (q (w 0x231c25c81eb958a 0x14594439d91ee 0xf1400181070052 0x5c604f817108de) (w 0x154226fc4b9173d 0x127227fc7711af6 0x8ac5a845059252 0xcd4505422b89a2)) (q (w 0x14fe5ba856e89a3 0x5c42a0c4a7084d 0x1584205853e8ac3 0x2d1c0b884670ab6) (w 0x119e02d817108b6 0x5c422e8b4713f1 0x2d7c148453f80b6 0x9c6078c2113f2))) (q (q (w 0x31ec29f855b181a 0x119c0b884a70006 0x2d7c61082908a7f 0x383a2b0c55b181e) (w 0x255c2b5ce0b0646 0x87c016842707fe 0x15865f684390ac2 0x8ac62c832316b5)) (q (w 0x87e607821e8457 0x8d40068d210d2d 0x87c016820b1aae 0x8aa10fc05b004e) (w 0x154260821f0d82 0x1584515842707fe 0x3145f6802701fa 0x11cc29f80030896)))) (q (q (q (w 0x120c243855b013e 0x5c425184a70d5e 0x1244360421f88ce 0x109c1ff856b031e) (w 0x121c29f844b018a 0x128c25386af0906 0x5c410f8c0d08ce 0x1abc1e28b290ab6)) (q (w 0x5c423384a3094e 0x129c22286ae8457 0x111623381710946 0x8ac222802d0db5) (w 0xc2ad821f181a 0x8ae299821f82e2 0xffc5ad832312b1 0x117415d844b084e))) (q (q (w 0x14fc23380c50456 0x8ae0b884a7043e 0x255c222c05b1279 0x5c410f845d0456) (w 0x129c49b8a30843f 0x8ae02d821f02e2 0x220a233c05b126d 0x174c3bc8ea51a4e)) (q (w 0x8421b84351902 0x11ce10f8003018a 0x120c16d81110aa9 0x11cc4d3845b08ba) (w 0x3f410f81710946 0x27c001822b000a 0x13ac21342db80b6 0xb42b544739d22)))))) (q (q (q (q (q (w 0x44434b823513f2 0x12142ad84730aaa 0x10d4117845d090e 0xffc2178437134e) (w 0x3f416d842708ce 0x129c10f822b000a 0x31400181710946 0xe02d809f0896)) (q (w 0x156c5c2801d0c99 0x116c5ff842700ae 0x27c07b8105094e 0x7602d8003134e) (w 0x40c60d80270eb1 0x269c24184811532 0x27c00e84750006 0xa4518401d80b6))) (q (q (w 0x118454c81031836 0x120404f801d08ba 0x16c4d384830006 0x5c62e7871e803b) (w 0x74404421f8e0a 0x8ae238839e803b 0x3e404f81fb03f9 0x84c65b42db8006)) (q (w 0x17e2217c29302f2 0xafc1608d3f1066 0x27f4109824d0526 0x20245ff81fb09ca) (w 0x10dc4d384350902 0x27c00e80f501f2 0xa4200ec05b0006 0x8ac23742bf885e)))) (q (q (q (w 0xf041e28e748457 0x58c0c482bf0456 0x7404f8bff03f6 0x10be00180f901ea) (w 0x220c42c85bd1111 0x119e3d788791102 0x126a217c42f1441 0x2daa239c55313a2)) (q (w 0xc92035c06b172e 0x1b645174325865a 0x10e42a980110e3a 0x8425d81b5064a) (w 0x2dd467f8d1517ee 0xc07a809f17fe 0x2a6a192c42f05b6 0x12042428c8f160a))) (q (q (w 0x16c0db8b470aa6 0x7ec36b898709d7 0x1ac4646849c8a7f 0x271402d832d0896) (w 0x10ac27584810e26 0xa7429f83af168e 0xa7602d81fb036e 0x10e46dc82fb03d5)) (q (w 0x39400e80c50896 0xbee001842f05b6 0x157432d84750c1d 0x13ae21389fb0816) (w 0xf842398b05191d 0x12142f484eb0796 0x331c11583c10902 0x844008e93057e))))) (q (q (q (q (w 0x112c06281b7053a 0xb6c07a80e5003a 0x3e419281fb085e 0x16c17d809f0006) (w 0xe1c66a8ebe853b 0xffc205847510ee 0xf2c23944eb8896 0x1e3425d84eb084e)) (q (w 0xbec03b829d1b72 0x27c22580c5064a 0xc07c80e5003a 0xa5c15f407785b6) (w 0x1b6451783af0042 0x233424d83450e06 0x12042428b05191a 0x19a421c8b470ee2))) (q (q (w 0x10bc16d844b018a 0x7ec072879510f2 0x7407a8077100a 0x16c04f800301f2) (w 0xa7421c8db8853b 0x10bc07283cb084a 0x8214ec01d0006 0x2c1431a8bf50a86)) (q (w 0x1c0c36c8b72857f 0x3234466849d068a 0x11d41c388cf057e 0x15c0c78481090a) (w 0x109c4b38b470816 0x20140fd8861053a 0x10bc03b88790f2a 0x39407a80f905b6)))) (q (q (q (w 0xc04f844b018a 0x233a03bc05b003a 0x59c5618e990c8a 0x21c3508685015a) (w 0x8b412e82f708fe 0x378c450810d062e 0x1c0c36c86890d7e 0x233424e8761030a)) (q (w 0x200c22580c5191a 0x1e5443c83351182 0x13f462540f5908e 0x120415d8d24830b) (w 0x2c1475d41fb803a 0x173c46482bb090a 0x3d40fd801d118e 0x300a07ac01d00ee))) (q (q (w 0x11742ad8e8f0c22 0x231c2e788c90576 0x3d400f80f7094e 0x74001884710f2) (w 0x184460740f580ee 0x7ee03b800301ee 0x31400f8c8f03d5 0x97603b801d0896)) (q (w 0x315c28a817718a9 0xeac2a9855106f2 0xc5214ec6d10e26 0xc6468382bf83fe) (w 0x14402b829d1362 0x120c22d840d00aa 0x16c5a3842b090e 0x974062855b03f6))))))) (q (q (q (q (q (q (w 0x7ec22e8b4683f7 0x1b6a0fdc05b04ba 0x18d455783571b56 0x10ac24286b1160a) (w 0x1dc00184a3168e 0x97602d80f503f6 0x1ac08c839302ed 0x311c0c482091a06)) (q (w 0x341c0108a53052a 0x12142068b050a0e 0xaec20a8481090e 0x306c0c280270052) (w 0x27c0fd825d0206 0x3d403b801d0006 0x1b7442b406b80b6 0x13cc2a985130dea))) (q (q (w 0x39fa08cc70b130e 0x46436b83af145e 0x15c42284390eca 0x3dc25187f10816) (w 0x1dc001809f0896 0x12ec0f5411987fe 0x1ac3c48119003e 0x3d403b844b018a)) (q (w 0x18fc2f48e8a80d7 0xaec24084851b16 0x1dc04f8103004e 0x129c01986388233) (w 0xcb45c981190946 0x2e4a019c07700d6 0x1ae02d832d0d62 0x391a08ccb051c8d)))) (q (q (q (w 0x46444384c717de 0x121422e855b00d6 0x128c25384150576 0x20fc3c680f5018a) (w 0x2c82035c0770066 0x1ac00f84bb158a 0x112c019878d107e 0xa7a019c0f500ee)) (q (w 0x1fc437780210406 0x39dc48b8c0b17fe 0x1dc04f80c50e0a 0x1ae251800301ee) (w 0xfd443e8e750311 0x17e207acb9b181e 0x27c27280f50ab6 0xc07b8077003a))) (q (q (w 0xcc03580550812 0x3d6252840c80d7 0x306c0148027082a 0x1ac04f80770206) (w 0x11ba019c03309ca 0x21ba035c3c5080e 0x2e1436d4095812a 0xdba08cc40d00ae)) (q (w 0xa4453886390bf2 0x616242840d00ae 0x1ef447b851509bd 0x289c63886f7116e) (w 0x44408c81851442 0x7422581890376 0x1dc00f80e307fe 0x1542378475142a))))) (q (q (q (q (w 0xcc073806b081a 0x31a035c09f0006 0x1ac20580c797fe 0xc04f803301c6) (w 0x23e416486b68067 0x20a442788f710d2 0x1bf45108c710e5e 0x31421383cb0942)) (q (w 0x120403b801f0896 0x2eb2035c09f08e2 0xeac6728e93175e 0x1c9451586390db2) (w 0x44438180ff0746 0x2ffc2508eb50382 0x62458183cb0206 0x195c240806b084e))) (q (q (w 0x112c062801f08e2 0x190c019801d0006 0x192c1cf82e70ab6 0xcc2a0809f00ee) (w 0x2424253897080d7 0x128400f4119884e 0x112c06283cb094e 0xcc0358118830b)) (q (w 0x466019842680d7 0x55c08c8029018d 0x1ae001809f00d6 0x288463886f70739) (w 0x15441c38db08233 0x352446441eb918e 0xe1c58288ff16b6 0x80e0dd881883f7)))) (q (q (q (w 0x82627b83871451 0x97645888610046 0x25412e84b9158d 0x173c0fd82030a66) (w 0x31408c8bff03d6 0x285400e80030896 0x11d4081801f0796 0x11bc1e083e1090a)) (q (w 0xa4253809f00d6 0x271438986fd13d2 0xcc2138077030a 0x1ae04f80c68067) (w 0x10542138b7501e9 0x139204ac06b0052 0x38c00e8db90872 0x1ac04a80030066))) (q (q (w 0x8bc243849080d7 0x36e40cb8433127a 0x7460d84a7084e 0x1ac019818f00ee) (w 0x63c4b3409580b6 0x4a41048b5a818f 0x3d621c8e6b0312 0x3d40c788190b61)) (q (w 0x31c0c286fd13d2 0x11d42378c4b090e 0x63c00e809f0896 0xc04a80e700d6) (w 0x37aa00ec0770066 0x740018033031e 0x15742fe400380d6 0xce02d83c8803b)))))) (q (q (q (q (q (w 0x1362035c05b1355 0x16c548407780b6 0x31e02d8a96812b 0x24e207ac05b1431) (w 0x16c21d411980b6 0x7ae02d8954830b 0x3a0fdc05b09c5 0x16c006400f80b6)) (q (w 0x82602d8a62801b 0x241a117c05b16d1 0x16c298425d80b6 0xa7e02d8b6c853b) (w 0x300216dc05b1625 0x16c59d42e780b6 0xbee02d893a85ef 0x31b2192c05b0ea1))) (q (q (w 0x16c39c436f80b6 0xe8e02d8cda873b 0x2a3a1e4c05b19d5 0x16c61343e180b6) (w 0x73602d81cc885f 0xf42219c05b1a05 0x16c29443d180b6 0x11be02d853a8877)) (q (w 0x13221aac05b06a9 0x16c663447180b6 0x110602d844088e7 0x36ea241c05b1985) (w 0x16c61b448580b6 0x124602d8cdc890f 0x106224dc05b1c0d 0x16c744441980b6)))) (q (q (q (w 0x129602d86308947 0x2ba2253c05b1729 0x16c65744c980b6 0x137e02d882089b3) (w 0x108a031c05b00c5 0x16c11e442380b6 0x138e02d8648847b 0xaba134c05b04d1)) (q (w 0x16c4d142af80b6 0x13de02d881e89d7 0xb620dcc05b0371 0x16c15842d980b6) (w 0xac605c816e80b7 0x2c6a27ec0cd1a1d 0x189a283c19501b2 0x1d721d4c73f0752))) (q (q (w 0xf241944529989e 0x2f021e4c1f70696 0x377a298c3b70772 0x21f229dcaf10006) (w 0x14ea29fc2fb01e2 0x150e2158541845e 0x11043288d1d0f1d 0x1cbc3d8888f0be2)) (q (w 0x1bf428d85130db2 0x36455f88390e06 0xedc1dc83b50766 0x1f4c4d6839a8ac3) (w 0x14cc43984970ac2 0x2234322889b04f6 0x114c29845618c96 0x12c42c78899066e))))) (q (q (q (q (w 0x222c29d8b9b0e96 0x21cc322889b0ac2 0x114e63885330ab6 0x6ec539837f0f61) (w 0x1e3c0c6818b0252 0x31406c80cd0fa6 0x1ccc33e8701157e 0xee416485f70e6a)) (q (w 0x145427a4531876e 0x32443d8888f111a 0x63c0dd81c3042a 0x62c3c7812917f6) (w 0xed406280cd031a 0x13d62298c71076e 0x13ec10a8c911119 0xedc1da812917f6))) (q (q (w 0xcdc3aa87b08ac3 0x4446c588990376 0x63442d88731502 0x20d22b5c189031e) (w 0x306c3c78a53066a 0x27a42b0818d0ad6 0x1c0c37e86d90d7e 0x21cc18784f5157e)) (q (w 0x13d624b845318e2 0x347437883611619 0xd841d54561866a 0x110444781a315ee) (w 0x1e3c2838b0d0f62 0xb621b0c8730ac2 0xfcc44d81a312d6 0x362c305888f0916)))) (q (q (q (w 0x22642cb855f1ab6 0x1e3c1b0832d066e 0x1b6434c86bf0ac2 0x1f4c06c8abf0e06) (w 0x21cc24b853109ea 0x1da16cc45310b6 0xd8629d83d9082a 0x4a40958be10f61)) (q (w 0x123421c8adf03aa 0x7ac20a8be70912 0x14ec25883d9111e 0x324191888d02f6) (w 0x1e3c0cd83b7076a 0x216c16c888b06c2 0xfce21a887308a6 0x1e3c229c1ff136d))) (q (q (w 0x39c21a815f0b16 0xa5c15b85e9018a 0x1f4c173853f05f6 0x31c416c888b07e6) (w 0x5240b9415f90e6 0x57c44942b7853a 0xedc1da8e6682bf 0xfce2ea889285b3)) (q (w 0xedc1d984b91621 0x2566ca809489eb 0x2242298c60d0c71 0x57e0af855f87e6) (w 0x3af22b0c4d30a75 0x20922b5c3b70766 0x224a2b6c8950ba6 0x57c2b7c8950b9e)))))))) (q (q (q (q (q (q (q (w 0x1656638889282bf 0x2bd204ac50d0129 0x223c6dc82d90a26 0xd4426482d31482) (w 0x214c6c58b811136 0x21042cb84570dee 0xb4e1cf888d02be 0x86e1db83b50435)) (q (w 0x115e28983871135 0x223c3b581b70436 0x2234439818508e2 0x115c4464471873e) (w 0x12e44454457873e 0x1f4c072854d1156 0x1c1c0d1830d0e26 0x152c22b84f30436))) (q (q (w 0x210443983b7076a 0x86e1cf888d02be 0x11c410d8435111d 0xb4e16988990437) (w 0xb6428987071601 0x223c394818485b3 0x226c10d889905b2 0xb4c258839f111a)) (q (w 0x2cca0c2c55f070e 0x6142b7421b95e6 0xac41d84ac830b 0x4fc3c286cf1516) (w 0x6140a281430282 0x258c0af884101f2 0x1b3a015c15f1082 0x24658876b1bde)))) (q (q (q (w 0x223c439818f036e 0x1b3a004c15f1082 0x210465888191bda 0x12ec588414582be) (w 0x240a281bb0f1e 0xac44583b70766 0x3e417d4009911e 0x622015c15f1082)) (q (w 0x394149805314b2 0x273410989fd1982 0x57c42080090b2a 0x15b2004c3f31122) (w 0x1e3c1a88bfd1b16 0x31425884bb1132 0x222c70184990ad6 0x57c42083b70766))) (q (q (w 0x1ccc380855f0056 0xee400482c30bee 0x264478185076e 0x1652015c37f1bb1) (w 0x13d4445414584f6 0x22542cb8c0d1132 0x6142ad870f0b9e 0x21cc00487d30346)) (q (w 0x5144128213111e 0x260af88410abe 0x51636c8e97075d 0x7aa004c0091125) (w 0x57e1ec853b0996 0x224c2e784351129 0x359421940098012 0x37bc3fc41858792))))) (q (q (q (q (w 0x2222169c82d1d5a 0x116c01942d98346 0x3dc078899e861b 0xc3618683e08767) (w 0x1f421dacabd02f9 0xc043c687690332 0xede30684ec8603 0x1e2a1dcc1390769)) (q (w 0x1b645c183af14be 0x23da1e4c89f0e3a 0x3cc23c43e19d9a 0x69e0d3875481e7) (w 0xfce43c8c5d10ed 0x23fa22bc1bd0f4d 0x14941cc4471870e 0x132e6828d3c8733))) (q (q (w 0xd6a27ac19b1105 0x10dc464435b87b2 0x220c3f183fd0346 0x14ec26d82348a9b) (w 0x15ae4e680208abf 0x33d22b6c47909c9 0x1f8c2b7c8831196 0x22a46c68ea48b2b)) (q (w 0x19ec3688af7104e 0x1ab401586c90d86 0x4a42ca879d1106 0x54c3f180a30136) (w 0x21ac16481490f7e 0x22a2051c85102b6 0xa1472a459995ee 0x21ac3f181291b06)))) (q (q (q (w 0x1ab40ad88cb0f7e 0x840a481531106 0x26c4e680a2850b 0xe7c14284e50142) (w 0xa1635688828147 0xeb41d58229011d 0x18a2047c6d90cfa 0x18a2114cb0d125e)) (q (w 0x350c3df45a79d4a 0x350a2d9c18f038e 0xdc15b87bf050a 0x25c16185b3023a) (w 0x1f8c003800b17ee 0x2c5fb856c806f 0x368447f411d800e 0x84c529456d8c86))) (q (q (w 0x16f6272800b0b67 0x173647985d70042 0xb0457380370f39 0x294c14881ff052e) (w 0x7cc0fb82f904a6 0x214411d82e101b2 0x840c687e30b9a 0x2fdc1cf88830bae)) (q (w 0x23cc43580070016 0x23fc08e88a90146 0x220a01bc4f104d6 0xbd43f1411d9bf6) (w 0x7fc2c388ea83e7 0xc6c11f85570af2 0x1cbc35d81230bee 0x1a4c34a83cb0962)))))) (q (q (q (q (q (w 0x3643298e631242 0x112c1cf800707fa 0x1f8c23488a90132 0x26604f80a3031a) (w 0x66449082110f21 0x2b020ccc8a90f3a 0x66404c832d07fa 0x364231844b0ef2)) (q (w 0x27c051818d0fc6 0x118c22284691152 0x294c0ff8a4a8133 0x666213864b0796) (w 0x292c1fa81ff0b11 0xcc1f183d3079e 0x286c3758199080e 0x1bc335855b09ca))) (q (q (w 0x11143bc809900e2 0xe7c40780830016 0x1f8c06c84630896 0x22a404f80a3031a) (w 0x139204cc00908d2 0x27347194199939a 0x26204fc09f014a 0x21441cf886b0592)) (q (w 0x266510864b013e 0xa4414b83ad1105 0x15b40c783670482 0x1ae44d886c50da2) (w 0x31452981ff0636 0x28c0058189031a 0xe7c43582c91442 0x1ae470e831a813f)))) (q (q (q (w 0x21ac1648a210016 0x18e2052c0c5073e 0xa742858407053e 0x13945e7811b0bfe) (w 0xc3c479832d1d4a 0x190c47f88830702 0x1534505423b90d6 0x220c164855b0476)) (q (w 0x8ee435864311fe 0x8ec3ce819b09a1 0x1f8c1cf80c5014a 0x190c47f8883013e) (w 0x29643580a30132 0xcd4064819b1415 0x29c057879d0337 0x21ac1cf8883014a))) (q (q (w 0x23fc01b809f0fc6 0xde05180990c86 0x166204ccc2f0b29 0x1394364855f0cf6) (w 0x2643ce88830056 0xdc3df8285185e 0x156c164809f0fc6 0x214201bc86b073e)) (q (w 0x192c51080370b7a 0x36f44cd802a806f 0x27e22487548133 0x2322051c1c30685) (w 0x146c4a088ff0906 0x4fc3df80371172 0x90415040a5979a 0x288404486788477))))) (q (q (q (q (w 0x236440788831196 0x2b2c43581291172 0x4743df8037000e 0x29405188c9027e) (w 0x84c45d40a3979a 0x22a46f28ac6814b 0x12d42df8606823b 0x5ac32c82ef097e)) (q (w 0x27143a78317093e 0x19b436886d31362 0x146c6be83351586 0xe1c3df88ff1106) (w 0x104408e88c9037e 0xf2c1ec818f1152 0x2c4798a310686 0x28c3ce80371172))) (q (q (w 0x139400480a510a2 0x31425b411d9442 0x1e7401b88b9031a 0x3704454813f0146) (w 0xd0a170c0a3023a 0xb8617088c9037e 0xbd6556809b12bd 0x1bfc15c80c51885)) (q (w 0x23243c889411ba2 0x22a422780a305ea 0xb8401b88b9023a 0xf3e3b18a2085eb) (w 0x220c1e9c335013d 0xf8e4288779034a 0x32d41cd824b1b31 0x288413d818d013a)))) (q (q (q (w 0x332c20883e310d6 0x28c3ce800b000e 0xbd43df80371152 0xf8a04ec11d05c2) (w 0xdaa1f1c30f019a 0x1b6433e83ad0476 0x28844e686688477 0x8ec38684fb07fe)) (q (w 0xf8c42888831196 0x26c0508acb10d6 0x1de40d2809d0252 0x113c17087bf05ea) (w 0xdc45c80071152 0x27608e80a30f3a 0x3c4051c2fb09c9 0x262c5b9409d813a))) (q (q (w 0xcd40d340f18a26 0x11ac26a84aa823b 0xeba0d3c8a901c2 0x26f434886d104fe) (w 0x22e44358b39180e 0x220c3ce83350a7a 0x2743f180370a66 0x26f414b8ca68477)) (q (w 0x8ec4418335141a 0x28843ce853d09ea 0x2743f185331672 0x97427b423b806e) (w 0x8ee11d827f89be 0x2f8400e88ad1441 0x84423280b70916 0x214416e800b0852))))))) (q (q (q (q (q (q (w 0x13dc21b842f0476 0x32c17288a88477 0x2743f18381121e 0x14cc4358b3908e2) (w 0x63c04e87e3006e 0x8ec44181c90f3a 0x2ce475442e1865a 0x23fc29982f590d6)) (q (w 0xb841f1c851070e 0x1e7404e87e3006e 0xb8611d88830392 0x82224c38108e1) (w 0x2ce422489131306 0x2743f1803710d6 0x72c3bc8883031e 0x14cc16e82e10476))) (q (q (w 0x7243ce888307c6 0x2743f180370476 0x2c07d80a28477 0x23f425e87a88147) (w 0x2844ea8327079a 0x146402282730cce 0x72455a850d0a2e 0x27bc73e80d7015e)) (q (w 0x1c2c48a85f512a2 0x20c388867b0e02 0x23ac32788d9101e 0x2ce46c280210ea6) (w 0x8ec45c809d0fc6 0x220c4358381006e 0x72413f40a18012 0x28c05088a884e7)))) (q (q (q (w 0x1b4412b81da8143 0x12c2dc8341067a 0x243c191879d0d22 0x31406f817d0772) (w 0x28c454844f0142 0xe046c2823b11b2 0x21ac04e87e31672 0xf3c01b88b91106)) (q (w 0x2860af84e48097 0x103c24e84b50a4d 0x1a543848323137e 0x236422785f50196) (w 0x1e7443587e31172 0x28445440a38012 0x152c04e80370146 0x23fc322823b02ce))) (q (q (w 0x72403540a18096 0x12e02588ff0142 0x12c050c43707f9 0x1e1c2d3404b813a) (w 0x30a44e2873f00d6 0x139c45488fd089e 0xdc45c84b109aa 0x12c428809d0fc6)) (q (w 0x72427b81c90476 0x72629d84e48147 0x31e27b8429018d 0x4a405bc0b717c1) (w 0x1a6459584290422 0x1554258869d0e06 0x1de406388a9085e 0x8ec01b88b90016))))) (q (q (q (q (w 0x1f8c051853d0f3a 0x10dc0258851013a 0x21ac59c8b1c818f 0x134c11a84e484af) (w 0xcd412b81c91ca2 0x31c0c7879d1106 0x12c42880a30a7a 0xdc04e87e30476)) (q (w 0x1a6434480148393 0x20ac381806f0db2 0x321a00ac0090d3a 0xf2c4ea85190802) (w 0x23cc0388a310cce 0x2c5958653026e 0x22e446c880f0106 0x2404e87e3006e))) (q (q (w 0xf2c2ad858c84ff 0x346c25084e503fe 0x9fc34a86bb137e 0x5425f84b5089e) (w 0x220c0e58779066a 0x214429e80c7031e 0x2743f1823b0096 0x203c46c80371172)) (q (w 0x72445480a30f3a 0x5432288fe802b 0x63c441833504ae 0x28c3ce853d018e) (w 0xdc11d804b10a2 0x29ca00ac09d0fc6 0x35fc322886b128e 0xdc04e87e3002a)))) (q (q (q (w 0x35fc0be86930d8a 0x2743f18037002a 0x28e2d688f28097 0x28c32c8d7d1105) (w 0x12c47f851b09f2 0x1d3c4f487bf1172 0x546bf817d0d26 0xa1404e87e3006e)) (q (w 0x1392025c09d002a 0x2c29e84d5122e 0x1f8c02580d91152 0x8d2025c007013a) (w 0x387c54f855b18be 0xdc32640a38ec6 0x28e02588510146 0x1e1c3ce8b7111f9))) (q (q (w 0xaf432f80cb0bfe 0x146c05188a9089e 0x35fc3df88b911fe 0x220c35680370fc6) (w 0x27400a804b10a2 0x843a984e48147 0x1ab443588cb1226 0x35fc02588511106)) (q (w 0x1de40628037002a 0x1f8c065879d03be 0x28c32280a3013a 0x39f45ab84a0818f) (w 0x1a4c34a89e9137e 0x22e422780c702fa 0x1ab401b87e31afe 0x31e04e80151106)))))) (q (q (q (q (q (w 0x134c2ad835b09c9 0xf420bec0c71152 0x22a400580fb0a72 0x28c0258851018e) (w 0x5f450b836e8147 0x31c454804b10a2 0x73c051855481f7 0x3ec00a809d02fa)) (q (w 0x28c2e182108147 0xe1c051c0c71152 0x1b4460f8670818f 0x243c34882ed0716) (w 0x3643fd850715ba 0x84207dc8511d4a 0x243c1968ea50a62 0x15540c7885101b2))) (q (q (w 0x37c0cc417d9106 0x244c010817d05ba 0x63c44180c71afa 0x69c0e685550ef2) (w 0x2743f180151afe 0x3ea0bec0a3006e 0x220c0c988d9101e 0x36140cc802081f7)) (q (w 0x14cc063886b11fe 0x220c07d82dd01be 0x22a40e687790326 0x20c0be84d509ce) (w 0x546bf87bf1172 0x28c01b809d0fc6 0x3ee1468692818f 0x2b0c14b82eb1d49)))) (q (q (q (w 0x139414686d305a2 0x35f447f87bf11e6 0x1f8c6bf88b91106 0x143451084eb006a) (w 0x5404e80c7006e 0x64e06c890e82fb 0x2dc431c8851065a 0x66430682108333)) (q (w 0xe1c12e8d7f1afa 0x69c441803502fa 0x1f8c00a80a3018e 0x15ba063c037013a) (w 0x5f66bf88510a66 0xd0419e89610055 0x1a4c48782430d8a 0x22a46df80cb0e7a))) (q (q (w 0x14cc257886b1196 0x1394479817d061e 0x31c3ce8dff1106 0x35fc3df88d90106) (w 0xdc04e87e3002a 0x3a940c940158146 0x2b7a015c88310a2 0x220c0d180a381b2)) (q (w 0x19ca063ce1910a2 0x2433a40cb8012 0x64e00483bc82fb 0x199a0ccc0090dcd) (w 0x2402441a78012 0x7260048bb28093 0x15da0e6c0090a39 0x240ee41cf8012))))) (q (q (q (q (w 0x8ee004852c83bb 0x1d213fc0090965 0x2416540758012 0xb4600483648597) (w 0xdca170c0091b2d 0x6ac3df40098012 0xbb60bd8dc685d7 0x24a193c17b0069)) (q (w 0x9d41e340938016 0x1360fb804c84eb 0xe42176c2ed1421 0xc3c3ab433d820a) (w 0x14ec41d8acc8683 0x156c67c8a0886b7 0x33e46384365873e 0x23dc1a88d8a86df))) (q (q (w 0x12c425c8de706e7 0x306436b89870aa6 0x2a1465688c703fa 0xdbc47c8881086a) (w 0x156c67c80210872 0x10741b2840b073e 0xe7c2ad8cf90872 0x125c33443658c96)) (q (w 0x3a421b7c40b000a 0x2521c5c95715da 0x258c2858c730256 0x267414b8cbb0526) (w 0x38340108e8f0a4a 0x382c7238d071c12 0xaec22d84e30b62 0x7f42188439086a)))) (q (q (q (w 0x192c205836506de 0xd9602988af012b 0xd941b7c0951441 0x6244fb828486cb) (w 0xc9e04a8327031e 0x2bfc12682c10525 0xe464fe82131a7e 0x13921dcc8330581)) (q (w 0x28841cf855b0722 0x143344391812a 0x2a041af43bd8816 0x393c06282970936) (w 0x10cc0fe87850526 0x60c1098cd9049a 0xf2c27289fd150a 0x109c2168d6d086e))) (q (q (w 0x156c1c8836f04f6 0x1407f8365064e 0x2541cf840b0016 0xc42187e4864f) (w 0xe7c205890909c6 0x2545108327012a 0x2e1204ac6430c96 0x102c542800500a6)) (q (w 0x26747474327812a 0x14347058e471c1a 0xaec22d84e30a16 0x254193802d1212) (w 0x139414b840b150a 0x142a1b2c40b150a 0x242421d821108b6 0x30e43fe436f8816))))))))) (q (q (q (q (q (q (q (q (w 0x93432184270526 0xdbc1b28005170a 0x2542058a85064e 0x8e65c98238864f) (w 0x28e21b2c9c30fb1 0x1e9452487d90a4a 0xdbe53487d10fd2 0x29721b2cac706c9)) (q (w 0xe464ac84ef01b2 0xf1e25881251919 0x2b84352808d0249 0xe400683c71386) (w 0xe4421c8bd503a6 0x109c1e5890906de 0x1400581070816 0x14c14a81ff14e2))) (q (q (w 0xc9c00f864301fe 0x55c01a839f0252 0xdbe04a815d029a 0xd921c8c39113f1) (w 0x16c258829f0d4a 0x19a421383cb06de 0x32ec1c8842b000a 0x190c0a680ff006a)) (q (w 0xe7c029829503fe 0x7c094815d02ae 0x10d42058095064e 0x53409480ff0722) (w 0xe7c321815702ba 0x7fc04a8327003e 0x13ba1b2c053052a 0x142a1b7c9f901b2)))) (q (q (q (w 0x2c51582270456 0x8ae1b283270816 0xe461498c391881 0xebc2a38d1b107d) (w 0x1f9a1e3c6d90d7e 0x3a406c82c90d6e 0x126425089cf10ba 0xf3600f87030e6a)) (q (w 0xf1c19681231725 0x12040c68829079a 0x138c05f844b0006 0x23ec2c2806d03fe) (w 0x341c882970bd2 0x25400f84270796 0xe7c2ad864b0c86 0x19a45d780390576))) (q (q (w 0x2b540028909064e 0x102c1b28439086a 0x9bc02c406d9d26 0x29c47294391849a) (w 0x37f202cc39100b2 0xd7c23343c784ba 0x1a940b7819101fe 0x2c9431c81250606)) (q (w 0x185c0c48107078e 0x10dc222807f00fa 0x34fc2cf81b90582 0x16402782890b0a) (w 0xf2c00582970722 0x190c0028669084e 0x254193801f0c96 0xd94205839f0ab6))))) (q (q (q (q (w 0x366c360405980da 0xee0c781890076 0x1a941a689d70471 0xa7405f84c11bde) (w 0xb2410640bf803e 0xeac4ac84ef0da2 0x48c03d8120824b 0x1ee08381d1017a)) (q (w 0x1ec34781c10311 0x119c092832d0c7a 0xf1c01d80bf01fe 0xf2c4848437088a) (w 0x1b41cf864b0c86 0x109c04a8c3903fe 0x2c14980f50416 0x90400283270cd2))) (q (q (w 0xd9402c8291009e 0xb244ac403b8816 0x6344fc80d91496 0x142c225800309de) (w 0x7fc01d822b0876 0xe7c03680590526 0xc9c00f83650c96 0x102c21389090796)) (q (w 0x166404803b812a 0x9b2036c03b1441 0x4441de8d8b18e2 0x20c40c481d701ce) (w 0x16456a803b012a 0x143415d83c7073e 0x1b43218909053a 0x2a14683407b8816)))) (q (q (q (w 0x358c3cd40bf820e 0x32345c9884f10d2 0x7c1de8b0518e2 0x74c05f830d0276) (w 0x1414e848f00f6 0xec01080950016 0x109c1e5890900b2 0xf1c1cf864b0856)) (q (w 0x1ee205806d0576 0x22044348ea711ed 0x31c405fc8f9109e 0xef441483cd0db2) (w 0x112c001845b1062 0xe7c1e3807b0a16 0xf2c15d86430c96 0x102c56a806d084e))) (q (q (w 0x16602c803b012a 0x1ef416480ed1c2d 0x23e442788690fc2 0x1f2402c406d98e2) (w 0x10d45f240598076 0x1640ab814d0872 0x1ec2e9828480f7 0x55c0a6803b0042)) (q (w 0x10e4036407b80b2 0x53401d86431442 0xe7c03d815702ba 0x1fa201dc09500b2) (w 0x324a02cc8cf05b2 0x1704314406d8426 0x314490407b866e 0x5540a080fe812b)))))) (q (q (q (q (q (w 0x233c514899c81eb 0x32ec14b89f11112 0x55443881570b9e 0x41e47c81410f8a) (w 0xda2088c97716ed 0x76a023c367008e 0x29cc1b6837b06fa 0xb240bf86930d8a)) (q (w 0xfe01f83ac824b 0x4ee19a80c904ad 0x1a4c19186c517a1 0x36457b844f029b) (w 0x23cc2ad855f003e 0x7f20abc2c9061e 0x2b6c0dcc0c505f6 0x2ce443582c904ae))) (q (q (w 0x10e02181da83a3 0x1e742ad855f09c9 0x2ce456d81fd0276 0x73a09dc86b0592) (w 0x98c32c41d380de 0x15ec18b41db870a 0x2e3a106c0c9033a 0x17bc567422b833a)) (q (w 0x64c16781370a22 0x1a0c34286b3034e 0x5c043847f015a 0x674087810d07d2) (w 0x1c742a9401785de 0x18ac18c80170d12 0x8ac3a286bd148e 0x131c0ce80c9041a)))) (q (q (q (w 0x21e0d3866e802f 0x32e2056c93f17fd 0xacc723410d836a 0x4341a188191a82) (w 0x33340da818f11ba 0x33a2086c1090a96 0x152c0868c710212 0x30d41a18bfe8213)) (q (w 0x1782086c0211032 0x206461a801101ba 0x10142d88957031e 0x61a087c54b0212) (w 0x17844ab4137986a 0x38c06e8eae830f 0x16c408781b7030e 0x152c0c7840512ae))) (q (q (w 0x864053410f8212 0x21640d187ce830f 0x23e130808e8327 0x67619d80c915b9) (w 0xdb2106cac917f9 0x672115c96514ce 0x25d4450419d8592 0x34341b6423994e6)) (q (w 0x95e35e86c912ca 0x98618c81ff0b15 0x12aa131cc090a1d 0x202061c0c311e2) (w 0x3dc2f04081883e 0x1da40d287ae81ef 0x294c01041a592e6 0x64e0c9886084db))))) (q (q (q (q (w 0x3a4426a846f0aa9 0x3dc0c7830112ae 0xc475c428587ee 0xc02018c0f7050a) (w 0x1212142c0f7086e 0x8de1498295046e 0x3ac08f80bb0421 0xa14018818f09aa)) (q (w 0xa1407584d50186 0x1e0188007031e 0x63c08f80bb0889 0x3ac4ab86c10062) (w 0xc607b8007199a 0x255c01884cf0889 0x1e07b8007199a 0x1782018c5cf197d))) (q (q (w 0x3ae0cb80c381ce 0x3aa07bc4b10a75 0x101208fc18f04c6 0x47e08f80e70212) (w 0x335c17d845713c5 0x3ae0758007023e 0x30e07580c31b71 0xba2075c1a505d1)) (q (w 0x1fe400881b11302 0x20640c78c09000e 0x26040754007831e 0x30a003c0c3000e) (w 0x1c12003c007086e 0x67c3bb40118096 0x8941a340c38fc2 0x384c2e881f281d7)))) (q (q (q (w 0x183400e411f8a76 0x25220d2c45d003b 0x1dc29d8e13023e 0x33344ab842d0872) (w 0x9cc748411f800e 0x1c0d8c4370602 0x2f240104007823e 0x384c2ea8cbe823f)) (q (w 0x2e41c9816e84c7 0x110c0cf8a688173 0x50409f871e82df 0x2e8a142cc35172e) (w 0x1ef2148c00507ba 0x33a465681af050a 0x63c2a58881197e 0xa16001818a835f))) (q (q (w 0xc6c69b838301d5 0x1aec3898a7303b6 0x1a5434886c50e9e 0x36457b8adb0d26) (w 0x9fc2a940eb8592 0x6c18d41db8a42 0x36434889b10ca6 0x11a41ed871e853b)) (q (w 0xace01d84ab095a 0xb3e0d7857b19f9 0x2bf216cc1af1715 0x15ea140c1ff0502) (w 0xa0460942e9835e 0x21a2140c2e9052e 0x2fa140c2810c8a 0x1d241408db10c96))))))) (q (q (q (q (q (q (w 0x6bc311830f05b2 0x22fc23e88b0817f 0x1c42140c7b510ee 0x92c01042d9818a) (w 0xba634e88bc8497 0x227a177cd450d39 0x2c9c3d4430d9312 0x144c22786010092)) (q (w 0x227c389872d138a 0x26fc03d849c8647 0x21c203dc91b0d76 0x1c22193c85f1aaa) (w 0x821a3c44f0a26 0x32c355434d97aa 0xe9c323435f840a 0x7221b4ccfd06cb))) (q (q (w 0x2ddc01f86d1053a 0x7261c082c9054a 0xba2152c12d0579 0x26fc4d289bf00f6) (w 0xba60fa88b8857b 0x1afc33e836916ed 0x24bc60943698db2 0x3a0a1c1c58f0c56)) (q (w 0xdc382439181b2 0xef606c8ab0874f 0x213c440894510d1 0x8dc5fe43cd916e) (w 0xf465c58ea6879f 0xf6e47f85cf11f1 0x34da1f1c3511771 0x12e41e843e98e32)))) (q (q (q (w 0x84c10683ce87a3 0xf3e1bf8238841b 0x2154482838114e5 0xe0411c43f7910e) (w 0x34f4682813c87fb 0x7f209ec21319ee 0xcb431540f781ee 0x271417b873f027a)) (q (w 0x21744c987a90f5a 0xf2c480858f03fa 0x39c43878c0d07e2 0x21a44308c710426) (w 0x2ada09ec55b10de 0x14ec25883f18272 0x101621c80ec8803 0xf647388a270802))) (q (q (w 0x24042f484d88803 0x102e2ad82130e1e 0x23dc25c840507e1 0x7f42058a2718e2) (w 0x4f62ad813d0802 0x10dc22083ed1a65 0x7f409c82710f36 0x31c40af886911ee)) (q (w 0x5ec09e840b0042 0x91c1118086827b 0x1b1435d86d106da 0x246434986950d22) (w 0x2b7406a80cf12a2 0x10ac03b878a810f 0x12c45f780c90447 0x20f4437853b07b2))))) (q (q (q (q (w 0x218442e850484e3 0x113c21a81fd01b2 0x20f458f827103fa 0x9c62ad813d10b2) (w 0x2b7c03b80c90f41 0x95a1f6c4b1119a 0x1dc3ca878d171e 0x129c1f6819d0962)) (q (w 0x23416484350856 0x95e2ad853b16be 0x251416480d90299 0x2334443885511ee) (w 0x2dba0a6c44f0272 0x273c25c82c9066e 0x20dc1be8e4887db 0x1b640d380cb010a))) (q (q (w 0x1ad43b2871d00de 0x34406b83f10872 0x2ac442388490fde 0x4e40bd83ed077a) (w 0x69e25c83bc810b 0x534042883f10f2 0x4e412b81fd086a 0x216326813d04e2)) (q (w 0x4f66c2844d0041 0x6e20a6c88111f2 0x1b2433d89151286 0x95e09c885507ee) (w 0x27f2138c085070d 0xf6463883f79842 0x84c0a2440190d2 0x218442e889e881f)))) (q (q (q (w 0x103c38e8435083b 0x31c4438823d065a 0x9c442c88690802 0x2b7c5124401810a) (w 0xaec22e8acd018a 0x57c29d84b10272 0x2141ec83f70042 0x1ad4467441f8802)) (q (w 0x103c38e8435120a 0x8f4124832d089a 0x532214c1fd04f6 0x100420f842918e2) (w 0x88a200c08504e2 0x218c258810b002e 0x10d443040178fe6 0x21c441e8b1f002e))) (q (q (w 0x233a00bc85910de 0x2b340628adf121a 0xaec03b845d1726 0x4e429d84b10856) (w 0x25bc5a8422382be 0x21e41f985130896 0x222409c853b0962 0x14ec00b8223086a)) (q (w 0x5e2008271010a 0x2c346d3822d0ce1 0x1afc48d838d075e 0x2d3409986050db2) (w 0x28c74a871d0e2e 0x218442e841d0a26 0x21bc3f9886303fa 0x21c441e8b1f086a)))))) (q (q (q (q (q (w 0x1004138808510b2 0x233c0518856810b 0xa3438a40a381d2 0x273c4238513113e) (w 0x274a074c84f0272 0x3a406c890d1aea 0x28e09c80a30702 0x21e406c84b915bd)) (q (w 0x10d4051883f110e 0x5c0fe80850272 0x91200bc40104e2 0x2161c380170816) (w 0x22c2051c3d907ed 0x3a621a88bd0d6a 0x103c38e80a303fa 0x31c4326823d065a))) (q (q (w 0x5c43b8085116e 0x12c40ff8382810b 0x4ce29d8c0d1736 0x2c3435e898701d1) (w 0xcdc2ad813303fa 0x21141648877117a 0xe1c00b885f010a 0x10d42a988b081d3)) (q (w 0x22c2111c53b0962 0x88c0fe83d1086a 0x22fc75386d7130e 0x22f4042884501d2) (w 0x5e00b885f10ee 0x5ec042c4390715 0x14ec42e4017802e 0x72c03140e98962)))) (q (q (q (w 0x72e2ad846c80c7 0x2882111c01712b1 0x14ec0fe422d8396 0x177c122c4b10972) (w 0x174c0e5802084e3 0x8b600b822c8397 0x5c4288ea50275 0x177c430413b845a)) (q (w 0xe0e074886f163e 0x1a644a881d31229 0xb2433786090e6a 0x2b6c0dc8adc83a7) (w 0xdf41bd81d30666 0x4e42b982ab007e 0x3b2c09d41b98592 0x14443838bca83a7))) (q (q (w 0x1c4c038806f01a2 0x1ad41f88ab10092 0x23429d81fd139e 0xcdc4e984430fde) (w 0xf461c181390ae6 0x7d407bc0f70bbd 0x211a1f8c7650ee2 0x7f41f680d90342)) (q (w 0x261c48a80c505f6 0xebc36886d70d22 0x5ec1e883f10556 0x16420d0c3830272) (w 0x31422287ab0176 0x273c2278ab11786 0x274c046836103fa 0xf4619683370d1e))))) (q (q (q (q (w 0xbec04680c51639 0x177c42343f18a76 0xfc40fe83ed077a 0x4e40e981a107a2) (w 0x5ec09d85cf0706 0xcdc07b41a1845a 0x22e4458884503ea 0x8b400b81a1117a)) (q (w 0x23842e781b881ef 0x68642a886f102e 0x2e4c0e9c53d15b9 0x193c0d0877d03be) (w 0x215412b81390592 0xcdc27741a190de 0x74a0d0c1a103bf 0x14ec04684d50592))) (q (q (w 0x7f473c8bda83a7 0x88c09c81a103a6 0x3dc11680170276 0xc207bc01716b6) (w 0xc60d188c902f6 0x28209dc0f7002e 0x4ec00b817b0396 0x10dc3b341a181ee)) (q (w 0x33f451e894e8397 0x63c180816f00d6 0x14dc16480070b92 0x14dc06c81cb086e) (w 0x67c2e4817b0342 0x2e7409d80f7000e 0x834010406b802e 0x4f41c383da81ef)))) (q (q (q (w 0x2d6c035801712b2 0x2c07e413b802e 0xa4417d83611d8e 0x211c4e785de827b) (w 0xf6409e8a1e82df 0x7f209ec17b0a76 0x5c464813d018e 0x31e11181390276)) (q (w 0x12c40ef85df1a8d 0x7d46a3413d8a76 0x7f40ef816f033f 0x5c0638ecb027a) (w 0x112401540c78276 0x1ac00b815f03fa 0x31c11181390276 0x18c54983ae8057))) (q (q (w 0x279447c83790da2 0x173c486890f0d22 0x13bc06c89430a0e 0x3b2c0af81fd03be) (w 0x88c09c80c70056 0x5c5ad813b002e 0xac2015c017173a 0x14c02e8e5b0842)) (q (w 0x294c4fe820d055e 0x282031c2130526 0x10dc061406b82f6 0x5c018806b0b9e) (w 0x5c5ce817b0056 0x15444918626802f 0x13141c482e10aca 0x73c168402b924e)))))))) (q (q (q (q (q (w 0xcbc364866f0cf6 0xc615382a306ca 0x82035c17d0399 0x2d3442b40c388da) (w 0x282a063c4b912fe 0x1ea09dc8cf01b2 0x111c1c5413d81b2 0x13a44fe416f82f6)) (q (w 0x2354405806a82fb 0x303407981e080d7 0x4ca079c6a30076 0x68629d808d066e) (w 0x163c43886010fd5 0x3a4638870f0c86 0x156c437886110d2 0x23dc2d98c708397))) (q (q (w 0x132c6bc41cd8076 0x35c11d41d38426 0x2edc141817f0302 0x77e38e86b48303) (w 0x1b6434c818116ed 0x31c432188f903be 0xcb419f81d30042 0x3cc0fe86a30076)) (q (w 0xec2d941818ab6 0x31c432188f883bf 0x72c0c083b103be 0x156c07981fd0972) (w 0xcb41d84181839a 0x190c0e988e503bf 0x206a106c8d518e2 0x31c432181d303be)))) (q (q (q (w 0x12e410681811016 0x7f40e586a30076 0x6060e6855b01e6 0xec0c085b3144d) (w 0x72e2368a208303 0x190c5c98a0b1209 0x78423c80c501c2 0x215401d8c0d07be)) (q (w 0x32c53c839081c3 0x1b4409a89b1053a 0x73616483ad007e 0x1df20e9c71d0aa1) (w 0x74a0efc2a30872 0x1a64389820d83b6 0x19bc15682d10d22 0x23842ed81df0cee))) (q (q (w 0xccc48280d9102e 0x7320efc855065e 0xccc0ef803f0262 0x24141c08855102e) (w 0x36432189051416 0x175c63880e103fa 0x21bc46688f710aa 0x5c0c0855b0ae6)) (q (w 0x77e300892681c3 0x3a458f864310e2 0x38400b818110c2 0x36f400c8e548447) (w 0x91c34881e90196 0xeb452b86d10486 0x190c00b40198256 0x12e406c82ce8197))))) (q (q (q (q (w 0x1ad2116c8c7109e 0x6b209ec13d0e2e 0x2b1c3f5871707ca 0x12e430085db0d6a) (w 0xe415a859a835b 0x48c09081c70862 0x1fc405781ad018a 0x31c046803b0ae6)) (q (w 0x215c1cc87ab0702 0x213c6388d510972 0xcb434789d3066e 0x88c0d081fd0076) (w 0x156c07080170302 0x4f442b40398196 0x211a063c4b90762 0x32c01c80c70276))) (q (q (w 0x38411181a103fa 0xe600b81810ab6 0xcdc11685cf074d 0x28840fe8d5107c2) (w 0xe4277823512b2 0x5c01d855b0302 0xe40bd86208073 0xe465f81a31a46)) (q (w 0x175c0c1403982f6 0x34245c940c79102 0x221c01d813308f2 0x4ac56f40e1907e) (w 0x8ea090c0d90972 0x153c0758713053a 0x24b416840eb8592 0x14340b981c70ed2)))) (q (q (q (w 0xde41c2866f01d6 0xce40a480d90972 0x1ebc057833b0662 0x2be3fb887b0242) (w 0xb245e787150d69 0x2bc5c940eb8c02 0x3ac114883f110e 0x12e432188890c02)) (q (w 0x35443fc80e103fa 0x31c41f82c918e2 0x216400b803b0ab6 0xe443c8881110e) (w 0x220469d817b0c42 0xe7c00b40398072 0x116449040398072 0x19dc03886df04fe))) (q (q (w 0x147c15681dd03d2 0x90c12380190a46 0xb1c162898f0666 0x36f428383b50bae) (w 0x364095837f0132 0x1c742d7808e8033 0xe0469b83e9135e 0x23e21a803880e3)) (q (w 0x5c1cf855b0396 0x31e04784ef015f 0x3b2a070c08f12b1 0xf6a075cea5066e) (w 0x36407080eb1416 0x23c11a81fd018e 0x23e06580af0ab6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1728663),(3,1761313),(4,14315123814493904920648),(6,98967590600843),(7,98967590600851),(8,72543850833281343355224119),(9,139104395567159),(10,131956496031856),(11,1117019715812147231),(12,85315159272417455037011896745006965187313896180146205),(14,9187514493733734596722),(15,14362787926),(16,1425454),(17,8265123215508995792923),(21,766338323979516204508748961375438807363596625133810499616),(22,1035930730847658123),(24,86062899969516624201809365889015948418143135778086922),(25,14228750536),(26,10604478497),(27,131956093378672),(28,1117019716214800415),(29,1794187),(30,1008908581581832225),(31,284745856294081232413839851546),(32,567608602161276513951392656056229189337105),(33,262473513392659557448776220687),(35,1414163272303001611),(36,19109802627395240610011181250072821792),(37,8855450546118566215735),(38,8117400657879807271056),(44,1135030262003892257),(45,9187564043225642967215),(47,9150566931048664883227),(48,132503030833198),(49,4685766513002152919318612516511889),(50,41875225666782005104206695762565955729),(51,36574286156377732552253472),(52,837766299459616903),(53,309517049934652081046535880710),(54,9187564043223428407471),(56,11419330891918729920039061796979641835655765868576),(58,13903901385238838151036934),(59,119311441690777),(60,1116995523670524024),(61,1042382087327481035551121268758),(64,923334691372802184),(66,132501754617887),(67,655982928687447190461191453792585667787646144423154368526),(68,16617317568851476198048126065996726301),(69,11584893080700599877643),(70,14564114486),(71,74961924049601819616477215),(72,2028471242300489109506482273075206),(73,6899897523071393882256),(74,45640196709267473931952142),(76,29318849468124207614500886),(78,131952066846832),(79,284745856257174233466464870422),(80,1080987616231161889),(81,1040451375119917231),(82,8523220017003560591474),(85,6715331001493094449206),(86,6457112614907715666058),(87,1117019713664639007),(88,37782510927659966658904096),(91,4462657536921223530864991035064458),(92,56523960509000859153277068),(95,299616250035522591037837475895),(97,614090803558139171936909811758),(105,767579045237236939775961128998),(116,9150625515231645474874),(117,9150666024530427191351),(118,95667175546895),(120,37782510941170765541081120),(121,1040455773435125943),(122,1134994527674785853),(123,127005875159086),(125,86745039725303814443991066),(127,138550948626493),(128,963870386419859607),(130,118210050777247),(131,9297947230505981272188),(132,6509830169),(133,4612122915974116999197),(134,720663362091032622),(135,9664471073),(136,309504657079788835163043348512),(139,1035928528602734689),(140,9150666051479267770566),(141,136904701657289),(142,11806208973589176360985),(143,132502560841774),(146,10505725093935134790254977878926677041500148318218),(153,571996610391298864027663794231),(155,48362899556349870829813824),(162,15975668589031089176608),(166,623991602017900165953933803551),(167,707150362641645626),(171,326709456805972643791691455264168085807130),(175,15503990999),(176,1393949039022681677936019624959045249339228186),(177,963870937316548747),(178,37222846517226809697148522232261279888),(181,12618117929805699014681),(182,1932110767105695776),(183,132506250911775),(184,80273610948721),(186,139104932905062),(188,96768768712843),(190,8523310095045032796326),(194,9187320822454533054599),(195,4422102624257213091369524367876211),(200,86871888822305),(201,1008908581716049953),(203,123155772538913),(204,1837523629186318408),(205,37783174906860529969782809),(206,299616248301339463385859964953),(207,67704310519439662506237984),(208,571996610391573586907226447931),(210,9187514494833447551090),(211,2454456317570696583682623694700575),(212,453134114898949621847144275996),(215,7114334241),(216,15100788769),(217,1008906931509133345),(220,11601224276475768768470177866736542921750614166983051638464529),(228,37361029557394780168056576227783341733437218488351),(230,86062534449152447851824828839845156601116689093091346),(231,14351814606019314769930),(232,39881525649963996145275594637578600479),(233,237501021913120),(237,1010265462141132823407740248096),(239,37783396492990288788652064),(240,91819019944070),(241,94018043199622),(242,9150409306712719835270),(243,124804368777350),(245,14564360390),(246,95117554827398),(247,99515601338502),(249,1080950779504500769),(250,36574175444400187866800160),(252,8264852994036614610977),(253,136904298930380),(254,14362820694),(257,87421711753355),(258,10847144907794660253702),(260,16174973132),(262,1069703517363240082515700670496),(263,1040455771018895529),(264,1843412),(267,16711606407),(268,981904030141407347),(269,517287690242628605853346771535619414253600),(270,1035927981128999046),(271,131951194357894),(275,1080987070703943824),(277,6369444191265950461862153529212954),(279,136903762043084),(280,75264524664630714949877934),(282,1117024664487215319),(283,101716906598566),(284,299616248522722925113529073690),(285,14351832620417824284678),(286,8892371076209278574706),(287,128102769434758),(290,1040433776624935001),(292,127005874454574),(293,102815948431406),(296,1941675),(297,102266125508746),(300,75264635128894884081246356),(301,76171514199764861837590708),(302,1810649),(303,6530584301838933622816),(304,93700311349833677452795926),(305,126458870874145),(306,76170591286023999340290080),(307,13873000950870357991480),(308,1974473),(309,16980508762),(310,102265722585134),(312,571984517665078793186300067872),(313,15100780697),(314,842258351462817825),(315,71636972226331059042861204),(316,8264798949741574537249),(319,15052993577442018517068),(320,76170591758937146599866416),(322,14161281183),(325,1121499123834839191),(326,126035128862779262621941786),(327,10201473048),(335,136903761952921),(336,1080957378721488945),(338,27808651527870649867673622),(345,986407080079573098),(347,66196068168295132548989075),(348,4868238865723254535751849076211744),(349,1974484),(350,8539508527291191690521321964757014),(351,11408883751),(357,143617366974359995321851920390),(358,1044962122311000233),(360,963203790936997240536834424849),(361,824246153520488512),(362,100617462112370),(364,1059731984382879862596017799191),(365,16711950553),(366,100617327632498),(367,102266997989527),(369,819754100241612915),(370,118209782112370),(371,14429708423),(372,4868318083307114444611828096360480),(373,8855139778499468075025),(374,554663030772336848386302378015),(375,284753715345052498620337020950),(376,1139534415279685789),(377,114859759342597481028821024),(378,4868318102953192130084776423186457),(379,139103053611165),(381,15503909014),(384,86871620321313),(386,9298276029017134923869),(388,940939013525403961419945697309),(390,309514329630174497402702463008),(394,11409866798),(398,136351858450599),(399,1139547610023633080),(401,20771641890459601515178760084308377632),(402,98968060395688),(403,41875103893066900871162440650368221206),(404,1121499123901980838),(405,12550856839),(414,8523238031402942586995),(416,435601975798364899486815421310841001345046),(417,10738720915),(419,2535585955985303265378411156332566),(422,132502762373166),(426,1121498023584948377),(428,1117015862554853409),(429,8523377664980147126387),(431,252553672137058329290067755014),(432,15503909017),(433,9150422796064212107291),(434,52174531574135881825906638357912756270),(436,589389831027239135962893374267281216110614),(439,1080963976730959895),(441,72846304000421596683501674),(451,2072690),(456,93695994163116321102151711),(458,131953476337832),(460,309521584070576445756839034909),(461,69823362131476081516896302),(462,121510599155912),(463,1794162),(464,1135011022429913265),(465,842273747646120104),(466,104576695600647841765367834),(468,68462949890891963628448042178331508792),(472,309521584070535900715809177632),(473,9298127374490807648380),(475,616568194535689516738900328562),(476,594267440659900176538755268723),(477,1121515068766748853),(478,284753715345052498620269723679),(479,8486484176286260748422),(481,9298280541962477576307),(483,986407629701595290),(484,30908242676918713102727459530913218592),(486,708167595791415023365081718815),(487,299616248522718419313334919194),(489,284745856257169717222252421142),(490,127558852075566),(491,1117019166458962054),(493,16913399932),(495,1040455773166362759),(496,16644964472),(497,9187518980838338584729),(501,15532626932808100134920),(503,1035947225669755014),(508,126456320942215),(509,131953543487632),(510,309521584070432314625576140826),(514,132502828343311),(520,8855256894083166822423),(522,1679558),(523,121510666264714),(524,139104932864160),(525,15385102504420222361626),(529,1121528813467697312),(537,98967590625448),(543,8486340044054143639649),(544,132506251927705),(546,1736849),(552,36574286124867380446691360),(553,50475051293364720217825302),(554,12470404365078758055954),(560,120410819158130),(562,117112149532786),(567,123709890822301),(569,98967791960232),(570,981902380672106611),(574,4612122915974116933661),(577,139103321710745),(578,98967926169768),(579,824257699667894444),(584,98967590600871),(593,1139547611097391308),(594,9298280541963484373107),(595,1040455773166420142),(596,9298199462872781938752),(609,87421711728779),(612,9187564043223227007144),(622,1139547610493493461),(626,1966310),(631,16107618358),(635,123709554950301),(638,11437526309087280939033),(639,106394770294026689950515216),(640,16644882552),(660,711654507393851422),(661,309521584070549423609117614102),(665,1532018),(666,139103657795805),(667,12214255649),(669,15503917271),(671,8523364132742466101382),(672,136904701567180),(673,136905372786903),(674,1135030266232520860),(676,9039918025895102906524),(684,824246153520562329),(685,1859699),(686,1884387),(687,1080990919330291865),(688,136904701649111),(690,277330306866150144393750085666),(691,8560329705972183736494),(693,1040432131183132718),(696,139104933028081),(698,1139547611097399454),(701,170980568399904),(721,9335174030110903435433),(722,284753715308082447079826571286),(724,1117024664621220008),(728,123155772473377),(740,14362001441),(741,123709756268701),(750,37783101264017565484982304),(752,10671538209),(753,1121530463137489065),(755,299610809168213914324107051039),(758,1121520014421336178),(765,15235178610),(766,1099002567986659442),(772,4125806661722910743014263376384913609589063714),(774,136905641074802),(776,4685796232327512740683547532599351),(780,309520072913274905323253260317),(781,1135043461982355571),(783,1135041810500321395),(784,132506184826913),(800,94905288935630121780789279),(806,138553096355955),(809,10551929453568162258958),(815,37783211917454912755327005),(820,126458200146054),(823,14315123789751604543522),(827,15089887040847405711394),(828,3549661868815204458824508392079386),(829,3514655),(830,3547451),(831,11843201539279130345503),(837,9298280537014675341427),(838,3514653),(840,3383583),(843,1121530462063755417),(844,3547423),(850,963870386419859479),(851,102816082608267),(852,3186983),(858,1585333595798167584),(859,13651153631026661179442),(861,3449143),(863,3547447),(864,123155906789409),(865,3383611),(866,3416379),(869,14020088512500852293692),(876,3547457),(878,139104932995288),(884,711649014735487006),(886,9150296712869919252510),(887,1035908187906162790),(889,3187027),(891,9187564043225643262066),(893,1860035030454681622),(895,284755528881373903497283764246),(896,3514711),(898,1080944184179867760),(899,3383643),(911,80273610948714),(912,102266863739015),(914,120408268595264),(918,3383667),(919,3416435),(923,828762947421626482),(928,6863017558368448749683),(935,3416445),(941,8523233532200489115763),(968,8855446079355061403737),(975,968374537346556018),(985,104580053358461655569883162),(1014,15503802503),(1018,837749804301860922),(1020,80273610948672),(1021,86441553801710807428620317),(1024,132503433502889),(1026,1008886590141939808),(1032,123617277192009961460531234),(1033,981902926334189683),(1034,8338887703498350567538),(1036,87971601817739),(1041,972895727683526770),(1045,284753715345052483775252078606),(1046,824246153520504977),(1047,127008022683795),(1050,1396207697464320022),(1051,11806461178465904492561),(1078,1103481976277581939),(1090,9298280537012527595635),(1103,12987070831177367224352),(1104,11806461178467179749408),(1105,8855279414832968810608),(1125,1080966175620202557),(1135,9150593986731289845789),(1139,720663362091032723),(1142,9150593986729276547159),(1143,76171514199764864320528555),(1153,66498779238556251163148428),(1158,309512515282083774287235506198),(1159,19647258430245742634549270),(1160,9150621011629736509529),(1162,10551947470165694996502),(1164,19647110820264355939172366),(1165,3449209),(1167,131956832206944),(1170,50478224155869445255217178),(1173,8486484160886587252763),(1177,2892091),(1185,86441553801713007995387935),(1189,9150404801458388541468),(1190,16108011584),(1191,7505115550092362133623752429551632),(1192,10551947470165694996494),(1193,37783211994006760236449824),(1195,123155906691105),(1196,16107651130),(1197,896295497529737232),(1201,118209782210714),(1202,11437526296992653131814),(1203,108862389870731),(1204,9187564036076602826866),(1206,819738700904136727),(1212,309514328670813196232205615135),(1218,136904768463029),(1219,3514721),(1222,160949132097927575430135726094),(1224,614085966194338458522377404448),(1225,299616249703454172813558284317),(1228,12802558334100885135386),(1229,2580767),(1230,3579082717203458818077),(1231,1134987379708313724),(1232,6862904954082770862138),(1234,103371201321300479883870230),(1240,3383607),(1241,1121520014622711961),(1243,19647073926779507122053142),(1245,2810167),(1250,3383639),(1252,2547999),(1255,9150593984536427307062),(1257,1117015865104793657),(1259,9187523502580377649304),(1265,126453636219014),(1266,16107405340),(1268,3416411),(1270,41875225666765077449196669880588877850),(1271,12765664863547799822362),(1274,16643981359),(1276,16107421726),(1279,1134992872366907451),(1280,8855121781696299016225),(1282,102810176348224),(1283,12482723887),(1285,309519768837001462063827255318),(1287,74962256293718157952106630),(1291,972895731307700371),(1297,15100371008),(1298,15033172015),(1299,15033811040),(1300,1135030266030686301),(1301,131956429463696),(1302,94905289007702009469853725),(1303,11806208971939372072977),(1304,14631354506),(1305,5050916748228279694518374927663136),(1306,986375740105891990),(1308,37783211921949166198521888),(1309,309520072027714081350872203293),(1311,616564265231213465769741877280),(1316,9298275992726473170974),(1317,26297162157928486757777430),(1318,136346555850807),(1319,4464580488031405129753),(1322,1116976274834137143),(1328,11474883668546142208032),(1330,11806461178466844147744),(1332,1116992773749678110),(1335,12685009069),(1337,11585073225236054728730),(1342,1121528813870080169),(1345,76171514199764864320585902),(1346,15503909066),(1353,79172421369905),(1363,15100788766),(1365,60149926284050915914342432),(1370,100617461899411),(1372,309504657042854804172140847118),(1382,127008023134358),(1384,36574286205931623916429337),(1385,8892118861434395500689),(1387,9335174030106943537182),(1388,1121528813870399686),(1390,16926990841650492131721238),(1393,127000640020519),(1399,846816880043695580120248672326),(1403,10551929453568162258970),(1406,11812519982),(1407,1121523315976364201),(1409,127008761045127),(1410,1121530463808970968),(1411,29319845736432572427624479),(1413,1121530461929537689),(1414,11437373169657520209951),(1415,73752592536779443454320793),(1423,1116994974383554617),(1428,119860459257994),(1434,86446239585456102966550550),(1436,8855419042361449373723),(1439,1884385),(1440,111838699131638170830815282),(1442,1855580357618237472),(1444,1040455770481967273),(1445,100616052662425),(1446,299610809352780439751368302624),(1448,3579082699059637731350),(1451,614471),(1453,16107913306),(1454,1441253589946695712),(1455,1085494518957662385),(1456,4612172460517417549853),(1465,11806479192865622130720),(1467,11806479192865622065184),(1468,1139547610493149365),(1469,1135044011469701289),(1471,75264524642103368145567896),(1473,309514329630174497402702397472),(1474,1035927981598785670),(1475,1558296054712647751),(1476,5050916748228279694518374927654944),(1477,176478126538784),(1480,1121530462130856089),(1481,136351656902713),(1483,87421711761553),(1485,127558852821207),(1486,1966144),(1487,29319845736440270149992480),(1488,9297978754048064987190),(1490,11812552750),(1492,1040449725651288166),(1495,132506654728361),(1496,12214255663),(1498,11806479223652350337056),(1502,15436529718),(1505,29319808829438023770046493),(1511,126035128903319903525101618),(1515,120407194804371),(1516,93465401024551),(1517,15100985398),(1518,1049465169229701254),(1519,1085494515534741673),(1525,5050894460773731803735194545209366),(1527,571996609764109550677930729494),(1529,120407194779795),(1530,128108541108394),(1531,98416425255046),(1532,8486340043504388104326),(1533,102266326794395),(1535,96217066455174),(1542,127008761372838),(1543,8523413693779313803398),(1545,11437499272096421175334),(1547,284755528844466903999347687453),(1549,963870386017198219),(1550,8855477610053501239440),(1551,11806208971389213605905),(1552,14631354539),(1553,1121528813870399654),(1554,1085493968396435590),(1558,1035947773277888682),(1560,4464548950738848653329),(1562,87971601784967),(1564,128106460790951),(1565,56826413423925238221193362),(1568,1135039612819210412),(1572,824242854582894622),(1576,8264857502583775559738),(1577,123705729687702),(1580,8265123232005697019962),(1581,2535585955985303143781221217329166),(1585,56826413423925238221193367),(1588,127005405601927),(1589,127558852501670),(1592,1425515),(1594,12416573609),(1595,1121528814205984944),(1596,12618009843414642122777),(1597,15436333086),(1598,9335174027362191507637),(1599,1121523315976298665),(1601,10603585566),(1603,34760011924705551143452694),(1607,1117015867252736089),(1608,986380138286637190),(1610,1008889886528970839),(1614,15637799081),(1617,87421443252359),(1624,824246703410618515),(1626,1035947775425069190),(1627,1035945574523044011),(1630,9150666051479267508390),(1632,824254949747777674),(1634,1121523862846480534),(1637,100615985512595),(1638,123155906756641),(1641,842269349062525062),(1644,74962256293718160435437736),(1651,9150404784419448447030),(1659,1040432681274720431),(1662,11437499272096421175318),(1667,1884207),(1669,75264524642109965081100456),(1672,104577839258251313914986555),(1677,11437373169657520111647),(1679,968367938397724810),(1682,16107962464),(1685,65587804796810836253736992),(1686,102816149495854),(1688,11409891374),(1692,1121528813870096557),(1697,37781108803955435071840278),(1699,15033311328),(1702,524335),(1703,15436791894),(1704,1040433780249149575),(1706,309519770017737215563647942678),(1708,711652309847171095),(1709,1121530463808970936),(1710,1121530462734844057),(1712,127005875322926),(1713,284752808613717738307371589657),(1716,10670530583),(1717,393702715667657787947958591520),(1719,1121530462130839705),(1720,11806749408842458857489),(1721,4612122900030191558685),(1722,37782510941167465194053654),(1723,9150404794861318774800),(1728,12765583798204147130397),(1731,71946777714159531832689697108019986472),(1733,1121528813870317752),(1735,11843201539279130247199),(1736,215421213946507966182341214239),(1751,1135039612819316912),(1752,1135026959979126877),(1755,12765628834200420605963),(1760,1080947480969617441),(1765,9298275991627162722397),(1766,9298239962829606887517),(1767,106394770266968805148909600),(1769,66497856833785376934101131),(1773,1966127),(1776,127005338452103),(1779,1008923974476578905),(1780,7896044216647773003834),(1782,100616052662407),(1783,87421711687819),(1784,126458199761035),(1786,1562782060006227994),(1789,8855446047466539458593),(1794,963853891262038105),(1796,16913318012),(1797,15436562490),(1798,15436316700),(1799,15436824666),(1804,9150666047630171045977),(1810,986380138353778822),(1812,792357796619683900137452863518),(1815,1008908581313396769),(1818,10671570977),(1819,53497365842395795596451862),(1823,1035914782559707169),(1827,1884224),(1829,15200680102428179562528),(1830,127005875372078),(1832,1859771),(1837,963857191877664907),(1846,788218455878934667),(1849,119857975738503),(1853,15827824379233628250182),(1855,11408908334),(1856,15436283928),(1858,1044962122311065646),(1862,8264857503134739775632),(1863,15436873824),(1864,86871888756769),(1865,132502896615563),(1866,36574286124867380379582496),(1868,96722330548270654896406560),(1870,7505105637502890508614596360028190),(1872,102815948218414),(1875,96718677800160054364004384),(1881,8264938578374533824545),(1888,6936772995170834743441),(1893,16643981425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2532761 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c4ac812b13c9 0x23c1cf40c781fe 0x288c01c408f802e 0xea2047c08f1102) (w 0x18041c0874f0da2 0x33f41ed86b91362 0x3ac0508ecb12b2 0x1c2e480d902f6)) (q (w 0x190c0b780af0a6e 0x2e7400b8039011e 0xe7c047803902de 0x34444634017802e) (w 0x5c7054039916e 0x28600b8500811f 0x284057c3f9022d 0x5c7478bbd002e))) (q (q (w 0x1bc15389188197 0x240cc81cf0cee 0x1ddc28880bf098a 0xcc23b8439160e) (w 0xcdc56e84310856 0x8e41be837b0592 0x38609c880b11aa 0x25941b682010085)) (q (w 0x5da021c9b10d86 0xcc02880550176 0x9a421582f7081a 0x164c1f586d480ab) (w 0x19bc262802f106e 0x256c03781cf0012 0x109c21c83cb160e 0x2344403808700aa)))) (q (q (q (w 0x69c07085d50f32 0xb2419b8add033a 0x38341be837b06f2 0x383c09c823906fe) (w 0x1b1404581248013 0x254448c8693054e 0x19ba017c1390592 0x11436881cf106e)) (q (w 0x10e43bb802f0086 0xb2446a880b11d2 0x8e41be837b066e 0x1b4441b402f8272) (w 0x21c361866f00ea 0x2344403836d039e 0xbc2ea85b90806 0xdf406a80cf0012))) (q (q (w 0x4e411c8add06f6 0x28419b8e0f1a0e 0x23c06582c9002e 0x2632180171d1e) (w 0xbe4d886c30455 0x1392021cc210529 0x1eca004c0170012 0x2470440458962)) (q (w 0x10fc0104009802e 0x3545e7806a80ab 0x1b4c09a813107ce 0x19c1d88a0b1472) (w 0xb2419b8ea707fa 0x28430080af177a 0x5c70580090702 0x139421a80171d1e))))) (q (q (q (q (w 0x16ec4a94009802e 0x5c0048e4680cf 0x1ae39080208013 0xe1a03ac67b02fd) (w 0x21e00b8e090012 0xc3438380c50089 0x3a9c19b86d1121a 0x4e428980af177a)) (q (w 0x5c2808e0f1d1e 0x2ef2022c08f010e 0x3a3c28980af169a 0x1140fe85011c1e) (w 0x23c0438381002e 0xe7c00b84e5086a 0x2600b8e470012 0x5ec4ab8439123d))) (q (q (w 0x11600481a3002e 0x5c022816f09c9 0x2144a640458012 0x5ec00b8009008a) (w 0x11630980328013 0x21619982a9075d 0xf0a043c98705b1 0xd3c3a0408b89ae)) (q (w 0x17fc0338c76811f 0x2c1402d8381065a 0x19e04688571b16 0x202a050c5ff0d2d) (w 0x7641af40af8b9e 0x33f4098831b044a 0x14945a840bb8592 0x13345d440cb8256)))) (q (q (q (w 0x2c2a067c5730a76 0x120415d40e18c1a 0x1dda08bc53b159a 0xc7c1084121886e) (w 0x31c40d78a26824b 0x4ee0d788c68263 0x17dc2f9847b08a9 0x5ce0ff84fc827b)) (q (w 0x6241a180ad17f5 0x6246168053015b 0x5ee25c832280a7 0x5fe258853b1221) (w 0x323a0c0cd510e09 0x5ac3cd417f82fe 0x79c507418391ee 0x676014818a8333))) (q (q (w 0x820d3c2070041 0x93c01041ad842a 0x71e1098020835f 0x820e5c20b0041) (w 0x93401041dd8512 0x7a6537802083cf 0x82100cb850041 0x2fe4010420797fe)) (q (w 0x84e13d8c0e8417 0x8210acc750041 0x327401042239982 0x8a65fa8020844b) (w 0x342a034c0690041 0x3364010422b84f6 0x8e64008020845b 0x82123c27b1505)))))) (q (q (q (q (q (w 0xf7c010424d98fe 0x95e2398020849f 0x82134ce930041 0x3784010428997be) (w 0xa4e63480208523 0x8214ac2cd0041 0x58c010429d9cda 0xa9e353802082c7)) (q (w 0x82154c4870041 0x1c9401042ad99ee 0xac65a48020855f 0x129a118c27b0461) (w 0x2ebc01042b584f6 0xb1e6168020858b 0x82166cad30041 0x9ec2b3402d805a))) (q (q (w 0x1e603c8020859f 0x8211ec23d0041 0x19e401042d999a6 0x16e02d802085c3) (w 0x8217bcb030041 0x5e4010431f8c22 0xc8e477802082f3 0x3b2198c4a90041)) (q (w 0x41401040ed84f6 0xce619e8020820b 0x8219dcbfb0041 0x514010433d8a7e) (w 0x2960528020828b 0x8219fc3b90041 0x1b40104107820e 0xd0e1f1802080db)))) (q (q (q (w 0x8211bc2370041 0x9ec098435f9d66 0x23e04780208263 0x82021c0430041) (w 0x9ec202417d82fa 0x2b6056802084f7 0x820c0c1810041 0x14c010436d9aa2)) (q (w 0x28e051802080a7 0x82033c0670041 0xbc010406380c6 0xbe00385c88043) (w 0x2b21c1c5a10065 0x18a2029c0530076 0x11431c43858e8e 0x2b8c27e40458b3a))) (q (q (w 0x2b20b5c16b0713 0x1692083c189020e 0x3140ff8b5b0796 0x4360dd810c8717) (w 0x8667e8d690041 0x27fc51484b105c1 0x4a409f81531046 0xecc173818d040e)) (q (w 0x63c178803482a7 0x4dc06e87f885e3 0x30d43824137986a 0x15a42b185f2874f) (w 0x7ec21e83008753 0x2e5a0fdc2f109ce 0x6dc61a87671342 0x218442c8e2f007a))))) (q (q (q (q (w 0xb6c27b403d831e 0xcd418641b7837e 0x128216dc7910f3a 0x1c4c4e28707170e) (w 0x21e41a3887685e3 0x250c4cd8640868f 0x1f4406c83468767 0x1b443a6821a868f)) (q (w 0x86e36486c3130e 0x12c414f86a50dfd 0x12ec37f43b5803e 0x1ebc086878d12da) (w 0x3841c1863c8773 0x7041664383853e 0xcd40668a0a8383 0x30d447386ee859b))) (q (q (w 0x19fc1d543c38376 0xf7e06c8d4287a3 0x22f2157c2af0fa1 0x306c26142e985d2) (w 0xba617488b087c7 0xba422782451321 0x1f0a1f3c30f003e 0xf9c15c8bc303ea)) (q (w 0xc3c00f82e9089e 0x1edc01183ce83eb 0x4da011c1f5119a 0x267a09bc2030376) (w 0x6ec1018c3511ce 0x1544499836483eb 0x26ec18c42b9933a 0x216042860885d3)))) (q (q (q (w 0x11614f80450c79 0x64a18cc4db0a75 0xa7c6b7403d807a 0xf3e2898b888327) (w 0xf9e3cd811d0f79 0x2bdc09a801b0175 0x2ee1c880d90ca6 0x8c1f4c10d07c5)) (q (w 0x67c04e81810076 0x5c4fc83e112b2 0x13942ad8235003e 0x172c5ad4023861e) (w 0x3341e982ef13ca 0x7c19b879b1c0a 0xf8c4f243eb861e 0x1e74208818107a6))) (q (q (w 0x120c1f585cf0096 0x8d44fc801f0046 0x156c187801707c2 0x5e4ac8b9d09ca) (w 0x8e2ad811b019d 0xdf439786d10109 0xf4435c89b106f6 0x1dda025c2c9161a)) (q (w 0x190c5ad81b9085a 0x5c4fc86230c9e 0x23542728b9d12b2 0x1e6a042c5cf1016) (w 0xcb40428335008a 0x173c46a880b0096 0x7c311864f0ae6 0x2e744ac80170046))))))) (q (q (q (q (q (q (w 0x12e4fc830f09ca 0x2ce41de81570f21 0x27e4025864316b6 0x256400b8023003e) (w 0x2662042c30f09ca 0xe41bf80cf825e 0x334177403993ca 0x4343cd8de7066a)) (q (w 0xc3c00f844f0072 0x232c0678d808073 0xfa4067c95913ca 0x173c464809d0302) (w 0x9ac321844f0072 0x5c011801f010a 0xc3c2728b9d12b2 0x74419681248073))) (q (q (w 0x27e402580110076 0x139400b855b05ee 0x30e426e40118072 0xa8457e8c210422) (w 0xdfc097803f052e 0x9ac32181c513ca 0xe40088419036e 0x2e741878959002e)) (q (w 0x68c0fd8d248023 0x259a00bc9f90012 0x62c19d803b0716 0xb2400b8189015a) (w 0x440c7802f12b2 0x76c1324011973a 0x724041871d039a 0x2354463871f06d2)))) (q (q (q (w 0xccc19780af0b9e 0x5e164838107a2 0xe601d80370301 0x5c025c2730f35) (w 0x2d6c01d80390b9e 0xdbc1ef83b313ca 0xbdc011819b003e 0x156c18789f90012)) (q (w 0x441ed84e50ae6 0x5e5ce89590592 0x2794041c5250571 0x2354463879b021a) (w 0x2166b583350b9e 0x4345ad844f019d 0x214464879d0072 0x3ac011801f066a))) (q (q (w 0x441ed80171ad6 0xc3c2728959173a 0x26cc14780388047 0x3ac19a80230c9a) (w 0x2e7400b8d6b065a 0x139418783db12b2 0x4340f940178022 0x173c4648dfb1b82)) (q (w 0x6c4011cb9d0276 0x4a4492833a810b 0xb2404281890316 0xf6c4ac8b9d0702) (w 0x376c0088017031e 0x150200bc3870023 0x217a057c3d9082a 0x20d419d40cf8792))))) (q (q (q (q (w 0x20641d34125818a 0x6062e7813a82af 0x351a04ec09d02ad 0x2d6a0abcecb04e2) (w 0x23f4122839f061a 0x3ac0ab88ff1192 0x2564008830f173a 0x6220abc4e5002e)) (q (w 0x63c0c58125824a 0x376c01181568337 0x13842308b0e82af 0x68e222860d0a5e) (w 0x392a0dbc01707b5 0xf346d886910bba 0xe7c2e78381061e 0x6dc057801f002e))) (q (q (w 0x25640ab8b9d09ca 0x26720dcc30f0022 0x7161c085250bba 0x7fc0de8a93136d) (w 0x1e6c13680ad019a 0x7144f2810d07d2 0x2bc00f81b90fc2 0x55c4ac830f0b9e)) (q (w 0x6e60db84e5173a 0x6b40d184071839 0x6438289e50fda 0x203c27880370076) (w 0xc6400f88f311b2 0x144c07d4019861e 0x645ad8b391286 0x441878319003e)))) (q (q (q (w 0x6dc1c084e502ae 0x6e44798b9d12b2 0x1e7401c82f48033 0x6dc2728b9d0032) (w 0x22417040198372 0xe043df8dcd025e 0xb6a044c8d9101e 0xe45ad8089021a)) (q (w 0x6e400c87e3015e 0x55c00b8959036e 0x376c69284e5173a 0x646ed80228033) (w 0x6fc40c80ac8033 0x70c0928c528113 0x60c1c4862a81f7 0xc3c00f8e050f36))) (q (q (w 0xc2401c8b5a824b 0x279407d81250b9e 0x1c1c3a7891b0112 0x1b544d886c3138a) (w 0x3a9c0af86d10da6 0x3ac4fc83db07c2 0x2564187800909ca 0xe600b8b9d0032)) (q (w 0x31c19680e10421 0xe7c5ad40c784e6 0x173c3cd8335121a 0xe7c17a40e187b6) (w 0x31c1ed80e10f3a 0x13942b0801f06de 0x5c01c89f9061e 0x444ac8019173a)))))) (q (q (q (q (q (w 0xb7c2be85fc818f 0x28fc1428549046e 0x139c0e189b318a6 0x482070c39f0bda) (w 0x4bc1f386d30082 0x1e74369811c8083 0x38402085cf051a 0x2d6c4f2812f0a36)) (q (w 0xf6c1cf80890702 0x2e744ac80c709ca 0x6401c8011002e 0x5e04280119bb6) (w 0x10dc3bb81ab0f79 0x4400c85cf0112 0xbaa01ccb9d002e 0x63c5008779013a))) (q (q (w 0x645ce8039086e 0x466ed80170022 0x7a00bc33b0319 0x4dc1b087af182e) (w 0x7c4b682ee8033 0x21dc00c8b930266 0xc3c7238245055e 0x243e8888710b2)) (q (w 0x26ec4d240198ab6 0x7fc0138e250636 0x62425c80c50676 0x63c003802f0316) (w 0x221c42c82c90032 0xe1c43c80090fa2 0xbe21a80108033 0x6644085d70032)))) (q (q (q (w 0xec5eb836d040d 0x264c5ab8b9e8073 0xe442f8c59089e 0x4341b087ad003e) (w 0x10601e8861061e 0x2e92044c31f05f5 0x9b412981ff1c6e 0xfa401d8c58813b)) (q (w 0x1ec38b809d0a9e 0x1e2c044801f019a 0xf470580e90082 0x44009830f10c2) (w 0x1f3c437855b0032 0x10600884350012 0x2bf40ff857b01a5 0x68400f824514d2))) (q (q (w 0x1043f380190ab6 0x1ee0048c7b061e 0x1ec14b8b8b075d 0x31ec122843912ae) (w 0xc3c3ec8a690fce 0x1ee00880190012 0x1a45ee82510bd5 0x4c1878ba515fa)) (q (w 0x26c401040698022 0x1a2010c3370592 0x8436883af052e 0x10400c8501066e) (w 0x1ad474c406980f6 0xa5c5d2825307d2 0x7c3688713075e 0x4c18781a10042))))) (q (q (q (q (w 0x6419b855b0022 0x31e034807b0082 0x17c1bf8df513dd 0xe43e188df117a) (w 0xfa43e140d3821a 0x1e84066809f013a 0x22400f80d31726 0x4c1878069018e)) (q (w 0xb242ad80190022 0x16c2020c07b0082 0x78408182030382 0x62404d833b004e) (w 0x1040c780070316 0xbc008830f00f6 0x190c45b4027870e 0x2fc0d0801f0092))) (q (q (w 0xe1c405830f0ab6 0x22da020c8f7149a 0x9140204069873e 0x1764512886911ee) (w 0x9c00c8d070bae 0x4421a80270262 0x1141178b7e8033 0xb3c2e285a30466)) (q (w 0x165c2c282310456 0x10610183c2804f 0x1854609832d1ab5 0x9342c284c903fe) (w 0x1162cb80130ab6 0x32400f84db0f35 0xb241878cfd161a 0x1b742588e0b0af6)))) (q (q (q (w 0x640ba85d5070e 0x31400b407b8022 0x15ec6098cfd03fe 0x341c009807b15ae) (w 0xe1c36e84b11c16 0xa7a03dc0110032 0x1ec19a879b0856 0x5d474785d50dba)) (q (w 0x1ee00c80111c8e 0x1e2c06682e918f1 0x39ec3c9409f90c2 0x27c0228d630d7a) (w 0x31f42e2822f003e 0xcb41a9864304ba 0x18545828d5b0962 0xa540ff83cb0992))) (q (q (w 0x156c2c280270b06 0x642cb8013061e 0x1ec1c380138022 0x17540ba4045805e) (w 0x1ee02280190276 0x4403d85350845 0x66022818f0032 0x4400c84350025)) (q (w 0xcdc6b54013870e 0x3824004850118f6 0x667058e470026 0x25e46098241057d) (w 0x35ac3688c7b1362 0x4c7048d0716e6 0x11670582c91c8e 0x7c06284b10565)))))))) (q (q (q (q (q (q (q (w 0x383c1c8831b0162 0xfc36881391362 0xb241c0830f16ee 0x4d40378074807f) (w 0xc61b280310d92 0x1b0c1b3824117b1 0xc45bb803f0da2 0x235440588e90eee)) (q (w 0xc616483811a0e 0x2ec32a80a1003d 0x1b0c33d86bb0e9a 0x16dc1b386c90d8e) (w 0x1754164830f0b56 0x316c106813c807f 0x400d872f0e26 0x81434986910d32))) (q (q (w 0x19dc35486f305a2 0xa8c08840018cde 0x200dc3810486 0x2ae2000c2c90626) (w 0x3540e7823b00de 0xc6c4e482d080df 0x6c337800100de 0x23443cc8775007e)) (q (w 0x341c01885d5100e 0xcbc19682c90702 0x3832000c333066a 0x23543cd810d0106) (w 0x1140008c7b066a 0x382c00c80110872 0x341c0098e091c8e 0x39c1348cb68037)))) (q (q (q (w 0x4400b826d062a 0x1a3405481688063 0x9425886c90246 0x4a410582e114e6) (w 0x96018830f031a 0x309410080570ddd 0x9407380e301ba 0x1e640208e0d0a4a)) (q (w 0x463d801b0baa 0x10e4022832d066a 0x341c70583810032 0xc3c7048e8f1c8e) (w 0x1e62000c0130022 0x6d40878e3f0382 0x4c47478e470baa 0x10d400880010276))) (q (q (w 0x10ac1c140018022 0x29540e083588033 0xe7a00dc19b066e 0x3c470740258002) (w 0x10d47478337004a 0x31ec029818f0022 0x38241878d070012 0x14047058e470026)) (q (w 0x90473f81608063 0x36c410d813906d6 0xe042ed80251c1e 0x391c70580131c12) (w 0xfe0088d070062 0x19045b983111229 0xa3410d86d30d26 0x94707892b0a26))))) (q (q (q (q (w 0x38241c0803f0baa 0xc47238e0b0026 0xfe21a8e8e804b 0xaea012c011004a) (w 0x63401483bf034a 0xdac1b381290586 0x382c0098e090702 0xb1c61082411c8e)) (q (w 0x44683839f061e 0x3a02020c0010062 0x2dcc19683350032 0x31ec02086c30da2) (w 0x38240008011004a 0xc47238e0b0026 0x4087803e8003 0x3a42000c0110872))) (q (q (w 0x6c00840198882 0x7c28983b88037 0xabc198839910ee 0x1f4443c85d7048a) (w 0x21644408889110e 0x240008013061e 0x218407481de804b 0xc3c438886f163e)) (q (w 0x1ad2018c0010026 0x224010801f0e26 0xc3c46789050fd2 0x99c2c240218ab6) (w 0x29cc1b381ff06c6 0x26c4361891b1826 0x45b986d10daa 0xe04164855b0012)))) (q (q (q (w 0xfc0448a68807f 0x156c0048001061e 0x104c25e8090807f 0x1b2c1d886b712a6) (w 0xea40ec83630c02 0x304c5398367008e 0x26c4361872d0e9e 0x282c36886d301b6)) (q (w 0xe04164800916e6 0xcdc0698a548083 0xfc00f804114d2 0x4009830f0042) (w 0xc416480250012 0x293412283b08043 0x175c51288f911ee 0x4c01280310042))) (q (q (w 0x7043c640218002 0x1f4443c8109021e 0x4c0838058804b 0x106a018c131031e) (w 0x6c0c486b90252 0x9401883810c42 0x840c78131007a 0x9b2010c0090022)) (q (w 0x4341f4878d02e6 0x1c1c3a783090f5e 0x1c4c38a86bf0cfa 0x21dc00f889f0e3a) (w 0x21e412282af0662 0x220444488870fa2 0x4009830f10b2 0xe7c067403f8012)))))) (q (q (q (q (q (w 0xc3c173833d052e 0x43400988710002 0x1b445da85648083 0x293c4db89b107ca) (w 0x7fc12a84fd013e 0xfa4066826d013a 0x4343c58041003e 0x1f3c074810b0f5a)) (q (w 0x21c44378b1f10c2 0x4c2ed830f0fe6 0x2400880010ae6 0xc52020c03f0042) (w 0x31414b87a308a6 0xcf4542836100ae 0x233c0a982fb05ce 0x2d3401c8a28808b))) (q (q (w 0x233c00081f501fe 0x5b435e40478026 0x306c136405389fa 0x1e8c02981ff002e) (w 0x1fa4022801f008e 0x4c18788cf120a 0xfc01080090002 0xe7c3eb40458082)) (q (w 0x1f9c3ec8245061a 0x24000830f14d2 0xfc02080450042 0x17a45308260808f) (w 0x31425882971726 0x14ec173833d06c2 0x1542029c30f05f6 0x1b5c4c384b91b96)))) (q (q (q (w 0xe7c3da405996e6 0x16602c830d0216 0x2dda037c5bf16c1 0x9fc36c86770546) (w 0x2f5c0f1407583a6 0x17c5d282930076 0x1d423e82e1052e 0x238440b8dcb00de)) (q (w 0xccc526894b1aee 0x70402c8337065e 0x1661c0830f021a 0x2e4c6478b8b16e5) (w 0x114029801f00b2 0x4010803f0082 0x11c18780110026 0xc241cf88b080b3))) (q (q (w 0x17e463810d0f6e 0x323c3ca816b0c55 0x1c1c3a7891b00be 0x1b544d886c3138a) (w 0x23345b986d10da6 0x14c00f805913a6 0xfc0208045008e 0xc3c00880010042)) (q (w 0x9141868068807f 0x21a447c88f7149a 0xfc2eb8a251102 0x8600080210026) (w 0x90440c811f0b61 0x26c1b581ad03c2 0x62c36281290676 0xe0400d86b90312))))) (q (q (q (q (w 0xc4310803d004a 0x4010818f0262 0x6e01780090022 0x112c010c4250a15) (w 0x12943d781491496 0xec0ff81e10796 0x308c17b85831ae6 0x165c2ad82c9068e)) (q (w 0x1f4406c88791112 0x961878543003e 0x946ba839f10ed 0x22243e8887901b2) (w 0x150c00f801310b2 0x4008801b061e 0x8242318020804b 0x53c3fa80218856))) (q (q (w 0x165c2c184f10076 0x6c009855b094a 0x2faa018c0010022 0x144c2278c870b6a) (w 0xc4193885f0962 0x21c443087cf01b2 0x150c00f801310d2 0xf2c61181ff061e)) (q (w 0x6c2cb855b0b06 0x9da018c0110002 0x124c63b8c411b5e 0x12c4582805b0d16) (w 0x1c0457b849f0252 0x3641c886bd0cf6 0x160c1e58c2303fe 0x8201ec5970ab6)))) (q (q (q (w 0xec37480218292 0x1f643f483cf0fae 0x150c00f8031007a 0x165c2c1802507aa) (w 0x400d855b094a 0xc618780110026 0x21843d685251465 0x6c000801110e2)) (q (w 0x26201ec01301fe 0x233c3f487c501b2 0xcb414f8d8a807f 0x1061ef83d10f02) (w 0x1f643d285251711 0xb2401f82cd0082 0x10ac01880ff007a 0x6c2a1801f0026))) (q (q (w 0x9418780010022 0x373c27086f68063 0x7c40b2403f8576 0xc3c026825b06ae) (w 0x6c00080130022 0x2cd43ec404183aa 0x1a444c3839f007e 0xf41d586d10dae)) (q (w 0x3564196804101fe 0x1224270848d1ab6 0x10ac15d86f70c1a 0x10e400f80250062) (w 0x6c009830f0a86 0xf1a012c0010022 0x32444eb84ed084a 0x193461185830072))))))) (q (q (q (q (q (q (w 0xf542a1830f0ab6 0x10c400082c50b2e 0xc600980110036 0x4518858104d9) (w 0xf8c60d8e8c807b 0xd5c17c85fd007a 0x183427084811ab6 0xc41cf82bb0dee)) (q (w 0xc3c2a18439058a 0xc6000801b0022 0xc44ab4025804a 0x9601280110872) (w 0x23e41e7855b00d1 0x4c4123888110d2 0xc3c01285d7144a 0x4008801b0026))) (q (q (w 0x1543ec4001805e 0x2400087cd0fce 0x156c06184ee8023 0x27e2009c4e50002) (w 0x4277401b8012 0xd9c2a98860804b 0x1b4436b86c3130e 0x5dc1618379075a)) (q (w 0x28ac11b80c1055a 0x1fc0eb822707f6 0x13c0c48297191e 0x2bf407c80e50482) (w 0x3584136833b02fa 0x71c12480a501ee 0x1394009801b004a 0x88c5f982068027)))) (q (q (q (w 0x5e4154401b8076 0x1fc2708126805f 0x11141a880bd00fa 0x79c72d8485067e) (w 0x3dc6b0826d15fa 0x71c2ad8c0d011e 0xc600984e5004a 0x79c0c4807f067d)) (q (w 0x358419d8afd04da 0x13940188025038e 0xc942fd824c8063 0x396c1a882ad05aa) (w 0x3dc6b0826d03ce 0x940e3839f0146 0xf6009803109ca 0x75c06083a102ed))) (q (q (w 0x1fc51583fb044e 0x9b40be8189009e 0x29419d831515fa 0x71c1c3803d0686) (w 0x4c2728031004a 0x2b46f881888027 0x1b02018c007031e 0x1c0c7895700c6)) (q (w 0x62201ec0010a6e 0x71c01e80418676 0x4c0c7853709ca 0xec02140138002) (w 0x17ec156404384da 0xcfc160820f042a 0x9b457e81e7086e 0x4c01281c7062a))))) (q (q (q (q (w 0x45de401389ca 0x23436e8066804b 0x2ac5558a30808b 0x113c5e187ab07d2) (w 0x2e4c1d84047908a 0x11c321803910ae 0x14ec0fe8847139e 0x1f3417b8855011a)) (q (w 0x20fc41e80450012 0x156c01280010026 0x7a01cc013086a 0x2e4c038804586c2) (w 0x211c1228513061a 0x215c424883d107e 0x211c1e7800110aa 0xe1c4228857086a))) (q (q (w 0x213c0128039073e 0x4c000883f107a 0x8bc1dd8032804b 0x285c01940398116) (w 0x48a023c08b045e 0x221430f823f0166 0xa7c5c88ab501be 0x2463d404d86a2)) (q (w 0x8a45bc8490809f 0xfbc02b8043069a 0x190c0358669196a 0x10ac25140538026) (w 0x23c029c01300a6 0x13c0098575004a 0x32c043855080ab 0x391c706812b0a4a)))) (q (q (q (w 0x3fc63d8e8f1c12 0x1340ea8e0b016e 0x19a428185090872 0xec1038209008e) (w 0x4c02780550c9a 0x4c215802500d6 0xf5a026c013086a 0x94009843500d6)) (q (w 0x193402986dc80ab 0x15410b808f0036 0x1360128013009a 0x8e40068061005d) (w 0xb94103402f8026 0x119400e4053996a 0x278c00ec2dd0576 0x85c1cf8969005e))) (q (q (w 0x94009804d009e 0x130c14e81d6809f 0x3e44b1879f0316 0xc40a803280ab) (w 0x19a40c684090862 0x14c01780551be2 0x1ac2ae84350036 0x94026804f0026)) (q (w 0x3a142f48afc8007 0x71c009801b8ab6 0x308a026c0250006 0x10d43ec404f8ab6) (w 0x15ac62486ed113e 0x1fa43eb86e905ba 0xd2472d4053870e 0x261c029802f01ee)))))) (q (q (q (q (q (w 0x1f3c3f48b730dae 0x1ac11e832d0492 0xe1c1cf80a303fa 0x94009804d0012) (w 0x1bec36840538006 0xa5c1e58c8f075e 0x10c21a80c501ca 0x7f4029801715fa)) (q (w 0x71c124839f0146 0xc026823d065a 0x8da00bc0250026 0x13411e801700da) (w 0x4c0128003038e 0xc421a80108007 0x6a008c0030026 0x14dc0098011038e))) (q (q (w 0x98a00bc0010006 0x6e00180310362 0x5c00d81c7009d 0x400185370026) (w 0x4421a803c802f 0x71c02080130006 0xc29b818f0022 0x740fc40118002)) (q (w 0xbc05681b1007a 0x4410b839f12d2 0xc0c78537002e 0x1782001c0010026) (w 0x63c6f6880501de 0x4e68380028023 0x260048c830005 0x442785d70005)))) (q (q (q (w 0x6e6ed8002802f 0x1e6a00ecd4d0005 0xe641a287bd146a 0x1c7c47c80ef0762) (w 0x190c00e85d710d2 0x4c3ad8003048a 0x27d401d80170012 0x3e408b40258006)) (q (w 0x1ddc618879a805f 0x20646f781bb0063 0x20b42ac8030807b 0x1ef401e81e5027e) (w 0xbc0fe80490a2a 0x243ad85730006 0x5c00e801b048a 0x9445b880b0026))) (q (q (w 0xc4fa80030bae 0xe7c00ec003144a 0xa6c13e8d86804b 0x2e0c186871d0532) (w 0x36c447c854f0702 0x446a8869116e 0x175c00182451a9a 0x740098003070e)) (q (w 0xc51289f5004a 0x965038002803b 0x74017c4350035 0xc65a58196803b) (w 0xf60c781b305a6 0x792018c18f0061 0x37b40188cb11032 0x7429b802f031e))))) (q (q (q (q (w 0x1992004c0010012 0x12442e38d390ae2 0x156c6118aff003b 0x165c2ba8b7904ba) (w 0x149401087bc8083 0x289444088f91712 0x78425280250bae 0xec2ad8c230b06)) (q (w 0x4c0208597042e 0x2400b801b0006 0x175c0a688b68043 0x1040108025804a) (w 0xc00b80090026 0xe1c01240218036 0xc0108017073e 0x10d40018c830026))) (q (q (w 0x188400d40218036 0x8601081b10042 0x2bfc5bc825d0039 0x156c00985971846) (w 0x5c00d86dd070e 0x332c0f0401d8012 0xec0098c231922 0x5c10b855b0c9a)) (q (w 0x7400480210036 0x1ebc0a08dd2804b 0x122433e800d145a 0x1bdc246871d0bc6) (w 0x222415d803f0c1a 0x22043fc839f10ee 0x96c10b800310b2 0x841cf8969003a)))) (q (q (q (w 0x150c0fe8017004a 0x36004801b0026 0xcb46c583b71ab5 0x153c38e86d9145e) (w 0x2e5c2ac87671bd2 0x144c51980ff01ea 0xc438885f0fea 0x10c41cf801d042e)) (q (w 0x150c0108017004a 0x34004801b0026 0x356c36c8d708077 0xfc3bf860d0e3a) (w 0x2d72020c4390576 0x1c741c08d5b0db2 0xaec01f80410c1a 0x74001800d0076))) (q (q (w 0x150c0fe8025073e 0x36004801b0026 0x222443b8a2d0f5d 0x3fc1d588591102) (w 0x29c36c867d027e 0x119437b848d0e3a 0xb7419682bb007e 0x7f400680ef0e6e)) (q (w 0x941cf80130a86 0x8400d8003003a 0xc5128009002e 0x6a45cb4003805e) (w 0x206413c80110316 0xc401e81671962 0x14dc017818f1bda 0x600080210006))))))))) (q (q (q (q (q (q (q (w 0xb5c000400386ba 0x361c980008013 0x2008c15d0001 0x564000401382b6) (w 0x6e0aa8000802f 0x200ec14b0001 0xdd400040218286 0xbe0a88000804b)) (q (w 0x2018c1470001 0xddc000403b8c8a 0xfe3258000807b 0x2020c5330001) (w 0x92c000404386e2 0x13e0d78000809b 0x2029c3970001 0x281400040559a5a))) (q (q (w 0x1660018c5080af 0x202fcc630001 0xe8c000406398d6 0x1a6728800080cf) (w 0x2035cea10001 0x228c000406d94fa 0x1c6153800080df 0x203ac3290001)) (q (w 0xb4000407b8516 0xe00182ca805b 0x203ec32b0001 0x1e4000407f8126) (w 0x20e13a800080f3 0x2043c2d90001 0xce40004089820a 0x23e1cd80008117)))) (q (q (q (w 0x2048c1850001 0x30ec00040938172 0x26669882568003 0x26e1a781a700e9) (w 0x2bf203ec07d07ad 0x17540bf409d9ce6 0x117c15d409f8f36 0x347c40984ab010e)) (q (w 0x28412f8ba48143 0x353c25884c7013e 0x391c19b8e9508a2 0x383c70486010a26) (w 0xec272802d0a02 0x10404fcbbd007e 0x27410e8afc8143 0x97c04ec02d16f6))) (q (q (w 0x383c70485131c8e 0x2962f4863c8147 0x12c4051832d013a 0x10ac11783b48147) (w 0xa5c1d7832d014a 0x227c38e86d9013a 0x382472385130146 0x139405080411c1e)) (q (w 0x255c747803f0076 0x1f404ec4e50872 0x7401881ee8143 0xf411489848147) (w 0x32d4033804f02c6 0x85c04d806b04ae 0x11a003c00712ae 0xe2023c03b0856))))) (q (q (q (q (w 0xd34248834b0856 0x21c01d809b062a 0x379a01cc217008e 0x2e7c24886170326) (w 0x102418a834d0576 0x32d4334804f07fe 0x1c27282170136 0x229c227803b1b62)) (q (w 0xfc04e80a1116e 0x27405084e50072 0xe601c84e4808f 0x13cc00185b50bed) (w 0x34406b82f31b6e 0x1b64383872d0e9e 0x1c74389871505e2 0x201c2a88003889e))) (q (q (w 0x391c2ea8d4f0a26 0xe463d8e0f1c12 0x1c01d830f008e 0x3a3c01f809d0142) (w 0x1340488086800f 0x1e00380408073 0x32d2023c09f1d1d 0x2240168a31033a)) (q (w 0x1c01f8047031e 0x20c02c40478082 0x11e03e804680b3 0x63451880291969) (w 0xfc0038089005a 0xfc01282c6805b 0x2614442402d805a 0x1c4114803d0642)))) (q (q (q (w 0xec111803900f6 0x11c0208ccb031a 0x32d201cc007005a 0xe400d8089042e) (w 0x1c023802d007e 0x641804007967e 0x253c3b64019888e 0xf840cf8b9c805b)) (q (w 0x1c11a801f09de 0xde01b81810ab6 0x1bfc289803b07b5 0x2e740cf88c91c32) (w 0x13bc1f0836f16b6 0x8c2ad8235003e 0x22f2011c007006e 0x13bc5ce87fb1142))) (q (q (w 0x20fc3fd8876806f 0x215c3fd88be8073 0x38a401b8039071e 0x12c4f2403793ca) (w 0xf6c300865f0a56 0x173c19b844f0076 0x27e41b78b5b173a 0x7c01f84ef07c2)) (q (w 0x542ad8007046a 0x8942d440238046 0x6b41ee858707ea 0x1c2ad8023010e) (w 0x346c4fc40238082 0xcdc00f86d11362 0x7fc03c82351142 0x124201cc2b1197a)))))) (q (q (q (q (q (w 0x14a2023c053001a 0xe402389e5032a 0xac42778cbd173a 0x8c01e806906f2) (w 0xbdc0434023800e 0xe1201cc55b000e 0xcdc3008e19028a 0xf845ce83db033e)) (q (w 0x156c11a801f09de 0x1cd43918b408097 0x23541e881451022 0x173c19b86011016) (w 0xf844fc8b9d07b6 0xec025801509de 0x2421982210396 0x15cc11a8039003e))) (q (q (w 0x8c02682c3000e 0xd7c57e404b8ab6 0x2421981cb0362 0x12c02680070072) (w 0x2d6a01cc0410046 0x12e41b783db1aaa 0xdbc2d28b5a8097 0xf0408c83cb09de)) (q (w 0xb8c02a83fb088a 0x8d400f82c30332 0x211a029c55b000e 0x19e43c88c9033e) (w 0x2e7413982ab0681 0x1cbc3688037005a 0x1af435c89b10cf6 0x12c03380d90636)))) (q (q (q (w 0x156c11a801f13f2 0x12c033801517b6 0x2430d800f00d6 0x32f40ff831d00a6) (w 0x7c01d803f0562 0x1c1488079046a 0x156c01c80230586 0xeaa00ac041010a)) (q (w 0xf6461040239b1e 0x2bf42bf8c20805b 0xe60268c41006f 0xe40ee85e900c5) (w 0x1c00a803b007e 0x3145c98bee8097 0x234215811700ee 0x1e41ec853b0962))) (q (q (w 0xc52029c0070ab6 0x146c1524047808e 0x22243d7887700ae 0xafc0114067807e) (w 0x8e06c8067066e 0x21143d58ce70c31 0xfc011883f10ae 0x292451d87a48047)) (q (w 0x1f4453487d70fd2 0x1c4011807880e3 0xde4029801f008e 0xa2401d803d007e) (w 0x14e0258007002a 0x2d7c02a8bf7022d 0x14c2ad8007049e 0x144c0014077802a))))) (q (q (q (q (w 0xe4e78847113e 0x1c144834d0649 0x222402b86b680f7 0x26c439786d114ca) (w 0x15e06c831b0d72 0xe3f78003003d 0x213c42b884517b6 0x7fc14b8057107e)) (q (w 0x240f7831500aa 0xa4400f82c300f6 0xaa02bc079000e 0xebc60f87d9071a) (w 0x1e0c36c84411142 0x1d7c74e8ad10e6a 0x29a43eb87e91492 0x1f1c3ed87cd0fa2))) (q (q (w 0x176c003857300ae 0x47c03c801f0586 0x20fc06c80668057 0x26c45a28ba480af) (w 0x2e8406c8337062e 0x1c2011c02300ae 0x1f443f487a5071e 0xb0c03c802b0046)) (q (w 0x14c01f8077003e 0x8e02580150076 0x5401180190c41 0x27a41d240158082) (w 0x2bdc34983db16b6 0x27944fc84ef0047 0x23b2025c03b0057 0x1a5415e89e913de)))) (q (q (q (w 0x14e57b80d90d26 0x215c4228003107d 0x7c5148053109e 0x14e01280148007) (w 0x44033c291043d 0x14c00a80070026 0xc400e806680e3 0x1c11a801f0096)) (q (w 0x156c02980150252 0x740cc404b80e2 0x262033c0070062 0x4c00881ef03da) (w 0x2e92008c0070522 0x29a474a401380a6 0xc51487d91492 0x2d7c0518435003e))) (q (q (w 0xec00980610132 0x4a414880790022 0x1c029804b002a 0x19c01a40038ab6) (w 0x14c00a80070522 0x644ab40118006 0x14c0018011023e 0x83c72640038082)) (q (w 0x1c0018069045a 0xfc2f480388023 0xec0e3855b0b0a 0x358400380030022) (w 0xe02080070006 0x2d6c03f87fb13c9 0x44c34c808113f2 0x29c3818101022a))))))) (q (q (q (q (q (q (w 0x23410c803315de 0x18f430b830b0962 0x4600f80090c6e 0xc0c080818713ad) (w 0x28c41e5801106aa 0x10cc004804f006e 0xfc016804d049a 0x156c00380030236)) (q (w 0x3b041fd4011810e 0x8a009c043016a 0x664f28015825a 0xfc00f84ef16b6) (w 0x544fc402393f2 0x562778b5b13ca 0x21c01d80130045 0x156c026824d0866))) (q (q (w 0x1c0088003015e 0x156c17b80068023 0x19430b82588027 0x255c05a800d056e) (w 0x6c408d86c1199a 0x2400380030076 0x21c0088023831e 0x156c12684330026)) (q (w 0x9402680070006 0xd6c2af80fc8023 0x40f483948027 0x1c00880690562) (w 0x1441ce89028003 0x18e42bf842703d6 0xf443682f90c6e 0x1a408d82b1008e)))) (q (q (q (w 0x34ac24a4025862a 0xb61bc830705da 0x12c404680190501 0xb401e82fd092a) (w 0x151451489f900ae 0x64c21b8617003e 0xb0422283c50c2e 0x7bc02a8297004a)) (q (w 0x4c23a800103ee 0xc01d80690562 0x601f8011000e 0x9bc0bb8417044d) (w 0xac4023806b174a 0x9bc5d240198ab6 0x25c00c846f02ee 0x46c0078047007a))) (q (q (w 0x1c001855b0562 0x4005803f0022 0x1c05780028017 0x3c00a801e801f) (w 0xfc005803b001f 0xf4006800e8017 0xec000800b0012 0x1ba000c03f0022)) (q (w 0x4018801d02e2 0x2e41780128013 0x24005802b003d 0x1c01d855b007e) (w 0x262000c0010252 0x6c44ab400980d6 0x4414880010012 0x1740494009800e))))) (q (q (q (q (w 0xd40fc8ccd12ae 0x240c780230362 0x1c00882910002 0x15246ae400b8ab6) (w 0x1b040c8835309ce 0x24005803f0146 0x441488001031e 0x602080070006)) (q (w 0xc8c036834d0991 0x1c01d80410ab6 0xbfc17c8d5a8013 0x7c4f682808017) (w 0x4a40518543086a 0x16c258800b007a 0x7dc4c28c41052e 0xc8c1e581ad0012))) (q (q (w 0x156c01f8ad900c6 0xec00080410b2e 0x8da000c0070006 0x40e380750696) (w 0x102000c0070006 0x1c02680038116 0x7a402f40098002 0x24044808f031a)) (q (w 0x2602080070002 0x1c00481f70005 0xa440f640098002 0xbc00d8007009a) (w 0x1c00480030002 0x1346b040038002 0xc0008089011e 0x13fa000c041000e)))) (q (q (q (w 0x2001c4350872 0x9ec6ed40079a0e 0x376c00040098002 0x364022879a8017) (w 0x2204526898d0192 0x2400580270bae 0x320c2ad80070002 0x260008bb10002)) (q (w 0x222446785e71209 0x21e40bd8886801b 0x22f2007c7f710ee 0xa008c8b10bce) (w 0x3642001c07305e2 0x113c0018305066e 0x364006800f0022 0x2204526898c8007))) (q (q (w 0xa0c001400d8bae 0x10d400f85d7050e 0x2c123800d007e 0xad400f80d90012) (w 0x320c00080070ab6 0xe0008bb10002 0x1e6c21a8de71055 0x1e2a188a706a2)) (q (w 0x221425880951989 0x113c2cb80071b16 0x22dc13d8543114e 0x42eb800b007e) (w 0x468380030076 0x227c21a8a24800f 0x12c43128745130e 0x14ec30088b70b1e)))))) (q (q (q (q (w 0x23dc47c80f31736 0xc01d855b1a0e 0x2c00085d7000e 0x111c076882a8007) (w 0x1ef4220879b1c0a 0x113c0bd865f144a 0x23e4300803f116e 0x202c44088a70076)) (q (w 0x175c005800311ee 0x46418001000e 0xc09880008007 0x2c001816f000f) (w 0xc55380068007 0x1e01f8a308007 0x260008027048d 0x2ca2003c029000d))) (q (q (w 0x341a006c3dd0856 0x3e000855b0426 0x2fc024803f116d 0x2452688f70972) (w 0x341c512884f1016 0x2c007801f0ab6 0x2600085d70bb2 0x5ec25883731929)) (q (w 0xec6d888f90092 0xfc40588a7116e 0x244b18d07144a 0x175c2ec800b0006) (w 0x1c0c640098002 0x160018009000a 0xc017801b0e3d 0x1c0068d06800f)))) (q (q (w 0x175c002801b002e 0x1600580030002 0x16c40cb8ca300b1 0xc0028e350042) (w 0x421a8dda8007 0x410006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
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
  have good : Claims4 f s2532761 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,Z1860,Z2966⟩,⟨⟨(R Z400 u71 71),(R (R Z4074 u96 96) u117 117),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u55 Z1136 55),(R u98 Z2145 98),Z3385⟩,⟨⟨Z561,Z4165,Z561,Z561⟩,(R u82 Z1325 82),Z2309,Z3722⟩,⟨(R (R Z749 u31 31) u47 47),Z1504,Z2636,Z3918⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R u98 Z1949 98),Z3017⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1192,(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨Z614,Z1375,Z2343,Z3773⟩,⟨Z786,(R Z1548 u96 96),Z2690,Z3938⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4036,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1023,(R u104 Z2054 104),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R Z509 u66 66),Z4133,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1234 u96 96),Z2233,Z3582⟩,⟨Z646,Z1411,Z2375,Z3860⟩,⟨Z808,(R u98 Z1736 98),Z2762,Z3958⟩⟩,⟨⟨⟨Z281,Z4056,Z281,Z281⟩,(R u18 Z1089 18),Z2096,(R u125 Z3211 125)⟩,⟨⟨Z542,Z4149,Z542,Z542⟩,Z1283,Z2265,Z3635⟩,⟨Z668,Z1453,(R (R Z2539 u97 97) u117 117),Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),Z2872,(R Z3976 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,Z949,(R u103 Z1882 103),Z2991⟩,⟨⟨(R u1 Z415 1),(R Z4078 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1156,(R u98 Z2154 98),Z3439⟩,⟨Z565,(R u82 Z1332 82),(R u125 Z2322 125),Z3735⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1513,(R Z2644 u123 123),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z981 18),(R u104 (R u103 Z2039 103) 104),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,Z1200,(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨Z618,(R (R Z1392 u95 95) u123 123),Z2356,Z3817⟩,⟨Z790,(R (R Z1628 u31 31) u64 64),Z2699,Z3943⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1046,(R u104 Z2063 104),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z518,Z4137,Z518,Z518⟩,Z1248,Z2247,Z3595⟩,⟨Z651,Z1423,Z2380,Z3866⟩,⟨Z816,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2795,Z3962⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4060 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1108 82),Z2103,Z3318⟩,⟨⟨Z546,(R Z4153 u117 117),Z546,Z546⟩,Z1288,Z2269,Z3642⟩,⟨Z694,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),(R Z3903 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R u104 Z2904 104),Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4010,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z960,(R u34 Z1911 34),Z3001⟩,⟨⟨(R u1 Z424 1),Z4091,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2161 98),Z3460⟩,⟨Z597,Z1344,Z2331,Z3756⟩,⟨Z778,Z1526,Z2656,Z3929⟩⟩,⟨⟨⟨Z172,Z4028,Z172,Z172⟩,(R u82 Z997 82),(R u104 (R u103 Z2043 103) 104),Z3113⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,Z1212,Z2223,Z3546⟩,⟨Z630,Z1398,Z2364,Z3837⟩,⟨Z794,(R Z1632 u64 64),Z2706,Z3947⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1071 u117 117),Z2080,Z3196⟩,⟨⟨Z525,Z4141,Z525,Z525⟩,Z1262,Z2254,Z3614⟩,⟨Z656,Z1430,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3875⟩,⟨(R Z826 u96 96),(R u103 Z1777 103),(R u63 (R u55 Z2811 55) 63),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z305,Z4064,Z305,Z305⟩,(R u82 Z1115 82),(R Z2114 u97 97),Z3324⟩,⟨⟨Z551,Z4157,Z551,Z551⟩,(R u18 Z1302 18),Z2276,Z3670⟩,⟨Z719,(R u125 Z1482 125),(R u98 (R u82 Z2587 82) 98),Z3909⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4014,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u98 Z1938 98),Z3010⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1184,(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨Z609,(R (R Z1366 u31 31) u59 59),Z2337,Z3762⟩,⟨Z782,Z1536,Z2679,Z3934⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4032,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u104 (R u103 Z2047 103) 104),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,Z1224,Z2229,Z3574⟩,⟨Z634,Z1403,Z2369,Z3848⟩,⟨Z798,(R u34 (R u1 Z1669 1) 34),(R u55 Z2716 55),Z3954⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4050 u96 96),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u18 Z1082 18),Z2089,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z531,Z4145,Z531,Z531⟩,Z1273,Z2258,Z3619⟩,⟨Z660,(R Z1442 u96 96),Z2499,Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1789 103),(R u63 (R u55 Z2824 55) 63),Z3972⟩⟩,⟨⟨⟨(R u104 Z395 104),(R Z4070 u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,Z1126,(R u34 Z2122 34),Z3333⟩,⟨⟨Z557,(R Z4161 u117 117),Z557,Z557⟩,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3706⟩,⟨Z723,Z1500,(R u55 Z2606 55),Z3914⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R u125 Z2955 125),(R Z3988 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3999,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,Z1872,Z2971⟩,⟨⟨Z406,(R Z4075 u96 96),Z406,Z406⟩,(R u55 Z1139 55),(R u98 Z2148 98),Z3412⟩,⟨⟨Z562,Z4166,Z562,Z562⟩,(R u82 Z1328 82),(R u125 Z2310 125),Z3724⟩,⟨(R (R Z771 u71 71) u95 95),Z1507,(R (R Z2641 u119 119) u123 123),Z3919⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4019 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),(R u98 Z1950 98),Z3071⟩,⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,Z2200,Z3493⟩,⟨Z615,Z1381,Z2344,Z3774⟩,⟨Z787,(R Z1549 u96 96),Z2691,Z3939⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4039,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1032,(R u104 Z2055 104),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R Z510 u66 66),Z4134,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,Z2235,Z3589⟩,⟨Z647,Z1412,Z2376,Z3861⟩,⟨Z810,(R u98 Z1737 98),Z2776,Z3959⟩⟩,⟨⟨⟨Z287,Z4057,Z287,Z287⟩,(R u18 Z1094 18),Z2097,(R u125 Z3212 125)⟩,⟨⟨Z543,Z4150,Z543,Z543⟩,Z1285,Z2266,Z3637⟩,⟨Z669,Z1455,(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R u104 Z2897 104),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4007 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,(R u103 Z1893 103),Z2992⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1176 u71 71) u95 95),(R u98 Z2157 98),Z3452⟩,⟨Z581,(R u82 Z1334 82),(R Z2324 u111 111),Z3739⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1514,(R (R Z2645 u119 119) u123 123),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z982 18),(R u104 (R u103 Z2040 103) 104),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4121,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1202,(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨Z621,(R (R Z1393 u95 95) u123 123),Z2357,Z3823⟩,⟨Z791,(R (R Z1629 u31 31) u64 64),(R u55 Z2701 55),Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4043,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1051,Z2064,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,Z1256,Z2250,Z3596⟩,⟨Z652,Z1424,Z2435,Z3868⟩,⟨Z818,Z1746,(R Z2802 u117 117),Z3963⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4061,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1109 82),Z2106,Z3319⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,(R u18 Z1290 18),Z2270,Z3644⟩,⟨Z695,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨(R u82 Z901 82),(R Z1824 u40 40),(R (R Z2907 u119 119) u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨Z88,Z4011,Z88,Z88⟩,Z961,(R u34 Z1922 34),Z3003⟩,⟨⟨(R u1 Z426 1),(R Z4093 u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2163 98),Z3462⟩,⟨Z598,Z1349,Z2332,Z3758⟩,⟨Z779,Z1532,Z2667,Z3930⟩⟩,⟨⟨⟨Z175,(R Z4029 u117 117),Z175,Z175⟩,(R u82 Z998 82),(R u104 (R u103 Z2044 103) 104),Z3117⟩,⟨⟨Z489,Z4126,Z489,Z489⟩,Z1214,Z2224,Z3553⟩,⟨Z631,Z1399,Z2365,Z3840⟩,⟨Z795,(R u34 (R u1 Z1663 1) 34),Z2710,Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4047,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1074 u117 117),Z2083,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,Z1264,Z2255,Z3615⟩,⟨Z657,Z1436,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3876⟩,⟨(R Z827 u96 96),(R u103 Z1778 103),(R u63 (R u55 Z2815 55) 63),Z3967⟩⟩,⟨⟨⟨Z308,(R Z4065 u96 96),Z308,Z308⟩,(R u82 Z1119 82),(R Z2115 u97 97),Z3325⟩,⟨⟨Z554,(R Z4158 u117 117),Z554,Z554⟩,(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨Z720,(R u125 Z1491 125),Z2594,Z3911⟩,⟨(R u82 Z907 82),(R u104 (R u98 Z1836 98) 104),(R (R Z2934 u59 59) u61 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,(R u104 (R u98 Z1942 98) 104),Z3013⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1187,(R Z2192 u47 47),Z3471⟩,⟨Z610,(R (R Z1367 u31 31) u59 59),Z2339,Z3763⟩,⟨Z783,Z1545,Z2680,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4033,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u104 Z2051 104),(R Z3121 u123 123)⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,(R Z1229 u96 96),Z2230,Z3575⟩,⟨Z637,Z1404,Z2370,Z3849⟩,⟨Z804,(R u34 Z1719 34),Z2753,Z3955⟩⟩,⟨⟨⟨Z262,Z4051,Z262,Z262⟩,(R u18 Z1083 18),Z2091,(R Z3202 u61 61)⟩,⟨⟨Z532,Z4146,Z532,Z532⟩,Z1274,Z2259,Z3620⟩,⟨Z663,(R Z1446 u96 96),Z2511,Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1790 103),Z2859,Z3973⟩⟩,⟨⟨⟨(R u104 Z397 104),(R Z4071 u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,Z1129,(R u34 Z2125 34),Z3337⟩,⟨⟨Z558,Z4162,Z558,Z558⟩,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3716⟩,⟨Z724,Z1501,(R u55 Z2607 55),Z3915⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R u125 Z2956 125),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4000,(R u65 Z24 65),(R u65 Z24 65)⟩,Z940,(R Z1875 u39 39),Z2978⟩,⟨⟨(R u1 Z411 1),(R Z4076 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 Z1145 55),(R u98 Z2151 98),Z3417⟩,⟨⟨Z563,Z4167,Z563,Z563⟩,(R u82 Z1329 82),(R u125 Z2319 125),Z3730⟩,⟨(R (R Z772 u71 71) u111 111),Z1509,(R (R Z2642 u119 119) u123 123),Z3921⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),(R u104 (R u103 Z1985 103) 104),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4118,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1197,Z2205,Z3495⟩,⟨Z616,(R (R Z1389 u95 95) u123 123),Z2345,Z3794⟩,⟨Z788,(R Z1550 u96 96),Z2696,Z3940⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4040,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1038,(R u104 Z2056 104),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,Z1236,Z2240,Z3591⟩,⟨Z648,Z1413,Z2378,Z3863⟩,⟨Z812,(R u98 Z1739 98),Z2793,Z3960⟩⟩,⟨⟨⟨Z288,Z4058,Z288,Z288⟩,(R u82 Z1103 82),Z2100,(R Z3229 u128 128)⟩,⟨⟨Z544,Z4151,Z544,Z544⟩,Z1286,Z2267,Z3639⟩,⟨Z670,Z1464,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2898,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4008 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z951,(R (R Z1903 u97 97) u117 117),Z2994⟩,⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3456⟩,⟨Z588,Z1337,Z2329,Z3741⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1515,(R (R Z2646 u119 119) u123 123),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4026,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z983 18),(R u104 (R u103 Z2041 103) 104),Z3111⟩,⟨⟨(R Z484 u2 2),Z4122,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1205,(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z622,Z1394,Z2358,Z3833⟩,⟨Z792,(R (R Z1630 u31 31) u64 64),(R u55 Z2703 55),Z3945⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1052,Z2070,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,Z1259,Z2252,Z3601⟩,⟨Z653,Z1428,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3873⟩,⟨Z821,Z1754,(R Z2804 u117 117),Z3964⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4062,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1113 82),(R Z2111 u97 97),Z3321⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,(R u18 Z1293 18),Z2271,Z3651⟩,⟨Z704,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨(R u82 Z902 82),(R u104 (R u98 Z1826 98) 104),Z2912,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4012,(R u1 Z89 1),(R u1 Z89 1)⟩,Z962,(R u104 (R u98 Z1932 98) 104),Z3004⟩,⟨⟨(R u65 Z437 65),Z4095,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2166,Z3463⟩,⟨Z600,(R (R Z1363 u31 31) u59 59),Z2333,Z3759⟩,⟨Z780,Z1533,Z2670,Z3931⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,(R u82 Z1000 82),(R u104 (R u103 Z2045 103) 104),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,Z1215,Z2227,Z3559⟩,⟨Z632,Z1400,Z2367,Z3841⟩,⟨Z796,(R u34 (R u1 Z1666 1) 34),(R u55 Z2712 55),Z3951⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,Z2086,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z529,(R Z4143 u117 117),Z529,Z529⟩,Z1265,Z2256,Z3616⟩,⟨Z658,Z1440,(R (R Z2484 u111 111) u128 128),Z3878⟩,⟨(R Z828 u96 96),(R u103 Z1779 103),(R u63 (R u55 Z2817 55) 63),Z3970⟩⟩,⟨⟨⟨(R Z323 u39 39),(R Z4068 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1120 82),(R Z2116 u97 97),Z3327⟩,⟨⟨Z555,(R Z4159 u117 117),Z555,Z555⟩,(R u18 Z1305 18),(R Z2298 u47 47),Z3703⟩,⟨Z721,(R u125 Z1493 125),(R u55 Z2595 55),Z3912⟩,⟨(R u82 Z909 82),(R u104 (R u98 Z1837 98) 104),(R (R Z2935 u59 59) u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4016,(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,(R u104 (R u98 Z1943 98) 104),Z3015⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨Z612,Z1369,Z2341,Z3764⟩,⟨Z784,Z1546,Z2681,Z3936⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,(R u82 Z1011 82),(R u104 Z2052 104),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z501,Z4131,Z501,Z501⟩,(R Z1232 u96 96),Z2231,Z3578⟩,⟨Z638,Z1406,Z2371,Z3854⟩,⟨Z805,(R u34 (R Z1729 u2 2) 34),Z2755,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z275,Z4054,Z275,Z275⟩,(R u18 Z1087 18),Z2093,(R u125 Z3208 125)⟩,⟨⟨Z539,Z4147,Z539,Z539⟩,Z1277,Z2261,Z3632⟩,⟨Z664,Z1447,(R (R Z2537 u97 97) u117 117),Z3896⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1791 103),(R u55 Z2863 55),Z3974⟩⟩,⟨⟨⟨(R u104 Z398 104),(R Z4072 u96 96),(R u104 Z398 104),(R u104 Z398 104)⟩,(R u55 Z1133 55),(R u34 Z2132 34),Z3339⟩,⟨⟨Z559,Z4163,Z559,Z559⟩,(R u82 Z1322 82),Z2307,Z3718⟩,⟨(R (R Z747 u31 31) u47 47),Z1502,Z2624,Z3916⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),(R Z2962 u123 123),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,(R u103 Z1880 103),Z2989⟩,⟨⟨(R u1 Z414 1),(R Z4077 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u55 Z1148 55),(R u98 Z2152 98),Z3432⟩,⟨Z564,(R u82 Z1331 82),Z2320,Z3733⟩,⟨(R (R Z773 u95 95) u111 111),Z1510,(R Z2643 u119 119),Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4023,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z974 18),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z455,(R Z4119 u117 117),Z455,Z455⟩,Z1199,Z2211,Z3496⟩,⟨Z617,(R (R Z1390 u95 95) u123 123),Z2355,Z3799⟩,⟨Z789,Z1617,Z2697,Z3942⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,(R u104 Z2057 104),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z513,(R Z4136 u117 117),Z513,Z513⟩,Z1247,Z2242,Z3593⟩,⟨Z650,Z1420,Z2379,Z3864⟩,⟨Z814,(R u98 Z1742 98),Z2794,Z3961⟩⟩,⟨⟨⟨Z293,Z4059,Z293,Z293⟩,(R u82 Z1107 82),Z2102,Z3317⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,Z1287,Z2268,Z3641⟩,⟨Z671,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),(R u104 Z2901 104),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u34 Z1910 34),Z2995⟩,⟨⟨(R u1 Z423 1),Z4085,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1178 u71 71) u119 119),(R u98 Z2160 98),Z3458⟩,⟨Z590,Z1341,Z2330,Z3745⟩,⟨Z777,Z1516,Z2647,Z3926⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,(R u18 Z985 18),(R u104 (R u103 Z2042 103) 104),Z3112⟩,⟨⟨Z486,Z4123,Z486,Z486⟩,Z1211,(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨Z628,Z1395,Z2362,Z3835⟩,⟨Z793,(R (R Z1631 u31 31) u64 64),(R u55 Z2704 55),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4045 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,Z2076,Z3177⟩,⟨⟨Z524,Z4140,Z524,Z524⟩,Z1260,Z2253,Z3613⟩,⟨Z654,Z1429,(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨(R Z824 u96 96),(R Z1769 u39 39),(R u63 (R u55 Z2808 55) 63),Z3965⟩⟩,⟨⟨⟨Z302,Z4063,Z302,Z302⟩,(R u82 Z1114 82),(R Z2112 u97 97),Z3323⟩,⟨⟨Z550,Z4156,Z550,Z550⟩,(R u18 Z1297 18),Z2274,Z3654⟩,⟨Z718,(R u125 Z1480 125),(R u98 (R u82 Z2586 82) 98),Z3908⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2922,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4013,(R u1 Z91 1),(R u1 Z91 1)⟩,Z963,(R u98 Z1936 98),Z3007⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,Z2170,Z3465⟩,⟨Z607,(R (R Z1364 u31 31) u59 59),Z2335,Z3760⟩,⟨Z781,Z1534,Z2678,Z3933⟩⟩,⟨⟨⟨Z185,Z4031,Z185,Z185⟩,(R u82 Z1007 82),(R u104 (R u103 Z2046 103) 104),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z492,(R Z4128 u117 117),Z492,Z492⟩,Z1218,Z2228,Z3572⟩,⟨Z633,Z1401,Z2368,Z3842⟩,⟨Z797,(R u34 (R u1 Z1668 1) 34),(R u55 Z2713 55),Z3952⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),Z2088,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z530,(R Z4144 u117 117),Z530,Z530⟩,Z1267,Z2257,Z3618⟩,⟨Z659,(R Z1441 u96 96),Z2488,Z3879⟩,⟨(R Z829 u96 96),Z1780,(R u63 (R u55 Z2821 55) 63),Z3971⟩⟩,⟨⟨⟨Z353,(R Z4069 u96 96),Z353,Z353⟩,(R u82 Z1121 82),Z2117,Z3328⟩,⟨⟨Z556,(R Z4160 u117 117),Z556,Z556⟩,(R u18 Z1306 18),(R (R Z2299 u47 47) u61 61),Z3704⟩,⟨Z722,(R Z1494 u95 95),(R u55 Z2601 55),(R Z3913 u117 117)⟩,⟨(R u82 Z910 82),(R u104 (R u98 Z1838 98) 104),(R (R Z2938 u59 59) u61 61),(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,(R u104 (R u98 Z1944 98) 104),Z3016⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1191,(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨Z613,Z1370,Z2342,Z3765⟩,⟨Z785,(R Z1547 u96 96),Z2682,Z3937⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4035 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1012 82),(R u104 Z2053 104),(R Z3123 u128 128)⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,(R Z1233 u96 96),Z2232,Z3579⟩,⟨Z645,Z1407,Z2374,Z3858⟩,⟨Z807,(R u98 Z1735 98),Z2761,Z3957⟩⟩,⟨⟨⟨Z276,Z4055,Z276,Z276⟩,(R u18 Z1088 18),Z2094,(R u125 Z3209 125)⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,Z1282,Z2262,Z3633⟩,⟨Z667,Z1452,(R Z2538 u97 97),Z3897⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,(R u55 Z2866 55),Z3975⟩⟩,⟨⟨⟨(R u104 Z399 104),(R Z4073 u96 96),(R u104 Z399 104),(R u104 Z399 104)⟩,Z1135,(R u34 Z2137 34),Z3341⟩,⟨⟨Z560,Z4164,Z560,Z560⟩,(R u82 Z1323 82),(R u125 Z2308 125),Z3719⟩,⟨(R (R Z748 u31 31) u47 47),Z1503,Z2630,Z3917⟩,⟨Z917,Z1852,Z2965,Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
