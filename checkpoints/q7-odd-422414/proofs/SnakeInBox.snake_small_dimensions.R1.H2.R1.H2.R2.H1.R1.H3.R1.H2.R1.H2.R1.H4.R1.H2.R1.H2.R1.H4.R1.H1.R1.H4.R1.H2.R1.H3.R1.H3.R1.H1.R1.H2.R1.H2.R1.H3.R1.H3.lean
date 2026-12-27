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
private def s2532761 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131951865233436) (lf 155655) (lf 155655)) (lf 1876149) (lf 13758980235) (lf 925803)) (node (node (lf 11745353863) (lf 102266795671606) (lf 11745353863) (lf 11745353863)) (lf 11745452199) (lf 1089990970954121427) (lf 136905574121688)) (node (node (lf 118209782210711) (lf 136354072559706) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 136904298930389) (lf 3506491)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 123709823844560) (lf 3449251))) (node (node (node (lf 1237127) (lf 126454441230366) (lf 1237127) (lf 1237127)) (lf 3288670247) (lf 15906513101) (lf 132506990739664)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 14832836821) (lf 1711436585126035516)) (node (node (lf 119309428072601) (lf 16242221170) (lf 119309428072601) (lf 119309428072601)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3342661)) (node (lf 53328528793625) (lf 1441187618913386528) (lf 1941733) (lf 95667175669776))) (node (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (lf 58827831894059) (lf 15101206733) (lf 1099011914909499570)) (node (node (lf 99516071190675) (lf 1876032) (lf 99516071190675) (lf 99516071190675)) (lf 102816619602099) (lf 118211661586583) (lf 3178773)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974297) (lf 53332555767837) (lf 3391835)) (node (lf 123705863954589) (lf 1630279) (lf 108807456308923179341512744) (lf 86871619387416))) (node (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 1728595) (lf 136905641074869)) (node (node (lf 47830836371463) (lf 119861129461846) (lf 47830836371463) (lf 47830836371463)) (lf 7852171315) (lf 66526963769429) (lf 3326245)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 139103322218701) (lf 3211625)) (node (lf 811043) (lf 7047159881) (lf 7181459531) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 10603487262) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 5436448843) (lf 876591)) (node (node (lf 783713206245867654) (lf 119858981978166) (lf 783713206245867654) (lf 783713206245867654)) (lf 35737416622121) (lf 1089990970954113170) (lf 2072819)) (node (node (lf 7896026202252887867526) (lf 15033253984) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437233557518980268054) (lf 123709622395033) (lf 3350935)) (node (lf 157232310509590) (lf 68723839311901) (lf 123709555343520) (lf 3219847))) (node (node (node (lf 13355901063) (lf 136350046027806) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 15906480269) (lf 132506722107568)) (node (node (lf 10403094675) (lf 15369453626) (lf 10403094675) (lf 10403094675)) (lf 797232803100295312) (lf 14832803989) (lf 139104664527069)) (node (node (lf 7969822190145161576596) (lf 16913309820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558581) (lf 14698569931) (lf 3211601)) (node (lf 18143888220177) (lf 680003) (lf 7047274535) (lf 9664225296))) (node (node (node (lf 10403029131) (lf 1876131) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 16174948553) (lf 66528306159669)) (node (node (lf 117110136283283) (lf 16241279040) (lf 117110136283283) (lf 117110136283283)) (lf 133602810945683) (lf 972895731106496662) (lf 3375389)) (node (lf 102815008792731) (lf 136901614297241) (lf 105181121531399715324264476) (lf 3244381)) (node (lf 88521223381137) (lf 127008023060679) (lf 136904835915977) (lf 102264782405656))) (node (node (node (lf 10671497355) (lf 11677491246) (lf 10671497355) (lf 10671497355)) (lf 15906250925) (lf 63227757748243) (lf 9150688575524852891828)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 7852236853) (lf 66526963769369) (lf 3359023)) (node (lf 8043618171440365453450) (lf 12550824107) (lf 139103053652125) (lf 3285391)) (node (lf 1859747) (lf 15638012103) (lf 1941613) (lf 95667980976156)))) (node (node (node (node (lf 89070240874630) (lf 102265185058846) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 7315529805) (lf 7584161873)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (lf 35737416605713) (lf 5704933397) (lf 1990843)) (node (node (lf 84628054252200188107210772) (lf 138553498501216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146124410372118) (lf 8265118743802991411352) (lf 3506497)) (node (lf 87971601793174) (lf 103916399599773) (lf 1089997568963535010) (lf 3441021))) (node (node (node (lf 92919001325703) (lf 12214255651) (lf 92919001325703) (lf 92919001325703)) (lf 15637749927) (lf 1663175) (lf 1666395641519816754)) (node (node (lf 12013723795) (lf 133053390143546) (lf 12013723795) (lf 12013723795)) (lf 1080961228892078224) (lf 48934106587159) (lf 3260675)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 66524816023607) (lf 53332555817045) (lf 3359063)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 128108608643271) (lf 15369109520))) (node (node (node (lf 1663115) (lf 1335402) (lf 1663115) (lf 1663115)) (lf 3020251149) (lf 132506252353741) (lf 112434528969722038816768052)) (node (node (lf 954862087519248530) (lf 14630469699) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061901273753084066) (lf 53332287348821) (lf 3440927)) (node (lf 102814874558603) (lf 1116994424628740264) (lf 123709890977949) (lf 3440993)) (node (lf 725166411895472272) (lf 127008023044231) (lf 8855486620552901755048) (lf 119856968712216))) (node (node (node (lf 11745239175) (lf 11677769774) (lf 11745239175) (lf 11745239175)) (lf 8707709976289488486540) (lf 120410953392339) (lf 1693419988130267224)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 16443154611) (lf 136903762043093) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 35738222026805) (lf 1843297) (lf 3506547)) (node (lf 1384611) (lf 15638143177) (lf 110016382146554406048989228) (lf 10469531676)))) (node (node (node (node (lf 4764917767) (lf 119857371365406) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 14832738507) (lf 132507057856721)) (node (node (lf 114910844690577) (lf 136351656640566) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446929) (lf 14564368595) (lf 68727329235005)) (node (node (lf 119307817394327) (lf 1876074) (lf 119307817394327) (lf 119307817394327)) (lf 100617327796375) (lf 1794139) (lf 3195205)) (node (lf 35736342749213) (lf 1135011022429913260) (lf 893029) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 524323) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637881001) (lf 53331750395921) (lf 134706483716307)) (node (node (lf 14161436819) (lf 14362001472) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 1540279456911376406) (lf 3449251)) (node (node (lf 32437673615379) (lf 16643981418) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023605) (lf 51133398294557) (lf 3539287)) (node (lf 53330676293657) (lf 1745101) (lf 1044962122311188646) (lf 133050571571216))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 7315267629) (lf 123709085524113) (lf 136905641320661)) (node (node (lf 47832447000599) (lf 16107044931) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 53332287348761) (lf 3195173)) (node (lf 120407194820755) (lf 32439015923739) (lf 121510733389981) (lf 3162467)) (node (lf 1008894837687255184) (lf 5973286983) (lf 7315742795) (lf 10201415704))) (node (node (node (lf 1433745) (lf 131953073193006) (lf 1433745) (lf 1433745)) (lf 1360113478899417126) (lf 120410819158163) (lf 136905641238745)) (node (node (lf 118208171532435) (lf 126458467762266) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 123709622509721) (lf 3522871)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 1585320401054597152) (lf 3252619)) (node (lf 1482921) (lf 1663051) (lf 139104127393965) (lf 10469810204))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051376877596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 120410282221707) (lf 925799)) (node (node (lf 1302663) (lf 12214337590) (lf 1302663) (lf 1302663)) (lf 96768768688294) (lf 981902380739747986) (lf 136905574121656)) (node (node (lf 118209782145159) (lf 138553095848026) (lf 118209782145159) (lf 118209782145159)) (lf 31339772796967) (lf 123709622493337) (lf 3522875)) (node (lf 1302559) (lf 68723839311925) (lf 1013430876934635680) (lf 3506553))) (node (node (node (lf 1368199) (lf 10604068894) (lf 1368199) (lf 1368199)) (lf 3825541159) (lf 14027432077) (lf 132506990739632)) (node (node (lf 3422773267) (lf 119859250413626) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 16443449557) (lf 16980549869)) (node (node (lf 119309428007049) (lf 16643981413) (lf 119309428007049) (lf 119309428007049)) (lf 101167352037526) (lf 14832853203) (lf 3162439)) (node (lf 35736342749201) (lf 1441187618644951072) (lf 2007269) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 14630469667) (lf 5033385995) (lf 5033385995)) (lf 58827831861259) (lf 16174948557) (lf 2007157)) (node (node (lf 117108257235091) (lf 15435874368) (lf 117108257235091) (lf 117108257235091)) (lf 100617462112403) (lf 118761685926086) (lf 3277077)) (node (node (lf 50031738707979) (lf 136355683172466) (lf 50031738707979) (lf 50031738707979)) (lf 136901614297269) (lf 68725987057741) (lf 3440987)) (node (lf 88521357598865) (lf 12027736542807803314182) (lf 136905372803303) (lf 10939990040))) (node (node (node (lf 112711552966797) (lf 100067235512366) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 63228026200147) (lf 139104664330421)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 53332287332377) (lf 3162407)) (node (lf 8043492070650799079562) (lf 12685107379) (lf 123709890863261) (lf 3309929)) (node (lf 1368227) (lf 7047028745) (lf 7181459499) (lf 86871887822876)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (lf 127005338443943) (lf 6241755211) (lf 843823)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 1744981) (lf 2072795)) (node (node (lf 7896026205551489900678) (lf 131956428636256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1396146674501828646) (lf 136904298930329) (lf 3375425)) (node (lf 157232243359766) (lf 95509714816837451367415836) (lf 1859683) (lf 3375485))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 14027415751) (lf 1990771)) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (lf 1080961229026328744) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 7969822186296669536392) (lf 15435907174) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 14698504347) (lf 3244369)) (node (lf 35736342732825) (lf 811075) (lf 6913024071) (lf 117657408552976))) (node (node (node (lf 13624254603) (lf 15435874339) (lf 13624254603) (lf 13624254603)) (lf 783720904639398026) (lf 16175079633) (lf 68727329415253)) (node (node (lf 99516339658901) (lf 16643981376) (lf 99516339658901) (lf 99516339658901)) (lf 102816619585683) (lf 118761685827734) (lf 3391773)) (node (lf 120407194837147) (lf 136901614280857) (lf 123709890978005) (lf 3318163)) (node (lf 123705863938201) (lf 15503909063) (lf 136904835915945) (lf 10201071640))) (node (node (node (lf 11745239179) (lf 117659421818926) (lf 11745239179) (lf 11745239179)) (lf 12684992653) (lf 102157552558725185994768402) (lf 9298262528114529304756)) (node (node (lf 87421443301511) (lf 14362165334) (lf 87421443301511) (lf 87421443301511)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3244337)) (node (lf 8043618172539877081226) (lf 12550758555) (lf 9298167940976811344076) (lf 3359091)) (node (lf 434217) (lf 14564335817) (lf 68727060930667) (lf 100066027552796)))) (node (node (node (node (lf 2617319431) (lf 10603724830) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 5436448781) (lf 7584161841)) (node (node (lf 11879456905) (lf 12214681654) (lf 11879456905) (lf 11879456905)) (lf 62126769446957) (lf 7852466261) (lf 1794235)) (node (node (lf 84628054252200188107210760) (lf 15435874405) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957927) (lf 9150562459341049888920) (lf 3522881)) (node (lf 1318945) (lf 139100905971869) (lf 133056209641634) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 13960298694) (lf 1666395641519685682)) (node (node (lf 14161207443) (lf 136351925076026) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 1540279456911474758) (lf 3285391)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136297) (lf 53332555817037) (lf 3408215)) (node (lf 53330676293661) (lf 1679561) (lf 128108608413863) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 123709085556881) (lf 112434676543674628493180980)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 48934106603545) (lf 3490079)) (node (lf 120407060603019) (lf 1116994424494424216) (lf 139103053766869) (lf 3490145)) (node (lf 8264866511433774596240) (lf 1035945575462789254) (lf 9150634525732254580904) (lf 123155503644696))) (node (node (node (lf 1187975) (lf 15369355310) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 133605092925651) (lf 1693419988130267192)) (node (node (lf 118207768879239) (lf 138552827412566) (lf 118207768879239) (lf 118207768879239)) (lf 12685090997) (lf 119311441764505) (lf 3408183)) (node (lf 86322065875085) (lf 35738222026797) (lf 1585320401323098192) (lf 3539315)) (node (lf 1417379) (lf 14564270217) (lf 139104396091597) (lf 117658213859356)))) (node (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (lf 8486322021408760414342) (lf 15906480331) (lf 132507057856689)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 14832804051) (lf 1711436585663037532)) (node (node (lf 119307280490633) (lf 16107044965) (lf 119307280490633) (lf 119307280490633)) (lf 828762948696850582) (lf 1558296054712647754) (lf 3227973)) (node (lf 53328528793629) (lf 35738222010417) (lf 958565) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 1335360) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 53331750363153) (lf 16309313747)) (node (node (lf 7748434236364146507923) (lf 14630469696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92484965266054652776169490) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 50029859659795) (lf 16912449642) (lf 50029859659795) (lf 50029859659795)) (lf 35737953443865) (lf 51133398229021) (lf 3211609)) (node (lf 53330676293649) (lf 1876173) (lf 127558852591782) (lf 136349106503696))) (node (node (node (lf 95118293049483) (lf 16643981347) (lf 95118293049483) (lf 95118293049483)) (lf 7315365933) (lf 132505178546321) (lf 136905641320629)) (node (node (lf 30238650327059) (lf 16241279043) (lf 30238650327059) (lf 30238650327059)) (lf 3825639475) (lf 66526426882121) (lf 3227941)) (node (lf 102815008776331) (lf 1414163272303001642) (lf 139103053766813) (lf 3260771)) (node (lf 319523) (lf 7047028807) (lf 7315742763) (lf 131951596797976))) (node (node (node (lf 11745353867) (lf 133052584837166) (lf 11745353867) (lf 11745353867)) (lf 97318524510375) (lf 133604958691475) (lf 136905641238713)) (node (node (lf 118209782145171) (lf 14630600794) (lf 118209782145171) (lf 118209782145171)) (lf 16443220149) (lf 136903762043081) (lf 3359035)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 123709890961617) (lf 3375481)) (node (lf 1876137) (lf 58829979607051) (lf 1135039063399366828) (lf 15369207836))))) (node (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 14698504331) (lf 925743)) (node (node (lf 1433735) (lf 12214362166) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 1089988771796639890) (lf 136905573990584)) (node (node (lf 6715326495144419672198) (lf 15369764960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772796951) (lf 136903762026649) (lf 3244349)) (node (lf 1288047087694594070) (lf 35738221912093) (lf 123709823844512) (lf 3539321))) (node (node (node (lf 1630343) (lf 131951999451166) (lf 1630343) (lf 1630343)) (lf 7046766631) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 5570453523) (lf 123157785346106) (lf 5570453523) (lf 5570453523)) (lf 132503030833297) (lf 14564368533) (lf 16980484317)) (node (node (lf 6789122479188201341064) (lf 16644874360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617260679318) (lf 121510733439131) (lf 3342663)) (node (lf 53328528793617) (lf 581699) (lf 1892455) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (lf 90068884478223274941366282) (lf 14027432081) (lf 68727597867123)) (node (node (lf 99516339626131) (lf 868416) (lf 99516339626131) (lf 99516339626131)) (lf 133602945179827) (lf 972895731106496662) (lf 3375385)) (node (node (lf 87421711769747) (lf 138554706460786) (lf 87421711769747) (lf 87421711769747)) (lf 101717107875993) (lf 53332555702301) (lf 3490139)) (node (lf 123705863954585) (lf 14430052551) (lf 132506789404873) (lf 95667712540696))) (node (node (node (lf 918820095555379338) (lf 102266258800686) (lf 918820095555379338) (lf 918820095555379338)) (lf 12685025453) (lf 63228026216531) (lf 9298276040563618513108)) (node (node (lf 87421443301523) (lf 14362124374) (lf 87421443301523) (lf 87421443301523)) (lf 3825639445) (lf 66526963769417) (lf 3244331)) (node (lf 8043618172539944263826) (lf 12685107371) (lf 139103322218653) (lf 3309933)) (node (lf 1400995) (lf 14027399367) (lf 7181262891) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (lf 127005875314855) (lf 7315497035) (lf 1974385)) (node (node (lf 9731940489) (lf 12214640694) (lf 9731940489) (lf 9731940489)) (lf 62126769446959) (lf 5973385299) (lf 2072763)) (node (node (lf 7896026205551422750854) (lf 133055940280416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501828630) (lf 136903761928345) (lf 3408193)) (node (lf 10805829783) (lf 95509714830349899516968988) (lf 106993846205060452603936802) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 11677319203) (lf 40133852274697) (lf 40133852274697)) (lf 11879653543) (lf 1712331) (lf 64329148424243)) (node (node (lf 14161191059) (lf 12483117114) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328720) (lf 9003002018649834406036) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 131956831289446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 990912328639266970) (lf 3162451)) (node (lf 53328528777241) (lf 598083) (lf 6913024039) (lf 119856431841296))) (node (node (node (lf 1269899) (lf 15436374118) (lf 1269899) (lf 1269899)) (lf 837764100167843978) (lf 15101206673) (lf 68727597867093)) (node (node (lf 117108525703317) (lf 16912449600) (lf 117108525703317) (lf 117108525703317)) (lf 133603213631667) (lf 118211594469526) (lf 3359007)) (node (lf 102814874558611) (lf 136901614182553) (lf 123709890977997) (lf 3375457)) (node (lf 123705863938193) (lf 14430036103) (lf 136905372803273) (lf 10201096216))) (node (node (node (lf 1187979) (lf 119858445107246) (lf 1187979) (lf 1187979)) (lf 15906349229) (lf 102158438002440724053245970) (lf 9298276040562678857908)) (node (node (lf 100615985504407) (lf 131955757547606) (lf 100615985504407) (lf 100615985504407)) (lf 12685058227) (lf 103972048137830297449857048) (lf 3162419)) (node (lf 1286173) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3391859)) (node (lf 434221) (lf 15638077641) (lf 68726792478797) (lf 102265050841116)))) (node (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 127005875298439) (lf 7315496973) (lf 7583965233)) (node (node (lf 14026940553) (lf 131953610063926) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 5973385237) (lf 138554707230906)) (node (node (lf 101715094462613) (lf 15436914790) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957911) (lf 9150593986187843141784) (lf 3547567)) (node (lf 18144022470681) (lf 139100905906333) (lf 827491) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 1712209) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 138550948364346) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 12617969311018801217558) (lf 3326211)) (node (node (lf 50029859676187) (lf 16107044970) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136281) (lf 68725987057755) (lf 3424599)) (node (lf 35736342700049) (lf 1745097) (lf 127558852821190) (lf 9664544784))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 132505178579089) (lf 112434676557187076642734132)) (node (node (lf 30238650343447) (lf 15435874371) (lf 30238650343447) (lf 30238650343447)) (lf 8929061900174174208146) (lf 53332287348809) (lf 3522847)) (node (lf 120409073885339) (lf 1531963) (lf 121510733455517) (lf 3514795)) (node (lf 1008894837821505680) (lf 1646665) (lf 9150666052578913616040) (lf 15369175064))) (node (node (node (lf 11745353873) (lf 126455514972206) (lf 11745353873) (lf 11745353873)) (lf 3288719403) (lf 118211795902611) (lf 1693419988130136120)) (node (node (lf 118209782161559) (lf 123159932829786) (lf 118209782161559) (lf 118209782161559)) (lf 12416622741) (lf 123709622509769) (lf 3424567)) (node (lf 121506572230805) (lf 35738222026781) (lf 1585320401323098144) (lf 3309941)) (node (lf 1482915) (lf 15638012041) (lf 139104396091565) (lf 119857237147676)))) (node (node (node (node (lf 1122439) (lf 10604027934) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 13758980237) (lf 132507057660081)) (node (node (lf 1204243) (lf 12482773050) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 16443416787) (lf 1711436585663037500)) (node (node (lf 119309428007061) (lf 16108003440) (lf 119309428007061) (lf 119309428007061)) (lf 101167352135846) (lf 1558296054712647706) (lf 3260741)) (node (lf 18144022437905) (lf 1441187618913452080) (lf 1876195) (lf 86871082516496))) (node (node (node (lf 1138699) (lf 548899) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 62128917192721) (lf 16309313715)) (node (node (lf 10182981059645553156114) (lf 15033172032) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3547567)) (node (node (lf 32437673615371) (lf 133057014022256) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023593) (lf 68725718605853) (lf 3293529)) (node (lf 88521357631641) (lf 1876181) (lf 127008761233574) (lf 138548129792016))) (node (node (node (lf 112710479093899) (lf 16644333688) (lf 112710479093899) (lf 112710479093899)) (lf 7315234829) (lf 132506252353681) (lf 139104933028053)) (node (node (lf 47830836371475) (lf 16643981379) (lf 47830836371475) (lf 47830836371475)) (lf 4094074931) (lf 48934106505241) (lf 3260709)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 139103322218709) (lf 3309923)) (node (lf 352291) (lf 5973352521) (lf 59930565173323) (lf 133051108442136))) (node (node (node (lf 1302667) (lf 136351119769646) (lf 1302667) (lf 1302667)) (lf 11879702699) (lf 120410953375891) (lf 136905641107641)) (node (node (lf 100615985488007) (lf 131956025983066) (lf 100615985488007) (lf 100615985488007)) (lf 16443154581) (lf 119311441666201) (lf 3391803)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 123709890961569) (lf 3408249)) (node (lf 1482925) (lf 12175328511995280900106) (lf 1080994217999302828) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 119860459298954) (lf 876647)) (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 35737416622125) (lf 1089990970819895442) (lf 136904768684216)) (node (node (lf 7895918115861830975622) (lf 126458870415456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772698647) (lf 136904298930377) (lf 3277117)) (node (lf 157232310509594) (lf 68723839311917) (lf 123709823778976) (lf 3187075))) (node (node (node (lf 11208417415) (lf 133051511095326) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 14832738445) (lf 132506990543024)) (node (node (lf 10134659219) (lf 12483076154) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 16443482325) (lf 16980484285)) (node (node (lf 7969714099905612644488) (lf 16912449637) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 121510733373595) (lf 3342667)) (node (lf 53330676293663) (lf 614467) (lf 7047274595) (lf 9664200720))) (node (node (node (lf 1155211) (lf 15033720928) (lf 1155211) (lf 1155211)) (lf 102816082665643) (lf 15101206729) (lf 66528306159701)) (node (node (lf 117108525670547) (lf 16107044928) (lf 117108525670547) (lf 117108525670547)) (lf 102816485367955) (lf 118761685926038) (lf 3424537)) (node (node (lf 87421711769739) (lf 138555109113976) (lf 87421711769739) (lf 87421711769739)) (lf 136901614297257) (lf 68725987057693) (lf 3539291)) (node (lf 123705863954577) (lf 15503794375) (lf 132506789404841) (lf 100065759117336))) (node (node (node (lf 918828891648401546) (lf 11677466670) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 50033618214931) (lf 9298276040563618513076)) (node (node (lf 100615582834835) (lf 15369683030) (lf 100615582834835) (lf 100615582834835)) (lf 7852204085) (lf 53332287234073) (lf 3326251)) (node (lf 8043618172539944263818) (lf 12685107355) (lf 139103053717661) (lf 3342701)) (node (lf 1466531) (lf 14564270279) (lf 58830516477995) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 100066161770526) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 6241787981) (lf 7584194609)) (node (node (lf 14026940557) (lf 15369420854) (lf 14026940557) (lf 14026940557)) (lf 62125695688721) (lf 7852433491) (lf 1990875)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 1396146674501730326) (lf 9150593986187843240136) (lf 3440961)) (node (lf 10671579287) (lf 103916399665309) (lf 126459139874978) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 11678277678) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 1712327) (lf 1666395641519816786)) (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 1761367) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 133056342933606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 1810525) (lf 3342675)) (node (lf 35736342732817) (lf 630857) (lf 6912794663) (lf 123154966773776))) (node (node (node (lf 1400971) (lf 868387) (lf 1400971) (lf 1400971)) (lf 3288703019) (lf 16174948497) (lf 68727597867061)) (node (node (lf 954862087250813074) (lf 14362001475) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602945163411) (lf 1777753) (lf 3408159)) (node (lf 120407060603027) (lf 833265998702641304) (lf 139103322218715) (lf 3408225)) (node (lf 123705863905425) (lf 15503777927) (lf 136905372803241) (lf 117657945423896))) (node (node (node (lf 10671497351) (lf 123156980039726) (lf 10671497351) (lf 10671497351)) (lf 15906218125) (lf 102158438020455122562727954) (lf 2039929)) (node (node (lf 118208171548823) (lf 133055269191766) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 123709622509781) (lf 3277107)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 9298154428528259072156) (lf 3424627)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 68726792478765) (lf 10469507100)))) (node (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 14027432139) (lf 62129722695729)) (node (node (lf 11879587985) (lf 133053121708086) (lf 11879587985) (lf 11879587985)) (lf 62126769446953) (lf 7852433429) (lf 2072701)) (node (node (lf 88520954929289) (lf 868453) (lf 88520954929289) (lf 88520954929289)) (lf 101717107859607) (lf 9150593986187708924056) (lf 3178821)) (node (lf 18144022470673) (lf 851282596235411612) (lf 860261) (lf 3383707))) (node (node (node (lf 756688309946753158) (lf 12483584058) (lf 756688309946753158) (lf 756688309946753158)) (lf 12416524425) (lf 62128917192781) (lf 16443662563)) (node (node (lf 14161240211) (lf 548928) (lf 14161240211) (lf 14161240211)) (lf 63225878454323) (lf 1540279456911474710) (lf 3350935)) (node (node (lf 50031738724379) (lf 16241279082) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 53332555816989) (lf 3490135)) (node (lf 53328528744465) (lf 1876169) (lf 127558852821158) (lf 131951059927056))) (node (node (node (lf 42333143965709) (lf 16241279011) (lf 42333143965709) (lf 42333143965709)) (lf 3288702989) (lf 132506252353737) (lf 139104933028083)) (node (node (lf 47830836387863) (lf 868419) (lf 47830836387863) (lf 47830836387863)) (lf 8929061901273685835922) (lf 66526963769431) (lf 3178789)) (node (lf 102815008776339) (lf 33539064487963) (lf 139103053766861) (lf 3539297)) (node (lf 1008894837821472912) (lf 5436416071) (lf 7315742819) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 11677810734) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 133605361361107) (lf 1693419987324829752)) (node (node (lf 100615985488019) (lf 14630559834) (lf 100615985488019) (lf 100615985488019)) (lf 16443187381) (lf 136904298930391) (lf 3506487)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 1585320401323032608) (lf 3342709)) (node (lf 1417385) (lf 8560262142083443769480) (lf 132507057627309) (lf 123155772080156)))) (node (node (node (node (lf 10134560903) (lf 15369224222) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 14832771277) (lf 132506789224625)) (node (node (lf 3422724115) (lf 12482797626) (lf 3422724115) (lf 3422724115)) (lf 97318524493969) (lf 14295916693) (lf 1711436585662906428)) (node (node (lf 101715631349897) (lf 16241279077) (lf 101715631349897) (lf 101715631349897)) (lf 101167352135830) (lf 1558296054712582170) (lf 3293509)) (node (lf 35736342749209) (lf 1441187618913452064) (lf 1908965) (lf 10939924496))) (node (node (node (lf 2885787659) (lf 14362001443) (lf 2885787659) (lf 2885787659)) (lf 58827831877675) (lf 12396716465226405969936) (lf 133605898215603)) (node (node (lf 86321931657363) (lf 827456) (lf 86321931657363) (lf 86321931657363)) (lf 92487031319405306755432466) (lf 119311441649815) (lf 3383707)) (node (node (lf 50029859659787) (lf 136355548954736) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023577) (lf 68725987057749) (lf 3359067)) (node (lf 88521357631633) (lf 125358554317000) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 8855446076609772716176) (lf 139104933028021)) (node (node (lf 30238650327047) (lf 16912449603) (lf 30238650327047) (lf 30238650327047)) (lf 3557187605) (lf 66526426882073) (lf 3309861)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 123709890928797) (lf 3342691)) (node (lf 417827) (lf 7047094345) (lf 59930564976683) (lf 136349643374616))) (node (node (node (lf 1433739) (lf 138550143057966) (lf 1433739) (lf 1433739)) (lf 11879702695) (lf 133605092909203) (lf 136904835801273)) (node (node (lf 118208171532423) (lf 133055537627226) (lf 118208171532423) (lf 118208171532423)) (lf 9002857885867424759956) (lf 136903762043033) (lf 3440955)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 123709622460577) (lf 3424633)) (node (lf 1876141) (lf 14698520779) (lf 1135037413527748780) (lf 10469851164))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3e147829910cd 0xa3c3d0828d0f4d 0x21d403c87b29293 0xefa4a5c6030c0a) (w 0x181443a494d87d6 0x182c43c494f925a 0x1b324a7c94f0c06 0x254e38589518f2e)) (q (w 0x13a43eb4955830a 0x25663cb870a92af 0x1f6a4adc9530741 0x257649f890b09d2) (w 0x1c4a4afc1410309 0x25861d187138d7a 0x255e4988957120d 0x1b4c1d186bb0e21))) (q (q (w 0x25963c0877e92c7 0x25a633989678e1e 0xa641d1496b8746 0x25be27e83be92db) (w 0x1dea374c7970dd1 0x1d424b8c18912a2 0x25d63bf89738f02 0x25e633a89778af2)) (q (w 0x22aa4bdc1a70af1 0x1d324bec8f90282 0x1e5c3bd497f92a2 0x260e19f86749303) (w 0x1d3437dc7970df5 0x209421e879c930b 0x1c7c3a586de930f 0x262e1d8898983de)))) (q (q (q (w 0xc7a4c0c9810de1 0x8c42ea498d864e 0x264620083be931f 0x1b524c9c6bb0f05) (w 0x38c4af46d58d7a 0x20024cbc1a7132b 0x180c485499986ea 0x2676069831e9337)) (q (w 0x267e46386031185 0x268630086071259 0x69c4d1c141030d 0x69c0d187ae934b) (w 0x26a630088ae934f 0x26ae47083cb11f1 0x1b5c376c7870dd9 0xc2a15ec1ef057a))) (q (q (w 0x16cc2e949ad8662 0x100421949af87d2 0xddc1ce49b18886 0x19b617b866c9367) (w 0x26d631484210c45 0x26de1f283eb0995 0x26e61f28443077d 0x26ee0d080d50311)) (q (w 0xd6c4dec6fb0e15 0x22f42a788cc937f 0x1de438d49c19176 0x16da3a4c3b10e92) (w 0x230c2e189c38422 0x232c46388671106 0xe844a98188938b 0x27262848588938f))))) (q (q (q (q (w 0x272e3c6878f0e9d 0x6424e6c44b0b11 0x210400849cf81de 0x274e043886293a3) (w 0x1d4a4eac6bf0f15 0x276638889d78eaa 0x115c2c449db8aee 0x1bd635c86f493bb)) (q (w 0x275436649df861e 0x27564bf85768d9b 0x27863c6878f0e19 0x54c00849e38742) (w 0x1e5c39f49e5829e 0x1c024f3c74d0e7f 0x1e3c37e49e98d76 0x1d124f5c6cf0dfb))) (q (q (w 0x279445149e993d2 0x211400849e5906e 0x5540a68151108b 0x1cfc3c549e593ca) (w 0x27be430801093db 0x4241dc83b0021 0x20dc0084847908e 0x157422383be906f)) (q (w 0x16142c489f18ac2 0x27d61e5843293e7 0x15844fbc4410b0d 0x27cc2848503077e) (w 0x15842ae83be93f3 0x25be279896e93f7 0x211a4fec9d90741 0x2c0b249ff80fa)))) (q (q (q (w 0xc3c441416582ce 0x280622083be82cf 0x21261df88490021 0x19d2501c7970de1) (w 0x259c33a49939326 0x281e38983a0940b 0xc3c504ca030e15 0x283635d86f69417)) (q (w 0x1b44507c7810e69 0x1cc2509c4b91423 0x285e3bd8a158f2e 0xc4250cc6f50da1) (w 0x43250dc6d3141a 0x20cc0084a1d815e 0x264e4c987369067 0x22e4443833111e1))) (q (q (w 0x28861088324943f 0x22622abc557077d 0x288e445888709ae 0x1e32512ca150e99) (w 0x1aec3694a278f1e 0x1b4e27f86848d77 0x243a398c9590e61 0x256644588bd0662)) (q (w 0x1b7415f86b30ddd 0x239c42082028d67 0x28a638b83b09083 0x218649488610405) (w 0x24a6302860b0b81 0x1ade0f786b70dc1 0xb961d882e51311 0x55c370c0e50321)))))) (q (q (q (q (q (w 0x28ae32b86849313 0x20ea516c47d098d 0x79c1924a2f80fa 0x17cc3104a3183c6) (w 0x28d637e86f29467 0x27ea51bc1590321 0x1e3c3a04a3988ae 0x147451ec7331477)) (q (w 0x2906232851c947f 0x23a2521c6570d01 0x189a522c8ed0b86 0x119440c4a478be6) (w 0x1440444a49904e 0x10641df4a4b8866 0x622526c5870866 0x20344358a4f9426))) (q (q (w 0x294e2208a4c94a3 0x295641286011045 0x201a52bc2110b75 0x1ff252cc37706ea) (w 0x22c252dc8ab06ea 0x292252ec80306ea 0x2322524c6930d22 0x1a4c34888bb08ca)) (q (w 0x298630488ac94bf 0xe2443f4a6390ca 0x98c1414a658fd2 0x299e225829d0c4e) (w 0x424b1c9630311 0x28c4008482f905e 0x12a40ba80d09463 0xbbc06841758152)))) (q (q (q (w 0x1fdc09a88f494d3 0x29b64dc862894d7 0x29be2b4839502fd 0x13cc538c475098d) (w 0x8660f1821894e7 0x189c31183ed0ba5 0x181c301893494eb 0x208409987fc94ef)) (q (w 0x168c3414a799156 0xb2c18f4a7b8b3e 0xfc43144a7d81ce 0x182443c4a7f87d6) (w 0x180443b4a81926a 0x2a065408a838c0a 0x2a1643584d710f9 0x21bc543c6091211))) (q (q (w 0x244429e88f49513 0x17141fb4a8b8fee 0x9041af4a8d8892 0xa2c1d14a8f8702) (w 0x1dbe3c0876e9523 0x188a3b5c7970ed5 0x6f40c847978bd2 0xd4254ac0ef1527)) (q (w 0xaa254bc1f703fa 0x27841cf4a998466 0x1a7a54ec69f1537 0x1e3c3794a9f93c2) (w 0x1dec33b4aa18eda 0x1a7c35c87909547 0x16842ff46b98efe 0x2a96513877c8eff))))) (q (q (q (q (w 0x2a9e1cf89bd06b9 0xc36b87870d59 0x16fc3394aa983de 0x191e32386749557) (w 0x20a2556c4e90ce9 0x1e3c3b64aaf8c8a 0x2ac614286268edb 0xe82559c1591075)) (q (w 0xcc44624ab58e16 0x2abc4154ab79272 0x1abc3568002955f 0x1afc378830c8d5b) (w 0x1afe32286328d5f 0x19da378c159108d 0x1f7a55cc30f1302 0xd7a55dc32f0662))) (q (q (w 0x90443e4abd937a 0xcc443342419166 0x11241df4abf90c6 0x1af635e87029583) (w 0x2ab2381c6450d3d 0x16742c84aad866a 0x1bec3c5459183d2 0x2b161c488bc9587)) (q (w 0xc2a563c3310745 0xcc44094a35946a 0x154e2a985569593 0xc322abc4a30cd1) (w 0xd72504c39f1412 0x12742424acb8572 0x2b3e2e28620959b 0x18a2568c5e90c41)))) (q (q (q (w 0x1e1c3964ad3850a 0x160238bc7170e5b 0x21c4174ad58896 0x16fc33b4ad78106) (w 0x21e414587b695b3 0x2b76139828d15b7 0xc7a56dc94915b5 0xcd44654adf8566)) (q (w 0xf1427783be95c3 0x132a571c4cd098e 0xefa572c4f5078a 0xe043f74ae78a9a) (w 0x2bae25083be95d3 0x2bb620f89b7098e 0x28ba577c3c50865 0x7f41584a2f8106))) (q (q (w 0x189c11a85d295e3 0x13d41df4af38c42 0x9941cb4af589de 0x2be61e684cc95ef) (w 0x189a57dc1c10b0d 0x141c1df4afd8896 0x2c062f48ab095ff 0x19aa581c1f706a5)) (q (w 0x2c16340868705ee 0x19d2583c54b15cd 0x2c2e3228b0989be 0xab615781f70559) (w 0x1a0434282390ba1 0x17462238a00855f 0x862500c44b0865 0x866192831f045e))))))) (q (q (q (q (q (q (w 0x16123e1c7c30021 0x42586c4c70936 0x115c1df41f183e2 0x1a042d18b04961f) (w 0x162420f85849623 0xecc1dc85131627 0x161c1f58584962b 0x163e2ce858e962f)) (q (w 0x15e24fec9fd0ae9 0x7144c44b19887a 0x1a0411c86849637 0xa41e5810c963b) (w 0x1ace35981ee963f 0x262a590ca11096d 0xcf424b841504ba 0x5c434f86a10672))) (q (q (w 0x1b243c5839f02de 0x25fc2ba425d8e16 0x1b2606b8184882b 0x1b3a591c2c3063d) (w 0x27ac0c34b258f1e 0x68c594c35d164f 0x4d412e4b2b86ee 0x16ea12ec1990712)) (q (w 0xd7a596c3ed07ca 0x4cc3648b2f93d6 0x2cce27b84c69663 0xc3459aca190311) (w 0x2ce61c4839e966f 0x17fa502ca05073d 0x170c31445ff884a 0x12e451285789677)))) (q (q (q (w 0x1d065928740967b 0x2c960a0851f12be 0x2cfe2848503077d 0x2d0614285bf0c51) (w 0xcfc1d18b438cee 0x2bfe2808afe968b 0x17fa587c451161d 0x2d1e314862104d2)) (q (w 0x29fc31185f7077d 0x2d2e4bf85789693 0x4cc0c24b4d830e 0x35c26c8a12969f) (w 0x65c3df4b518d92 0x7401d4b538f32 0xf2c266403b8136 0x2d5e29a851e96ab))) (q (q (w 0x15d25acc0231495 0x1dc25adc51d13ce 0x2d763a2862f0eaa 0xff435a87090e4d) (w 0x283439b4b5f8006 0x219a5b0c30d141b 0x67c4334b638376 0x2d9e50c830c96cb)) (q (w 0x25cc2ba4b69830a 0x28440c447358e6a 0x2d2c0c24973896e 0x38c509818496d7) (w 0x8342e385b696db 0x2dc60dc886696df 0x1f12390c7210761 0x27843504b7381ea))))) (q (q (q (q (w 0x2dd630c868093c3 0x1cda5bbc37710cd 0x1c4c59c47378eaa 0x1c5437c4b798eae) (w 0x1c560e780888df3 0x1a825bdc0250865 0x1d4e3a987550f26 0x2dea3c9c38106b9)) (q (w 0x1e343504b7d8896 0xf2c261478d8f1e 0x1e8403b880c96ff 0x10cc5bd83d29703) (w 0x2e1626785749707 0x20325c3c4f70b01 0x20325c4c7e90382 0x279c2bb4b8b838a))) (q (q (w 0x2e3e0718184971b 0x2e4621284210b01 0x1dd25c5cb8b0f89 0xec4329871f0e96) (w 0x1d4450784b68ca7 0x2e56059831e9727 0x172c2db822f0d0d 0x2e6610685b6972f)) (q (w 0x1c6c1d84b9b8b96 0x2e763a685728e37 0x16f25cfc3cf0b79 0x1a024c7c5b5131e) (w 0x29944334ba18b86 0x2e960a0851e9747 0x2e9e25c8a250ae5 0x130c26680f50a2d)))) (q (q (q (w 0x1c7e38f83b09753 0x2e025d5c9750ce1 0xec25c0c1a70376 0xe8443347178e2e) (w 0x2ebe2828684975b 0xc323a2c7550e89 0x2bcc4a7475581c6 0x15d44c2835c9763)) (q (w 0x26161bb81a70282 0x2dca5bccb790ae9 0x2dce4338abf067e 0x19dc5d9c967073d) (w 0x161c2508588976b 0x2ee621a8578976f 0x29a25ddc5c30c41 0x7a42c74a698156))) (q (q (w 0xb560f382d48b1f 0x87210bc1e3042d 0x168c332421d83c6 0x19a62d186688ccb) (w 0x164a335c5a30cd5 0x79c169459383d2 0x9360f2824c85a7 0x86a125c1e50495)) (q (w 0x79c16b421b83c6 0x26be2cf89ae85af 0xb42333c5a30ccd 0x168c33642d183ce) (w 0x17f62d085fc8cdb 0x17ea2eac59f0ba9 0x167c2e945fb8b42 0x2b5e03e8ad68ba7)))))) (q (q (q (q (q (w 0x9122abc5a30aad 0x165c2e0424583ba 0xff61d383fc8b83 0x194232ac59b0ca9) (w 0x77c15f46518b36 0xaee0ef82ba857f 0x11ba2f8c5990be1 0xea4235446f8752)) (q (w 0x11b61d4846c88d7 0xf0a0edc1db040d 0x7842c64207874a 0x16362cb89288787) (w 0x29ba494c0e914e5 0xf1c5464a6f80c6 0xaf60ef82bc94e7 0x294a546c3a716bd))) (q (q (w 0x1ad40014a538766 0xe35880028d6b 0x7ba358c6d703dd 0x1b6c0f746d78db2) (w 0x1b6e36e81ee8db3 0xec20f7c6df03dd 0x1c741d846dd8e32 0x1b2e3c786ca8763)) (q (w 0x1d62363c7810d8d 0x1e1c39146df8f0e 0x1b8e3c386e28e33 0x1b7236bc7890dad) (w 0x1de436c46dd8f12 0x1c6e3bc871a8db3 0xa38ec7690eb5 0x1da436d40038ed2)))) (q (q (q (w 0xec63b483b08db7 0x1c7a391c74b0e79 0x1c24373471f8e96 0x1ad638486b48dcf) (w 0x420f1c1e30021 0x7a400841f583ea 0x7960f2801083d3 0x420f3c1e70021)) (q (w 0x202c00841f383e6 0x1cf642680108e13 0x423a5c8590021 0x1f9c008475990aa) (w 0x1da642e80108eb7 0x423bcc8510021 0x2410140118f3e 0x3600682028013))) (q (q (w 0xf0a007c00f0405 0x164a101c5950756 0x8c44d743c38b3a 0x1e060ca8b308b27) (w 0x294a3c3c1a116a1 0xf0421947898776 0x1e7e37e835c8f1f 0x9a40fb85d30c51)) (q (w 0x202e57987e78efe 0xc923c9c1370f25 0x240f3484d8046 0x5043644851801a) (w 0x72c0e087c5101a 0xdd41cf48558326 0x2176212862690b3 0x12da4d7c741030d))))) (q (q (q (q (w 0x2e0a529c675142e 0x181c43a4b3187fe 0x1b3a5afc87716a3 0x259433b479f8f3e) (w 0x4d45c74bbd8da2 0x2f062f98af2977f 0x20325e1c44b1501 0x1442034bc5830e)) (q (w 0x2a025e4c433178f 0x9a43bf4bcb95aa 0x14825e6c6210c52 0x37435a4bcf8e82) (w 0x1ada5e8c18901c2 0x27b428f4bd3870e 0xe0429e81370d42 0x2f5e32c8ba097ab))) (q (q (w 0x2f660a3804702f1 0x2f6e07e80f703d1 0x1bec3c585d90d41 0x16c432082b306ba) (w 0x2a042258a01179a 0x129c297887707f2 0x4dc43f83810936 0x2eb25eec55f0fd2)) (q (w 0x16243138193050a 0x1d1c43c87130896 0x2f5428f85e90bd6 0x1fa41c0813717ba) (w 0x21fc43b852f0abe 0x2f7636686a0975b 0x2ed25d6cbad1795 0x16fc4338377067e)))) (q (q (q (w 0x112c2c38bcd0326 0x2bfc3e2887d1502 0x2eb426784a10a06 0x21fc43983bf16be) (w 0x21b434888650d12 0x137c5a24bad8d1e 0x2f7e4f083a0976b 0x33a5f0c0b30905)) (q (w 0x5e40be80a705f2 0x7342c340cf8322 0x2f8e2b1845305f3 0x1b3635086cd030d) (w 0xe825f2c3f913e9 0x2c9c1af4be7850a 0x1a44432814106ee 0x19da593c80d0bca))) (q (q (w 0x16fc5f4c3a312ce 0x2fae3138621050a 0x20ba5f6c23f0579 0x2fbe006800f0012) (w 0x2fc62df82050b75 0x11445404bf38782 0x4c42904bf5975a 0x1a84561835e97ef)) (q (w 0x14bc561c5d90bca 0x158c3f48381026e 0x1af42ed835e97f3 0x2fe45ea851f0e8e) (w 0x1fa41c081370a5e 0x21fc43b8bad0ac6 0x2fe634888650d12 0x144c0e28b2710cd)))))))) (q (q (q (q (q (q (q (w 0xee45af887717ca 0x1604344887f175a 0x2fe45fa85870326 0x1d1c1428a06964f) (w 0x1d1e28f85e90c4e 0x50429e8bd51502 0x219c40687e914ca 0x21fc28981c50396)) (q (w 0x7045e24a078326 0x64c28f853d0fd2 0x50409b8b8897f7 0x1c2c4a8873f17f6) (w 0x219c1bb833f073e 0x2c9c50384f90f8a 0x2fd42c085870326 0x2eb41dc887d17f2))) (q (q (w 0x1a44432868910fe 0xb3c07b831e940f 0x61c2ef8bdc964f 0x2e261c081950f02) (w 0xe825eec5c3168d 0x1e840d48867051e 0x4dc5c4880d00ee 0x17ac35087950e26)) (q (w 0x17ac5ea828f8702 0x21ac3f48bdd10f2 0x13dc29785630f8a 0x21cc58985870a16) (w 0x2e2a5c4c87f10ee 0x1e5436a828f030e 0x4dc1c085eb0d42 0x158c5ee87e910f2)))) (q (q (q (w 0x64c43f88730a5e 0x21dc5f2886b1712 0x2fe6159898c9717 0x64c40680d714a1) (w 0x2f7a5fdc7c510d6 0x188431485e9050a 0xa3c43c4bdf8b86 0x1fa41bb853d17be)) (q (w 0x1f145fd81c110ce 0x2e2c2c084cf0a16 0x2f9443584330782 0x64c43f887707f2) (w 0x17ac5ea428f9712 0x158c5ee87e910f2 0x2e2e43f887710e6 0x2f545ef85eb10f1))) (q (q (w 0xaf22f5c3770a7a 0x119c19783370676 0xd74290839f047e 0x1bf451d870b06be) (w 0x203436789510282 0x17ac3f481c110aa 0x21ac3e2886706ee 0x2e2c2c08b870a16)) (q (w 0x2fd45c48193051e 0x1a4443f8865140e 0x21dc31588710d12 0x20ba147cbad16be) (w 0x21b2233c0fb0206 0x1f12147c28f0d1e 0x13322f5c80d0d92 0x14045eb487987a2))))) (q (q (q (q (w 0x2e264f6851c940f 0x1472529c0d914a5 0x2e2434f4b8b8e82 0x174a5c4c381026e) (w 0x2bcc5e685ff03ee 0x21cc1df855d0896 0x177434d4bad9502 0x1776513851b0c5e)) (q (w 0x1dec3be873f0ed6 0x1cfc28e4bf58c8a 0x219c406825d026a 0x137c26d87c5038a) (w 0x2f342df8bf50ce2 0x119443b844b0b12 0x20b4434887110d6 0x157c3f484a10a5e))) (q (q (w 0x21f4322854b10da 0x157443f828f10f6 0x2dfc5408873077e 0xefc24d84a1175a) (w 0x2f1c5c1425d90e6 0x2a045d08b5e89b7 0xefc25084a704ba 0x18b428e425d90e6)) (q (w 0xe7a5d6c69f0f26 0x18b434f4bf592a6 0x2ff639883a297f7 0x1a7a5ffc2b916d1) (w 0x191429e838913c6 0x12da600c1af13c7 0x8c0f14c0381b2 0x2676159899c980b)))) (q (q (q (w 0x19d2529c33514a5 0x191429e83890d72 0x35c0ce89728d73 0x35c25b4c0789be) (w 0x302e50a880d1813 0x96c2f8871f0ec9 0x30363b085c084b7 0x14f454f46d78dae)) (q (w 0x16ac3174a9f9672 0x3046028882e981f 0x1b22609c0390255 0x1c2c5a24c15833a) (w 0x305e368895112ca 0x2e225e5c25d1795 0x2f0c2c34b898a7a 0x564417425d84ba))) (q (q (w 0x7046054c1982ba 0x1ae433a87e90ef6 0x1ae619f84650c8a 0x1cfc1af85e50a41) (w 0x4dc1cf870b0df6 0x305c42a87e906ea 0x1a3443b88651502 0x219c19f86b910fe)) (q (w 0x281235cc19308ca 0x1914433833f06ee 0x1a4c345886510fe 0x64c2bf86b910da) (w 0x140c43587c504ba 0xefc5e584cf09de 0xa3c43d887d10e6 0x5fc098818484bb)))))) (q (q (q (q (q (w 0xc9c32186848d73 0x14f409b8bac90ab 0xefc2808bca975b 0x147212ec25d10e6) (w 0x1d0a5e5c1350a7a 0x2d7428d476f8ede 0x302e2df862096bb 0x146c3a189650ce2)) (q (w 0x2fba20bc3f9082e 0x6cc4fe4bef90e6 0x11b638b846c9837 0x219a60ec22b0b81) (w 0x3bc2634c1f873e 0x159c2b483be9843 0x30961fc851a9847 0x132c26180b3090d))) (q (q (w 0x30a62e285b4984f 0x16fc5684c2b8792 0x147a616c6710d36 0x2e8a617c135135e) (w 0x3d410b4ba3837a 0x30ce10186309863 0x30d61f483e50c41 0x30de31383ed0c45)) (q (w 0x30763388c1d0ce9 0xb741828b770575 0x1b743b08c1c9873 0x18bc2c585b48ec3) (w 0x18bc052846a9877 0x40c43c4c3d8c62 0x2dde5bb869c90f3 0x1a7c61fc9cb0ae9)))) (q (q (q (w 0xe7c4ec85749883 0x1c5e38b8c3c9887 0x16da61ecb710f89 0x306a622c5bd07d2) (w 0x10d43104c1b86ea 0x31261e884ca988f 0x20ba625c9d50309 0x161a626c0f301d2)) (q (w 0x16d443a4c4f961e 0x314e06b84b898a3 0x315662784ef0b09 0xf261da83c9184d) (w 0x315e1d985c51799 0x30b651389651859 0xe8435082850f2d 0x1d5c3a78713144e))) (q (q (w 0x1e5e5ef84350aee 0x2f7e2ac8555077d 0x1b9636c86e50489 0x1e5a62cc0ff1891) (w 0x1d4c2bb47978b86 0x316e2a383810ea7 0x16dc2da802b042d 0xc8c17582d498bb)) (q (w 0x3f410a8c5f864a 0x318e2e683be98c3 0x13c627d84f1077d 0xefa632c5c90b69) (w 0x19aa633c50d0a0a 0xd24341831f05e2 0x35c07187c510c6 0x129c5824c6981a6))))) (q (q (q (q (w 0x2532635c5c31742 0x2c124a6c4a1083e 0x2c12636c3b50b9a 0x21541cf4b058b92) (w 0xe7a42ac3770d3e 0xc9c4338c6f86ee 0x31ce1bb83a098e3 0xd0c3414c7590ce)) (q (w 0xb2c1924c778cbe 0x31ee1a1868498f3 0x97263ec3470d0d 0x2fba63fc3b50772) (w 0x27f2640c393072a 0xd0c5f74c8386ee 0x321e0a0880c990b 0x31ea644cc810d55))) (q (q (w 0x2e5c62e4c7b8cb6 0x32361bb87969917 0x15e2647c3eb18ad 0x3540c24c9193b2) (w 0x32564eb85789927 0x2b4264bc3490d09 0x1e2c2b9869b086a 0x30f264cc5350e9a)) (q (w 0x1e3a61ecbef0696 0xe045d6478f87f2 0x12cc3c7851a975b 0x219a3c7ca150e7e) (w 0x170c43a4b819702 0x326e43b86071502 0x16d264ec14515ad 0x17dc61e4c9f8796)))) (q (q (q (w 0x1a0c3108bcd045e 0x15d42b98643086a 0x283c50a87511932 0x30f643f84650966) (w 0xee460c8c691019 0x2d1c5e6841b0a5a 0x17aa64cc8730c42 0xefc0988c190a0a)) (q (w 0x2534221842b0a5a 0x12cc25c84611932 0x1d5c3a686d5142a 0x323c26788730aea) (w 0x21b45c083cf0782 0x133c2db83c1187a 0x16d464f886b10f6 0x21dc30388750786))) (q (q (w 0x17ae4378c9b1502 0x306621983e71705 0x2a02519ca331501 0x13c464d8a330886) (w 0x319a519c5eb10e6 0x2dc431087c50be6 0x1e3c3a685751502 0x30f664d84cf10e6)) (q (w 0x21dc1e1860718a1 0x1d3450a84b30782 0x326c61e84350ae6 0x21bc519886b08ca) (w 0x28ce2f584cf10f6 0x21b25e2cad71789 0x17ae2f58a330d16 0x2a3439283af040d))))))) (q (q (q (q (q (q (w 0x6402180a10d6a 0x12dc259851b0a3a 0x286110898a8087 0x11d428e8ad7190d) (w 0x8426543af88c2 0x19741574725879a 0x327c43a42af876a 0x21dc1e18c9b0c0e)) (q (w 0x1cc036882e9317 0x2a3632e83be9467 0x12ca61ec2a50c4d 0x219c26c81b90e6a) (w 0x322c1e083490f8a 0x181c34388750b6a 0x119443b83c31936 0x21ec437898b10d6))) (q (q (w 0x13646014c518bd6 0x322c1348c849807 0x326c31086290d0e 0x322a642cb971502) (w 0x2192643c6870692 0x2d8c3498867191a 0x2a04642844f0f42 0x21bc1e1868b10fe)) (q (w 0x2d7c628886d0bd6 0x27d43928c108bd7 0x31460728ad69823 0x12dc2598019040d) (w 0x304405984ca8033 0x10a608cb7f0796 0x30b43a8404388ca 0x32162ba8c2d8e9e)))) (q (q (q (w 0x322e1da83c5184d 0x13a42658c4d0f89 0x184c1d14ca1899e 0x2b7c3184ca38cee) (w 0x272e4e5869e95bf 0x25944c6c98d0ced 0x118405c851b0e86 0x85c1dc84671752)) (q (w 0x1440118407105e 0x27d45f284cf07e2 0x16fc2f5887d1822 0x327c1e585bd0462) (w 0x2d52233c86d0786 0x1a3443283af16e6 0x19c433b864510fe 0x1d343a8873f12ca))) (q (q (w 0x21ec43e886f0ae6 0xefc21a886d0b7e 0x17ac1e5898f0886 0xf0c64f846707da) (w 0x1461843af90e6 0x13a465084cb0f8a 0x3ec5aa4467899e 0xefc417821708e2)) (q (w 0xfc41ff84050046 0x8c44398c1113ea 0x1914345887e8e87 0x15cc3a889650ce2) (w 0x119c1d78743086a 0x327c2de85bf0462 0x17ac43e886f0796 0x15d21d7c3c310f6))))) (q (q (q (q (w 0x1e3c3a68b739702 0x30c6436846517cb 0x8c159898d042d 0x16d431a82310b7e) (w 0xf0406985e10b7a 0x259425984b70a36 0x1d4450a873f0ed6 0x30c421a85730e9a)) (q (w 0x263643b886d08ca 0x21fc3228c2d16e5 0x21ac4c68a810d16 0x2ea5b9c87b0786) (w 0x30e45d34c318186 0x18c41e086ed08d2 0xdec2da86b10c5e 0x16fc11585ef0bae))) (q (q (w 0x19c434d869f0cea 0x1a2c432887f0c8a 0x259441688710d26 0x1d3c3a8876b144e) (w 0x2dcc21a85730e9a 0xebc4358a85131a 0xf0c2f5887d10de 0x15d2115c87b10ee)) (q (w 0x8ac5a8437b92ea 0xed42b6422b90ee 0xa4c14b86b6875f 0xa5e316830c8527) (w 0x1e3a234c0e30311 0xf0461d456d88ca 0xb6c15e45eb8966 0x20b6011821685b7)))) (q (q (q (w 0x263638f87750ca1 0x26325b9cbf10ced 0x131a249c2e90926 0x1a6a4c6c47f01f6) (w 0x1882249c6a10926 0x170c4fa8ba78836 0x268c4064bf18886 0x219a61dc07d1873)) (q (w 0x1a44432886f191a 0x21bc115887f1702 0x110c5604ca19502 0x32866508b5e9583) (w 0xefc22485cd1799 0x2bbe2248aee994b 0x1d5a650cca110f9 0x8cc314496192c2))) (q (q (w 0x8ac3448ca0994f 0x20bc01185bc9943 0x31345aa847f0c76 0x145c5a883cb1362) (w 0x19bc54083b30772 0x26c611588771942 0x2d7c626cbc713e9 0x26c6115868f1362)) (q (w 0x218c19a8b73061d 0x34c4af880d0202 0x21b45af83cb16aa 0x2dc4348868f10ca) (w 0x11cc36a86f912ca 0xefc3ab87510f8a 0x110c224857312de 0x21bc43989b1086a)))))) (q (q (q (q (q (w 0x133c6508a810456 0xecc1dc850e9363 0x257c628880c96e3 0xc8c55f4b7381a6) (w 0x19dc1938b731953 0x1d5c3a886d512ca 0x16c0bc4cab8aea 0xb144178bef009a)) (q (w 0x32740c84cad859e 0x32b443180e3101a 0x1e4c25c87e901a6 0x327615986fb142a) (w 0x1fa46568bd9163d 0x20bc39c86bd0f26 0xf0406980b10972 0xc9c65482b3079e))) (q (q (w 0x64c64e877b0cee 0x16c42c986411956 0x171c5e483c1079e 0x21fc3378bcd0b7e) (w 0x1a3c436869110ca 0x20344c28866963f 0x1e4c09287e9037a 0xc7c10a82b30072)) (q (w 0x171c33b83270646 0x31c418f49858b7e 0x21944c285b50c7a 0x18f6347886d0d22) (w 0x147c3f485d918b5 0x64456b8131028a 0x26145d18c1e930b 0x218c4ca880d157e)))) (q (q (q (w 0x323c43f8b730c7a 0x1a3c436869110ca 0x1b54389844f10ee 0x1d3439f87570d7a) (w 0x10d42b9875112ca 0x1e845b1842f099e 0x12642528b1f089e 0x143c28a84a30942)) (q (w 0x8ac4378b5f191e 0x2dc443584cf1502 0x18f6650866f1362 0x261635085e90c49) (w 0xddc35085db06b5 0x30442398ac09363 0x2f2258fc87316fe 0x2c7c5af4b73878a))) (q (q (w 0x1f9e20d87e6963f 0x106c313828518e9 0x2a4c4064ba38866 0x1fa406c89950f8a) (w 0xb3c05a879310c6 0x21b434888650566 0x31ca3c9c0d30d1e 0x219c4da8bd9850a)) (q (w 0x20bc3c986410b62 0x2e8c1e083cf0972 0x21b434888651876 0x26c443347938d1e) (w 0x2f242d886410566 0x289c3218793179a 0x1c4c36a86bd142a 0x1d5c3a6874f185a))))) (q (q (q (q (w 0x219443f88770aea 0x21ac5c0868f0d22 0x2f923c9c66f150a 0x1a3c436879308c2) (w 0x1e4e3378a8510d6 0x2bca5d1cba71799 0x1e4c5a847e78fce 0x3b418f479390ee)) (q (w 0xc9c19f8abf0f8a 0xddc4d8839f0566 0x1c4c4d1880d10ce 0x21dc3ab86bd0daa) (w 0x15cc3a78a2710fe 0x19bc5428793086a 0x1a3c436869110ca 0x1e4c22787a116c6))) (q (q (w 0xfa45e64793963e 0x11241d9868f1792 0x21bc31e8792963f 0x1a246508a810456) (w 0x1cfc021422b8456 0x10e2ba874d142a 0xaea31ec9af0a39 0xacc31a47938dde)) (q (w 0x2d8e36a8188935f 0x327a5d3c4d70af1 0x10c42964be58b86 0x25da616c4cd183f) (w 0x16fc3a18671086a 0x21d41e58c9f0b7a 0x262c43e86450c0e 0x14d443683c310ee)))) (q (q (q (w 0x21ec437822b10fe 0x16f42e384668e87 0x2d44233c3cb193e 0x21ac3a1898b10fa) (w 0x21bc1e18a8110ee 0x25de2578a508e87 0x31a43e28505190d 0x16d41e0897701ae)) (q (w 0x60c3038c9b10ea 0x25da4c5c3c310ee 0x25c43b0867107b6 0x18340c1886910e2) (w 0xb0c02f839892ef 0x2fc05d817902f6 0x14a42958a330392 0x1a4c2de843316b2))) (q (q (w 0x164c63883229877 0x275c2bc84351876 0x19c43c287830e26 0x151c3f4852f0b7e) (w 0x14d4436869310ca 0x21f4437822b10fe 0x18c42eb8b769877 0x19d4193831f0566)) (q (w 0x1d443b58a2712ca 0x34c322874d0e9e 0x4ac049803896ef 0x17dc5f783410196) (w 0x2f34310862916e2 0x8345bb8579086a 0x16d42db83c7079e 0x35c43187c51876))))))))) (q (q (q (q (q (q (q (q (w 0x21d44bb80d301c6 0x262c43e86450c0e 0x151c3f485430a7e 0x21dc34988650306) (w 0x14d443683c31502 0x12bc43f886f0456 0x21d2049c87b0e86 0x1f143038c9b190e)) (q (w 0x24c2678a8509b2 0x21dc1e18743095e 0x119c43e409390de 0xf7c3b0446797ca) (w 0x1d343bd85790ce2 0x3e423e8c2c8e87 0xae4504476195ae 0x52c3b0497786ee))) (q (q (w 0x11842178c988ec3 0xf042e184b90966 0x8b4154498b879e 0x188431485f716ef) (w 0x1d442bc8435179a 0x16d42db898b141e 0x1dc54083c30b86 0x24c406876110d6)) (q (w 0x21b429785470fd2 0x21bc43f822b0a6a 0x30ee2308c1e9317 0x19c42df85eb0b6a) (w 0x145433384ac8bd7 0x64405d81bd0586 0x85c1df80f7018e 0x8c29483ff15ae)))) (q (q (q (w 0x16d42de84330b8e 0x315c1e1814b10e6 0xf0461d84b2895b 0x275c2bc8435095a) (w 0x28543b585eb0f06 0x262c43e86450e86 0xf0c43488710b4a 0x21ac0a58a810c1a)) (q (w 0x1fa4049880d0ec2 0x21ec436852f0a8e 0x8ac29a853f0a86 0x21dc5a8886f10fe) (w 0x6f46288190895b 0x21ac25684d90f8a 0x20340a5852f0ec2 0x1fa429a886d0126))) (q (q (w 0x21bc115887f0a8e 0x12b610a8b9e8127 0x85428ac3cf0b75 0x21b434780928a53) (w 0x8ac437887f0a6a 0x17ae03b8c388127 0x2d543b0c499090d 0x3044028882f0042)) (q (w 0x2cc5bf482f93ea 0x16ea4c5c3cb0996 0x2b45d44c11845a 0x8c1dc817f042e) (w 0x27d4626882f083a 0xf0c2da85bd0462 0x128c5bf4c398796 0x18641df86ab093a))))) (q (q (q (q (w 0x8c46408c390886 0x16f42da8be51856 0x14bc4398a810786 0x21b429b87e90126) (w 0x21ac1e5886f0456 0x2dc0578b549873 0x1d5c36a8bc49877 0x30ec41784350af2)) (q (w 0x21ac4378c390262 0xc5c342482f96be 0x263c1188027042e 0x119c61384cb093a) (w 0x2dfc1e485bd0b6a 0x2d4426788730796 0x21ac41788770786 0xfc44c7446790de))) (q (q (w 0x2eac2bc482f8b6a 0x28a438c80189757 0x2fbc63b8216978b 0x18a4310822d04d2) (w 0x283c3a88579086a 0x16dc1e083cf0966 0x5fa5f7c5c30b6a 0x1d0c17e873f17ee)) (q (w 0x320435586430cd2 0xee42f983f9083a 0x16d45e484330b8e 0xf0c436886910e2) (w 0x2fde43e860d0b4a 0x188435585c71901 0x19c063817e9873 0x203456b807d028a)))) (q (q (q (w 0x17cc35383bf1346 0x190c2f58c390bea 0x1ce450a86d50e86 0x2fdc1e083c70966) (w 0x21c4439868d10ca 0x14dc3f4852f10d2 0x2a045f7887d0c1a 0x8ac29985310b4a)) (q (w 0x21ec43684650786 0x17ae437809308ce 0x16d410686191911 0x19c43218abf0b7a) (w 0x2f141e083db0cee 0x1d4450a89650966 0x21c421a85790e9a 0x2fbc43e85a510d2))) (q (q (w 0x24c2978a810bd6 0x14dc3f485310a66 0x119c232886f0456 0x2d441e1886d10f6) (w 0xd34343422b90ee 0x170c54045eb8b96 0x1f145af83c3190e 0x8ac2678a8509b2)) (q (w 0x1a2c4378467095e 0xf1c632422b8126 0x1d0e116821688cf 0x24e04986890455) (w 0x8ae2e583470d05 0x19ca438c41b13e9 0x24a174c39f05d2 0x12da049c86f1702)))))) (q (q (q (q (q (w 0x1194259486f88ca 0x1194348887a950b 0x21943678a3b0a36 0x203406b8b250312) (w 0xfe44068b6510d6 0x1f14436843300ee 0x2bd4297855107ce 0x2f8c2c3825d167e)) (q (w 0x21cc63f85d10b12 0x281255fc093039a 0xf045424a058c8a 0x326c3104b658866) (w 0x35c23289729703 0x2fac4388874978b 0xcfc43b8a810c0e 0x21ac27b8af510fa))) (q (q (w 0x24c63f85d1178a 0x2f2243ac4cf10e6 0x2fde1d98bef87ce 0x21b443a887b051e) (w 0x21cc0498c7f0ba2 0xf0452848758f8a 0xffc435843301ae 0x133c4398aff09ee)) (q (w 0x1a4c4324a51901a 0x21f419f8a0506ee 0x64c2c084cf14a2 0x72c3e288670382) (w 0x21cc63f85d10b0e 0x2944347887a94a3 0x72c433880d10ea 0x16042c381930382)))) (q (q (q (w 0x21cc0498c7f0ba2 0x3dc0c8487590fe 0xf9c2a88bc894a3 0x21d42b1825d0b12) (w 0x21cc0498c7f0ba2 0x146c51e84ba9873 0x8424384c498a3 0x13161e28a4b000e)) (q (w 0x253c1fc83c11401 0x283c582851b0976 0x1b3c368887d1476 0x35c2328189180e) (w 0x174431584c510d6 0x1e84439809318fe 0x292a262c80d10da 0x21921e2c3c50e4a))) (q (q (w 0x10cc1fc8b250d22 0x21cc0498c7f0ba2 0x20343e280d710f6 0xf1c58f894e8f43) (w 0x21ec1e2886b0f42 0x7040e587c5098a 0x21b461c81930afa 0x14bc2b1855104ba)) (q (w 0x24c63f85d110ea 0x263a1e2cabf10e6 0x2ec2262c3b30786 0x31fc2e884f70796) (w 0x2a023d0c8730126 0x2b5c58d8b1517ba 0x2eb45e58865101a 0x1ce439986bd1476))))) (q (q (q (q (w 0x11943c78a850f16 0xf043d0886b1706 0xecc3c48419084a 0x16242c384cf0ade) (w 0x21cc0498c7f0ba2 0x1fa443f886d0a7a 0xf2c2624789878a 0x2d52262c873129e)) (q (w 0x118404b8b59031a 0xf0c20b86270b7a 0x105e219841b0fce 0x131420b83cb16bd) (w 0x13d457a887d0c8a 0x24c63f85d109ee 0x21b429e862b10e6 0x1e241e287e910fe))) (q (q (w 0x189c5404417899e 0xe8435082850bd2 0x219c385878b14ca 0x105c43584650f1e) (w 0x24c63f85d1099e 0x21fc436853d10e6 0x1e240c983c50fd2 0x10644fa894e882f)) (q (w 0x105c2c083c50ade 0x24c4398c7f0ba2 0x188464d8af2898b 0x2e441d989f5098a) (w 0x16041e2856f0832 0x21cc63f85d1082e 0x27a41af44c58126 0x21f414289e28f1f)))) (q (q (q (w 0x219c5408c6b0c4e 0x2e4420c84c51706 0x105c2c0856f0766 0x174443687890326) (w 0x1fa4439809318fe 0x105e43f862b078a 0x2bd41ff89f516bd 0x21cc0498c7f0ba2)) (q (w 0x9741f88bcc898b 0x1e264398c7f0ba2 0x16dc2fb809716ed 0x161c2e186210c52) (w 0x121429647a18a9a 0x73c044800b009a 0xf0c3d08513038a 0xffc598858716f6))) (q (q (w 0x2a043c483b30a9a 0x24c63f85d1098a 0x131620b862b10e6 0x2a0443b8c5716a1) (w 0x13142c0854d04ba 0x24c63f85d1082e 0x2fbc2c0441790e6 0x21cc63f85d10ade)) (q (w 0x21ec14783b3078a 0x21ec3478093082e 0x17cc5c0428f882e 0x21cc63f85d115fe) (w 0x2faa1e2c093051e 0x13e43e28867067e 0x21cc63f85d1099e 0x19a435544178326))))))) (q (q (q (q (q (q (w 0x73c15481fd04ca 0x188411a84170a26 0x27ec2f985870c4e 0x21cc63f85d104ba) (w 0xf1443e8093051e 0x31fc2e88a8117ee 0x2d4212ec8730126 0x158443b8bc9078e)) (q (w 0x174412e858113f6 0x24c147887318fe 0xa3c345828f0d12 0x97632f86848127) (w 0x16242c3850713f5 0xf1606a8b36851f 0x105e1df84250c41 0x2bfa262c5c30b69))) (q (q (w 0x19e4310456f8882 0x1e865c58b8e8f13 0x1a0c3f3c4a30cd5 0x21962a38c408fd3) (w 0x21b62a381b11881 0x78a20ec41d00cd 0x132a439c0270166 0x14d46414875879a)) (q (w 0x104c24a82e490ef 0x5c40b7822704ae 0x95e0a2883282df 0x2de2172c4f90995) (w 0x151c4fe44138a8e 0xcfc44c44958712 0x14d44ed8c7290f7 0x21fe1c4889a90fb)))) (q (q (q (w 0x31ca12bc14704ad 0x6d444149db93c2 0x1fac0d7888293c3 0x2996300889293d3) (w 0x2afe274833f1885 0x1ad256bc6091125 0xe7a582c139027a 0x1a7a58fc3390706)) (q (w 0xb9e1c1839f05ce 0x2d4614382890d61 0x2af61bb8abd18e5 0x2d7e2b1855f077d) (w 0x14dc60d4b778b02 0xdc419b839e96f3 0x224c30388909703 0x3c00688329723))) (q (q (w 0x21fc3f54bad911e 0x2ec62b1856110ff 0xf0a60dc6450c5d 0x9fc3a14c398d12) (w 0x1a3c5e447438046 0xecc2da83c31883 0x22441f583e707e2 0x3196303889298b7)) (q (w 0x1d0c2dd4c5b98b6 0x224430088950c52 0x21b2634c8930c0e 0x9b40bf87eb0702) (w 0x1dfc440864504de 0x1a2c349852b1136 0xefc5e484a1094a 0x16f43a186270836))))) (q (q (q (q (w 0x10cc62d84cf111e 0x182443180790f46 0x225463485c31132 0x224c30388910c02) (w 0x21b644583c3112e 0x1dfc05d81fd05a1 0x1a2c349852b0216 0x2cfc57a84a50932)) (q (w 0x189c20d83bf1792 0xf0c43685bd0e86 0x180444a8c5b111e 0x20cc4e986071122) (w 0x1443048863010a 0x3102085c8930866 0x2fb455e452b8772 0x189c1428beb067a))) (q (q (w 0x22040a08b2b0346 0xb6434486911136 0x189c14e8bad1106 0xefc1ff841b1112) (w 0x2264085862b0a56 0x27463485c30b8e 0x1e440788330f46 0x10cc02889d3010a)) (q (w 0x316c267888d111e 0x180444a860910c6 0x42e44986071122 0x14ae32285351909) (w 0x2eb2436c53716b5 0x6e44414bed8012 0x31a629a80429883 0x31c63e38b3f1115)))) (q (q (q (w 0x2c862328b2112bd 0x1a3463ac9a31101 0x6942bc87570daa 0x222c267844f0f46) (w 0x224c30088950896 0x19c263fc10b086a 0x16fc2e188990c8a 0x225444b83c30b6a)) (q (w 0x224c30388910c02 0x32043488c749903 0x320e2f2836098eb 0x259463f8c751135) (w 0x15e43ab86d50ea2 0x113c3d181a5086a 0x180444a844b1116 0x31d626788930216))) (q (q (w 0x31d463fc9d3101d 0x274a63ac8930c12 0x226a4e9c8930c12 0x25943478c810d16) (w 0x203c0d285790ea2 0x133c22787a313a6 0x222421a844b1116 0x224c300889518ea)) (q (w 0x299444a410b8216 0x299624c848293a7 0x31d603f8ad710c5 0x28fe5428465147d) (w 0x1f1a640ca2512f5 0x2bd459f888718a6 0x42c1e084cf111e 0x1a8458083a098a7)))))) (q (q (q (q (q (w 0x1fac0e587c69603 0x61c0c4813301ae 0x176c34e4c858326 0xe04322835f190f) (w 0x53c28587eb1132 0x35c29687c70262 0x283c25984b908c2 0x1b3c36886fd144e)) (q (w 0xf042678587190a 0xf3c41983cb110e 0x31d408586071122 0x1a2c44d868f112e) (w 0x21c40786931102 0x2254225860910c6 0x2b9a642c8930c02 0x10c46424ae78942))) (q (q (w 0x42c62d888f15ce 0x3226218810a990b 0x16da4e5c6451395 0x170c4da8c998e86) (w 0x316c44783bf0a1e 0x32141e58601112a 0x181c448868f0786 0x1c0a64dc10b1126)) (q (w 0x319c3a78899144e 0x151c1c087c70aea 0x203c3f587870336 0x14b40988159029e) (w 0x220464d83b90932 0x1a2c34988971136 0x133c4478c890d1e 0x20cc1e588870782)))) (q (q (q (w 0x224c3038891079e 0x32144458c750216 0x154c5ee850e8f0f 0x32143c384a1129a) (w 0x180444a8c5b111e 0x224c30388910796 0x2ec455a45538216 0x65c0c3888312a2)) (q (w 0x1fac3d18285026a 0x143c2b180790c4e 0x1094043880f1776 0x223c250894d077e) (w 0x2254304886318b6 0x181c44883cb0c02 0x154c444810b1126 0x190c16486408f0f))) (q (q (w 0x12cc338889708c2 0x1c3c50a8965150a 0x1a344404ab58e16 0xe841c483751136) (w 0xa1414e8bad156a 0x189c2df85c70b62 0x1b3255ac3c10c42 0x17cc44d83890a7a)) (q (w 0x1fac09a8ab50bd2 0x64c0e5880f1106 0x2dc42898c4f038a 0x316c267888f0772) (w 0x180444a860910c6 0xf3c41983cb110e 0x42c44986071122 0x1e1c2a9888918ea))))) (q (q (q (q (w 0x1dec5da46cd9132 0x1ce450a87c70e26 0x22544478c53167e 0x22441e588870c02) (w 0x21c407810b0c0e 0x2ad6449860910c6 0x17d4346824d0505 0x226a5d8c5351136)) (q (w 0x2c0444b8bb58d12 0x1d3c50a8a27150a 0x16cc5d885750e9a 0x133c1d082850c52) (w 0x18244318c750782 0xf2c4438601112a 0x42c44986071122 0x2ed2580c5531112))) (q (q (w 0x2a142ba88970a6a 0x1c2c3888a1513ae 0xe845808ab0976b 0x133c55a888b176a) (w 0x221c30088950782 0x224c30388910796 0x2ac62a988890216 0xacc44d89b11101)) (q (w 0x225c32086890d22 0x1af450a8a27150a 0x15d43ab874d0e9e 0x18a42d985b11762) (w 0x218c63a83c1099e 0x221c30088950c12 0x224c30388910796 0x128c2a988890216)))) (q (q (q (w 0xf0c64c45b18932 0xa7430d877f0d12 0x223c62d83bf0b62 0x225430388911106) (w 0x224c30488630c02 0x14ac16488968b63 0xc9c44d8bad05fe 0x2fac35585c7053a)) (q (w 0xdbc2d886210c4e 0x133c55a8ab11116 0x154c44483cf1066 0xefc25184a50f0e) (w 0x2244441888f18b6 0x218c30088950c0e 0x42c63a88930c12 0x67c0d38c708593))) (q (q (w 0x21c40788830592 0x1824431888f0d9a 0x42a164c8991126 0x6ec2d8452b885e) (w 0x223c2f98aff1116 0xa8c3d188831776 0x181c44885c30c52 0x1824431852b0592)) (q (w 0x16c64498601112a 0x22043f5814d02fd 0x32341b783890182 0x15c429a87970a22) (w 0x31d441983cb18b6 0x2eb43c385531112 0xa7408583cf0542 0x68c21483b91136)))))))) (q (q (q (q (q (q (q (w 0x16c45e68087101e 0x220c15187a31776 0x181c44885c30c52 0x1824431852b0592) (w 0x154e4498601112a 0x1f1c2d8c0d7149d 0x68c2a9888b0a16 0x220c3d18087101e)) (q (w 0xb242e186290546 0x22441e588870a56 0x18043038863112a 0xf0426788930c12) (w 0x82c2db410b8216 0x14ae1bb8a048593 0x12645f04553867e 0x1e1e4f3851a8d9b))) (q (q (w 0x161a431c88f17d9 0x2f8c59f49b1889a 0x3140a6817a93cf 0x5f40548180949f) (w 0x2ad6118821a9563 0x2c06039806d1065 0x189a5d6c20b0505 0x9ac0334bb184ca)) (q (w 0x2a3a5dac17902f6 0x4d40c34a8f826e 0x18bc550830e97c3 0x1a043438643064e) (w 0x130c43984ca97db 0x16fc1028ab898a7 0x29d255cc5b50b7a 0xe8a62dc1f7053a)))) (q (q (q (w 0x2c40f34a0b9416 0x28de07c8a3698e3 0x282a63ac2110645 0x8c410b4a0b865e) (w 0xe82642c5b50b7a 0x132a644c375035e 0x32661e68af90932 0xa2c485844f0f5d)) (q (w 0x5743784c9b851a 0x28d651a835c8de3 0x1f0a64ec0f90321 0x16f207cc7cf01f2) (w 0xf2c6424ca18796 0x18ce15c86329953 0xc2a655ca7b1249 0x327c48a4cad8572))) (q (q (w 0x2aa2657c59d0b3e 0x16ea2cac3ab0b2a 0xfa42654aa98796 0x8c5cf4cb187e2) (w 0xecc4db8b729967 0x32d61458c72936f 0x32de002800b0211 0x1a724c1c4df1305)) (q (w 0xf0c2de4aa5954a 0x32ee2e185b69973 0x27ea65ec55f0ba1 0x10642034cbf878e) (w 0x330e1f483d29983 0x1882662c3e707a5 0x38c25b4cc78b9a 0x204c0d287a69993))))) (q (q (q (q (w 0x180c48a4ccb917a 0x2d865b08c02999b 0x2002601c1490321 0x333e45788250266) (w 0x1a0a668c5470ae9 0x38c59b4cd38466 0x34004874a99ab 0x2441b4cd79242)) (q (w 0xa0a66cc8a9001a 0x3400481e503c6 0xa0c0268c0499b7 0x33762328b5a980b) (w 0xb4a66cc00f19b1 0x336a66fc36d0d22 0x126c2434cdb801e 0x3438445258a4a))) (q (q (w 0x207c007881f0012 0x2a96552867299c3 0x24671c00f1075 0x339646082470492) (w 0x2304004800d19c5 0x339e040883a99c7 0x188c31484210efd 0x339e03d8ce699d3)) (q (w 0x20ea1bdc37b0ce9 0xd42675c15702b6 0xc4e11782eb0626 0x33b6119822f0505) (w 0x120a677c3c10b79 0x17d462d4cf18936 0x14d429b880699e7 0x56c0ab884699eb)))) (q (q (q (w 0x13a43df4cf7914a 0x32c42e94cf9900a 0x33ee58786289963 0x33f645285370fd9) (w 0x327267fc1451939 0x1ec0084c9d82ae 0xdea680c08100ea 0x4045184d038c8a)) (q (w 0x83e10783249a0b 0x327a683c53516b5 0xefa684c98b0cfe 0x151c4814d0b88ea) (w 0x337a67accf50fea 0x21ba66fc36d0162 0x109c03347358e6a 0x2a2e67a8a8a9a1b))) (q (q (w 0x343e34883c30b6d 0x34462298459077d 0x3382689c02118e1 0x208268ac2a1053a) (w 0x182430380930422 0x346611986229a2f 0x33b468dc04f0499 0xd40934d1d83ee)) (q (w 0xed45878c569a3f 0x348e2e186229a43 0x15d2692c6071041 0x1f0440981b912c2) (w 0x1a0c2678c67064e 0x14bc32f881f0d02 0x1a1c3548d1892c3 0x329a68cc5cf163a)))))) (q (q (q (q (q (w 0x207c4a68d278b9e 0x1a0c35486209a53 0x207c68c894d1a52 0x181c41146a98b9e) (w 0x34a6304880c9a33 0xf0c11785b71a49 0x195c2e786871046 0x346668c88209a4b)) (q (w 0x34966928d2b9742 0x3494670865f1a55 0x34ae2e18d189a4b 0x206c314828512c1) (w 0x207c4a685f315fe 0x258640f894d0c42 0x34944b086a919c1 0x1a8c66946a99a56))) (q (q (w 0x208a4b0c6210c52 0x20364068cd38c12 0x34746944d2d9a2a 0xefc32e88230d06) (w 0x207c69686230be6 0x1a34670896107d6 0x1a0a4b0cd2b1a4a 0x34a632f86ab05e6)) (q (w 0x119406c82b916c1 0x209c40c880f064e 0x1a243458c770d06 0x1f0440d865f1022) (w 0x13c46338aff102e 0x1aa44b08d290be6 0x207c3468d251a56 0x258622d83be8d53)))) (q (q (q (w 0xc8c03f808518e1 0xfc42ea4b61863a 0x34ae33f82391a4b 0x16da696c5351031) (w 0x137c5294d2f8b96 0xf4c20c8bc894a7 0xe543554d319706 0x27ec56a4d339846)) (q (w 0x34de2328c509a6b 0x1f4a69cc3ed0ba9 0x243a69dc4d709be 0x34ee69d87df09b2) (w 0x34f647184e90f9d 0x34fe0ac815d03c5 0x34ee69d8d3d11e1 0x14b269ec2f10639))) (q (q (w 0x1f62201c54d0806 0x24326a0c90909b2 0xa0a6a1c7dd09b2 0x2c416a4d45809e) (w 0x19a6a3c323063a 0x2cfc4ee4d498852 0x173c6744d4b8766 0x324e0ca8c929a9b)) (q (w 0x206a393c6e70e4d 0x269e4d3879d0376 0x4ba6a7caf50b11 0x3546633834b0196) (w 0x20ca6a9c4f515cd 0x14426aac0e501d6 0x1b326abc3b30772 0x2dc29246cd897a))))) (q (q (q (q (w 0x12e025841c8a4b 0x28ca20ec5a10bfd 0x269c66545ff80f2 0x28ce0768d54934f) (w 0x2142527c38f149d 0x11246634851801e 0x332e0ff8cf2998f 0x31b2107c103041d)) (q (w 0xfac5fb4c6d876e 0x7860f0859497ef 0xaba236c3a908d9 0x1c63042af877a) (w 0x12560d98494877b 0x35322cac1ff1a65 0x8046a84c6183ee 0x2d260ff8b4899e7))) (q (q (w 0x322a598c3b31661 0x7fc62d4d3389f6 0x2afe0dc8abe98b7 0x15602a8527080d) (w 0x2be2293c8a919b1 0x19144c948a98042 0x16cc55a4993950a 0x98c1264cd98056)) (q (w 0x188a6a6c2831a8a 0xc7a6a8c59f0b42 0x11843204d5585da 0x10bc2de4d598c86) (w 0x35760a28a509ab7 0x357e07b82cf0649 0x30126b0c1ad0fdd 0x31142ea4d6380a6)))) (q (q (q (w 0xf0452b45d58b6e 0x3b40c84d658b7e 0x28fe5458a3e9acf 0x1c226b4c2fb0d05) (w 0xc7a6b5c08500fe 0x1da26b6c68305e2 0x2494004800d001e 0x35c61e185d49adf)) (q (w 0x23bc6b9c64511e5 0x18842148bcc9aeb 0x202e21a880a9aef 0x58a6bcc49d098d) (w 0x27b434f4d7b815e 0x112c0e949ed9796 0x3d418f41d3889e 0x35fe2b18af49afb))) (q (q (w 0x24006800f03d1 0x8442ea4d818b3a 0x361616088509b07 0x24f26c3c00f03c5) (w 0x24026c4c9410c8a 0x23fa6c5c8050a7a 0x1c1a6c6c8030a7a 0x191444c46db8db6)) (q (w 0x363e2bf8c188e0f 0xdb26c8c3891025 0xdb26c9c38f0582 0x43c1a94d95829a) (w 0x366602687089b2f 0x21ba6cdc5811035 0x841914d9d89be 0x142c0834d9f8046))))))) (q (q (q (q (q (q (w 0x2bc18f4da189ee 0x36626d1c2cb06da 0x8d42ea4d998042 0x369e07d831e9b4b) (w 0x15d26d4c2110639 0x57c60249cb9396 0x36b615c830c9b57 0x36be1a183471b01)) (q (w 0x3e625780ff01f1 0x3fe07b80fd0f85 0x1f54006800f0f85 0x1de26d8c7d50012) (w 0x2464007800d0012 0x3c00481e49b67 0x36de161831c9b6b 0x36e630586091255))) (q (q (w 0x268c6ddc1330fe9 0x170c62e4dbd830e 0x195e32b86829b7f 0xa0a6ddc1411b75) (w 0x1f3a6e0c205047a 0x21126e1c0e301aa 0x243ad88470a6e 0x211a6e2c00d001e)) (q (w 0x371e006800f0012 0x6040bd804900cd 0x4dc0a087e28093 0x372e09a87ec9b93) (w 0x1f2440880d71141 0x1f1c06b88869b9b 0x340084dcf9b86 0x371e4828dc69ba3)))) (q (q (q (w 0x3400780090e79 0x3c66b4dd3922a 0x3756071830e99af 0x19b26ebc1331925) (w 0xa341d04dd98946 0xcbc0cf839e9bb7 0x3a407981e49bbb 0x2424300890a9bbf)) (q (w 0x199625186649bc3 0x5ec0bb80610ad5 0x18ce23286328ad7 0x378e1f780950071) (w 0x37962d1859f0d01 0x252656e8949118d 0x27b61c4853d13d9 0x2c0a4e4c1c51391))) (q (q (w 0x1e3c28f4add83fa 0x2c0e4a881848f1f 0x23ac6f3c60111d9 0x1c7a6f5c5f51bd3) (w 0xe0c5e94ded8a7e 0x150c29f872097a7 0x37b62a18dec9bdf 0x21aa6f8c60511d9)) (q (w 0x18ac6a3428d851a 0x2e7e1098b9e9be7 0x36964e182111b49 0xcae199832b0d6d) (w 0x2742199c60111d5 0x5143704df5829a 0x37de06983248dc3 0x5c35886e303b5))))) (q (q (q (q (w 0x37e629a8576802f 0x23a262ec22d18b9 0x37f64758dfb8c0e 0x1cac21fc295087d) (w 0x1394390871b0d6e 0x193c32682590bda 0x2a7435085770aea 0x1c444eb870d144e)) (q (w 0x101443945ed873e 0x150c3b587168c9b 0x1c2c27084e50a6a 0x1c5e1cf8a05153a) (w 0x1ab238dc15713a1 0x170c341472b827a 0x380628586849bff 0x33a2697c20b1a5d))) (q (q (w 0x2102701cd2304c6 0x1c82702c2a1053a 0x11743144e078812 0x382e22685889c13) (w 0x38360d180790f55 0x34424f3c9e71c15 0x383e2c485850abe 0x38463d589e70fe5)) (q (w 0x18d4397864b08d5 0x178c0a08b050c62 0xd6c1ae80db01be 0x280c37d876b1b5a) (w 0xae41bb839f0e16 0x2c164a889a28e5f 0x33a434386591691 0x287c1428a451bfe)))) (q (q (q (w 0x1c2c1cf83a1064e 0x23b44748e0d160a 0xddc34b86010c0e 0x238a706c8eb1172) (w 0x69c0d181991c22 0x2382708c8e70326 0x383640b868f1c1a 0x38460cf8e110f9d)) (q (w 0x20fc467872f11d5 0x205c708888711de 0x9fc4da472f9172 0x291434385b718ce) (w 0x37ec300860711da 0xc9c47388eb0786 0x1cbc19787cf143e 0x221c45c88a11c1a))) (q (q (w 0x112c0e285888e5f 0x1f3c37087f29c1b 0x1eac4e881b5035e 0x64c03a808100f6) (w 0x385610283109c27 0x177e35085df0a3d 0x2c3a397c0870e5d 0x8141414e17940e)) (q (w 0x10f621e8df89c33 0x26b26fcc6071489 0x37c3564e1b840a 0x387e2208b3e9c3b) (w 0x2ca2710c6bb030d 0x388e1c08b298266 0x38960a085351895 0x23a2713c951030d)))))) (q (q (q (q (q (w 0x23ac6a686070416 0x1cbc34488f29c53 0x38b60118ab49c57 0x1602717c20b1bf9) (w 0x1a2c4704e318ba2 0x1bec1ae81411c67 0xae445c83a10e16 0x205c142888711de)) (q (w 0x195624786549c6b 0x23cc34589a311c1 0x89400b4e3792a2 0x19cc4d68dad0b52) (w 0x20fc47288f1143e 0xdcc44388ef0572 0x291200bc8b906e2 0x16b447485b70666))) (q (q (w 0x61a2d6c58b040a 0x36c06f81e1027a 0x38e671b870a83c3 0x1a0c475861b1bcd) (w 0x7841884de78d56 0x280c3b586310b5a 0x78647782b912a2 0x1a1c3d584cf1631)) (q (w 0xa8411a829f11da 0xa746f445ad91c6 0x2c642d688409633 0x190c32f81e10e9a) (w 0xc9c50f832d1bce 0x23cc4438e390746 0xdc41b9836f050a 0x72c4fc41e19172)))) (q (q (q (w 0x205c47988e703c2 0x37e20f0c8f31c6a 0x16b634188eb0c02 0x1a8c4758d231bf5) (w 0x379e19988ed1633 0xe7c1938a1f0b5a 0x228471b870b0b5b 0x38d645c872f11e6)) (q (w 0x210419380cb05fd 0x35341028e2f195a 0x38be45086ab1bd6 0x38bc3218de7002d) (w 0x1c2c3878a0312ca 0x23bc39788f304e6 0x5e1b788a1110e 0x23846f3c6bb1345))) (q (q (w 0x2284717868b0dee 0x171422486289c5f 0x198c30383bf11d2 0x38a42f9884111d6) (w 0x23cc6f58de911ce 0x14cc2bb4deb8e5e 0x13940f789d70e3e 0x19cc4bc82950f06)) (q (w 0xe8c47187ab0916 0x112c2278ac10b7e 0x188c4788a1f086a 0x18044768b190c4e) (w 0x37ac34588eb11c2 0x233c00b8e2f0c86 0x23cc41f88e711ca 0xdbc44388ef0e5e))))) (w 0x22e471a837106e6 0x1cbc45081e11142 0xbce2b102e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,299484043512291944604536453584930218885152),(12,103375185313602399407587400),(29,515043509127709532471063355532),(33,156547503123621811077211596800598703620128),(36,544755279439118145865691332752),(37,111611974123661),(42,121509726740635),(73,1425454),(80,16617053857906804222948496783695994914),(103,544757696257681158551681302668),(124,7932816107608877383704),(127,6752224486891466080280),(133,14564114486),(178,981886983952629915),(179,11437801016020233928726),(183,212523165492200682788326650029407069528578917757329434),(186,121508115734677),(233,8892271984371414827160),(237,10847144907794660253702),(240,22107665637913694618023560203059387235070456061984),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,194620672491619),(259,1468229558448218118),(263,968374537145409671),(267,819750800968704134),(268,8486326530506415587462),(269,1035927981128999046),(270,1035927981531652230),(277,1121530463137489065),(288,9150422825756194070571),(290,10994736874783114616842),(293,95669055742090),(294,102266125508746),(299,6715331001493094449206),(301,2271899778577775247328590166507581),(302,1139547609419415733),(326,7895990152011029422129),(327,9335174022963675136160),(329,123616834470152191827386402),(331,93696068076206599713513494),(342,131953275027600),(343,9335174029561080512725),(349,11289668611578937106450),(350,282280554095039643588122443794),(351,11289920815357093109778),(356,1044962122311000233),(360,1089973376620331187),(361,1089971177462849682),(362,1089973376486105234),(363,1089973376620322962),(365,282280554205729115229634494482),(370,1013428126947156118),(371,114859759342597481028821024),(372,931027628072755612994962366496),(380,1013430876397346961),(393,136351858450599),(405,123617129618052973334986786),(409,14362222678),(445,36574286124867380446691360),(471,8265136760399987286172),(472,14794739153262386675778),(478,8929264565456209174663),(481,1982691),(482,2066283061724913590297),(484,8929264583050610270409),(510,1486246156249423882),(513,8302021236950171861131),(521,37782510927659966457446429),(522,1292586425544015904),(523,72846340947973834312122568),(526,138554371711148),(542,106390084321065885076029457),(543,831929559311439607448511848489),(563,136904701657289),(564,1288077325875019807),(565,12470404365078758055954),(566,282280555275775397087943393298),(567,12470512453668838203410),(585,517249969341432039186687935647780430217282),(586,4612122915974116933661),(598,127008761110663),(610,1121528813870399686),(621,8486484176286864998600),(632,1121521666105204940),(650,127558852329607),(658,133055739748507),(659,837768498281513018),(660,127558852468871),(661,309521584070535900715809177632),(681,309521584070535900715808981017),(683,1117027414004408500),(693,41875225666782005104206695762565955729),(694,124829265238709666251997271),(695,1121521666642092241),(710,1621353595046060072),(711,1884387),(712,16242229475),(713,136355079839911),(714,9335151509361906786461),(726,6490997535512659694988528271720480),(728,3247018808625517027353),(736,13282160193960348811304),(744,125359426797777),(745,1117020816129196200),(746,9150666051479267508390),(750,69293514628534381390676508779802746962),(751,7708172341677700124820318760296474),(757,1121523315305160857),(758,93547158644297490306429371092671603957904321068417056),(760,13429734148749316948012),(765,138554573168812),(766,131957301805228),(767,9799082030),(793,111829918476942290041921591),(798,3394610782210772688922),(803,13872496542212319518776),(806,986404330495336599),(808,13724918087124272185396),(809,2515308503280075497729613917339700),(810,13724936103172250427444),(811,1139547611231748280),(818,1135043461982863577),(819,1135043461982863540),(820,1117027414004367540),(821,1135041812513849524),(822,1135043461982617785),(852,9335174030106943537182),(854,14351864145614343323654),(855,1860017436120989718),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,15089733908562725388294),(859,15089887040847405711394),(860,5801313897086969774706298305372182),(861,3514655),(862,3547451),(863,13651153631026661179442),(867,3449113),(868,10551929440923711389721),(869,3416349),(870,119861331779735),(873,1121530462063755417),(874,3547423),(875,2271889873848535090615370251567138),(876,14647165183078376472610),(877,11695686131284848214050),(878,14499591248083033849922),(879,3187043),(880,720663362091032723),(881,3186983),(882,2150183021712667094620374800023562),(883,3350827),(884,3383599),(886,3186995),(888,8265127720761850642528),(890,3449143),(892,3547447),(893,3383611),(894,3416379),(897,14020088512500852293692),(899,9150404784419448447030),(900,711649014735487006),(905,3547457),(906,68008497545426953695215750),(907,11419330894642318083404831811721506229119512674336),(908,3187015),(909,64684431147823790384267350),(910,3285347),(911,14942313105852063088706),(912,15052993570294320398402),(913,3318105),(914,14497276039),(915,2711851),(917,963137300016918435382201303046),(918,3187027),(919,7896044233145682206806),(920,2810177),(922,284755528881373903497283764246),(923,3514711),(926,1035908187906162790),(927,3383643),(928,2842911),(929,12215263399),(930,3514715),(931,40047212384116887434380128643958702106),(932,12876277769596593307714),(933,1089951383434608754),(937,37782916796576829731733536),(938,11437373169657520209951),(940,1080944184179867760),(941,702641815480746012),(944,1089990971155439762),(948,1116972981198831736),(949,3383667),(950,3416435),(951,3039579),(956,80273610948714),(959,138554371571884),(960,26296350451642499535708185),(963,1589821252104241226),(964,9187582063123053093072),(966,1878069771338743868),(967,27808651491857247890653210),(969,14757656497436332810258),(971,5050916748228279694518374927663136),(975,1292566082363998234),(976,227808473501008997628787286042),(993,684627416971264024),(1011,1135041812513890484),(1012,76171514204269013099806900),(1029,623996742093014362358306898001),(1030,11678236702),(1046,100067236446375),(1047,74962256293719262833090758),(1049,819735405792378934),(1051,837749804301860922),(1053,80273610948672),(1056,963869287847886934),(1058,981864992377716826),(1059,1008886590141939808),(1060,7822338331537795268742),(1062,100617260548231),(1064,1026919683100868776),(1066,7708108006276379231926934898696224),(1068,11806208973589243494429),(1070,1085489020191482032),(1072,1135006073687965820),(1073,819754099772031030),(1074,37783211944479808718897181),(1078,29319808829438021958082586),(1079,12618090910408166268950),(1080,1067480119709925581),(1081,116009685147786),(1082,118761685434503),(1083,309514329630174497402702397472),(1084,1040449725516931207),(1085,9150404751430072582169),(1086,309514329630138468605683433504),(1087,9297978754048064987190),(1108,14430126215),(1172,118211795427475),(1188,1080959577744613423),(1189,15435964432),(1190,125359158403281),(1191,16108011694),(1192,3383583),(1193,2629919),(1194,1445673074652561430),(1195,9150621011629736509529),(1196,1117015865104793657),(1197,1292568831210160160),(1198,9150666047626010296409),(1199,10551947470165694996502),(1200,8892357580805304320145),(1201,2398328957551801262102),(1202,3449209),(1203,3088705),(1204,1445722008624889912),(1205,36574286156377732283760672),(1206,11806425149669892161553),(1207,1026940026482163865),(1208,207260089573398),(1209,3247018815222586794006),(1210,3088737),(1211,309519768837001462063827255318),(1212,36574286124865180886564896),(1213,12986944725439260139551),(1214,8486484160886587252763),(1215,2892063),(1216,3088695),(1217,13872496542762008059929),(1218,940907276197746886020248076348),(1219,8855148803293056737310),(1220,842261101920067731),(1221,127008090284179),(1222,1094493471136735379),(1223,74962256293719262832951494),(1224,1026937276897755275),(1225,309521584070549424160954171448),(1226,86441553801713007995387935),(1227,708131022280062442320593084447),(1228,8855139778499468304443),(1229,131956428562528),(1230,101167351095319),(1231,16108011584),(1232,16108011627),(1233,1288079525166710815),(1234,10551974509357860085791),(1235,123155906691105),(1236,131953878458426),(1237,981894127019573334),(1238,11437526296992653131814),(1239,1666430276136091730),(1240,123709823385745),(1241,11806479192865622130736),(1242,132506722082992),(1243,119861197480086),(1244,1085492868750647495),(1245,1288082823433150489),(1246,2629947),(1247,1445688469694595114),(1248,995363693812990016),(1249,1044962122311065775),(1250,68308736531263476317208622),(1251,2398346971950310744086),(1252,1013424278857834649),(1253,309521584070576447957808676896),(1254,132506252411040),(1255,968361891486449817),(1256,963850593868234838),(1257,16107618358),(1258,1292586425543950368),(1259,3514721),(1260,2892097),(1261,309517654212968340240143351840),(1262,1085491219751575712),(1263,1896046233139855382),(1264,819684821210177553),(1265,309521584070549411513952895005),(1266,707150362641645626),(1267,8412728695499181465745),(1268,819740897712545809),(1269,2580767),(1270,37783211917454912755327005),(1271,1134987379708313724),(1272,1139536065151606993),(1273,1139536065151565984),(1274,127008023118026),(1275,123709823754400),(1276,1139536065151107225),(1277,1139536065151606984),(1278,29319845722916825407553568),(1279,1008893737504391264),(1280,132506252296390),(1281,3383607),(1282,309521584070535900715876286496),(1283,9187573055923462873301),(1284,19647258430258388293386262),(1285,19647073926779507122053142),(1286,2810167),(1287,3449175),(1288,2810143),(1289,1292581477405999126),(1290,3383639),(1291,3088727),(1292,2547999),(1293,1292563332980850710),(1294,7896026205551691227270),(1295,1117010367546572857),(1296,1040432131183337622),(1297,9150593984536427307062),(1298,2892119),(1299,3416445),(1300,14315123807345938333762),(1301,1139547611231617208),(1302,986407080079573139),(1303,10671505472),(1304,824241204979908742),(1305,716156463526002742),(1306,18136064262251954405949466),(1307,986406526632845459),(1308,9335137994166656278737),(1309,3416411),(1310,2842967),(1311,41875225666765077449196669880588877850),(1312,12765664863547799822362),(1313,1139547611231748312),(1314,9187528005075795230806),(1315,1139543210836205744),(1316,842259997576028190),(1317,7674737343057508827270),(1318,68917073707744515891708064),(1319,8117409665079062012051),(1320,824246703410593939),(1321,4464634531228745654297),(1322,16107421726),(1323,1044962120432017583),(1324,1134992872366907451),(1325,8486340029205837258813),(1326,8929061886975671803965),(1327,102810176348224),(1328,12482723887),(1329,12483674170),(1330,981904030141407378),(1331,1085491216999882918),(1332,116560246309013),(1333,8265123215508995563547),(1334,8892375604000108110000),(1335,9334975834338937225364),(1336,972895731307430035),(1337,1085494518286459016),(1338,74962293209726508034556072),(1339,1966183),(1340,8486340030308973068315),(1341,16711983288),(1342,842274297670213779),(1343,132505715417264),(1344,1966254),(1345,1425521),(1346,12618090910408166268998),(1347,15033172015),(1348,15033811040),(1349,1135030266030686301),(1350,9335174032309725266120),(1351,94905289007702009469853725),(1352,11806208971939372072977),(1353,716158662750707862),(1354,968361341596418201),(1355,136351858475181),(1356,833263249520951440),(1357,1715907196183052320),(1358,37783211921949166198521888),(1359,309520072027714081350872203293),(1360,3039543),(1361,1855549573910167608),(1362,37783396497499936803749944),(1363,19647258443769736931311642),(1364,127558852731046),(1365,1693481561117065272),(1366,13872496542762679066649),(1367,9298275992726473170974),(1368,8117414157133615882380),(1369,8080390061846948790336),(1370,1049465169229701254),(1371,136346555850807),(1372,571996609764109550677930729494),(1373,1116976274834137143),(1374,37781330205425513064038426),(1375,4464548965583463874585),(1376,132506453704913),(1377,37782879880561336984756250),(1378,1008875042450677789),(1379,11806461178466844147744),(1380,711635265403674654),(1381,11585073225236054728730),(1382,1103514963975757970),(1383,1085497268072218825),(1384,132506722107501),(1385,132506722107441),(1386,132506252443864),(1387,12214255663),(1388,1693481561116835896),(1389,1080959577744744497),(1390,136351858401432),(1391,111832427540413526741770338),(1392,1116927895785627673),(1393,8412728725739308417174),(1394,123709488177302),(1395,8412728729038447386824),(1396,702630265642000443),(1397,1026942225639637192),(1398,8412710711340798976150),(1399,132505581207753),(1400,1080963428250878096),(1401,74962293209726508034818248),(1402,1026944424662982860),(1403,851282596235452572),(1404,118211594076295),(1405,1013430876397363357),(1406,132506990682288),(1407,1121521666642092236),(1408,100065357209654),(1409,1860004240370647062),(1410,1860036677842763807),(1411,1026944424931451080),(1412,13872496542762007986201),(1413,113643639274792352479641625),(1414,8302007728900605739158),(1415,1085492869623087313),(1416,9298280542513307254996),(1417,123709555318944),(1418,9150598488137598763160),(1419,123709823721632),(1421,1013412731167121555),(1422,136905573990569),(1423,11806479223652350337056),(1424,284753715345052498618726211606),(1425,828762948898046099),(1426,27808651491856696322809878),(1427,1094475876803010707),(1428,2213875028713099485213),(1429,37781330205426611837419537),(1430,127007620407462),(1431,1292566082363932698),(1432,1035948325181456589),(1433,1121520016703504534),(1434,170976205856790),(1435,2066283061724913590294),(1436,11806479192865420607517),(1437,1121528813870252208),(1438,29319698144468883111936022),(1439,1026944424662892697),(1440,132505110650929),(1441,113647919311233919278841905),(1442,7626978365443625745080110658355225),(1443,9298244508218461757648),(1444,8892375597952793968813),(1445,1292586425275514912),(1446,3579064711049474465818),(1447,10551803340134145040406),(1448,117269494144196338226946082),(1449,5756068777307792465944),(1450,127008023134358),(1451,12765709902292852490266),(1452,7674737343058112921744),(1453,29319845736440270149648410),(1454,35063091961364546388115530),(1455,1026944424931295389),(1456,101167352111270),(1457,238046415151126),(1458,103370832332375810365915223),(1459,1292563883072307222),(1460,16926990841650492131721238),(1461,29319698112917294823981078),(1462,26599578080272879938953242),(1463,1085494518957400233),(1464,1117015867454570701),(1465,981902930227069129),(1466,9187577559523492823249),(1467,8412728726288929980573),(1468,29319808829428677921341469),(1469,13960298631),(1470,132506252296327),(1471,127008090284242),(1472,11806208973589042167833),(1473,1035945575999684808),(1474,1585386372356341792),(1475,1121520017039089872),(1476,4612208486017445355549),(1477,1292583676697788442),(1478,1562802403186180128),(1479,10551929453568162258970),(1480,15436529718),(1481,1589819052812550166),(1482,950360688727310483),(1483,1121523315976634537),(1484,1044962122311065769),(1485,1121523315976364201),(1486,1855536378965327952),(1487,127008761045127),(1488,1121530463808970968),(1489,1135039612819472587),(1490,12765561280205473407007),(1491,12987052816778589241376),(1492,614085967264501865862003212471),(1493,36574286156395326617550880),(1494,1040428282691272873),(1495,1121530461929537689),(1496,1085497266528559277),(1497,1697892797673570336),(1498,544755278406032920444406988938),(1499,123709354016928),(1500,1585381974309797920),(1501,1121528814205984976),(1502,1292599620488855608),(1503,86441553801710807428620317),(1504,626472622171585122908373622984),(1505,15101206702),(1506,34759975017706602023346201),(1507,14631403723),(1508,119860727742662),(1509,12765709898993713274909),(1510,1135039612819472588),(1511,1292583126337929242),(1512,1012721393541574235948188950538),(1513,123617277192009961460531234),(1514,4612172457219889520669),(1515,9187573055923462799573),(1516,11806713413031996907552),(1517,1022417731398590602),(1518,76171514199764864455123152),(1519,1026942225773822109),(1520,1288079523354763293),(1521,123708816728209),(1522,1121528813870399703),(1523,1441249191900184608),(1524,36573843362462369216593952),(1525,596758433233301074223644999712),(1526,5050894460773731803735194545209366),(1527,981904029738696905),(1528,1121528813870309581),(1529,127000640020519),(1530,1292568831210225696),(1531,14631510217),(1532,100615380738099),(1533,114852565067372739238002739),(1534,1544770410074472480),(1535,284744042757759830836367278102),(1536,309521584070549411513952870417),(1537,842261101920100502),(1538,792729753094414482),(1539,4464503924087350042641),(1540,12617969311018800898073),(1541,132506990542953),(1542,14462751814677760114728),(1543,13651113095330674655303),(1544,1044962120431968425),(1545,4381495706021261461097490666356870),(1546,10551929440373620023313),(1547,710650428004830577800832614425),(1548,1035947225669828810),(1549,13651153631026661310546),(1550,931039717331005828323848421448),(1551,990912328639242394),(1552,972895731106177177),(1553,1139536064882999453),(1554,1558357077675171922),(1555,8929206035155875692742),(1556,1085494518957547718),(1557,1085494518957662409),(1558,8117553798962190958742),(1559,3394610777812726177821),(1560,64383048328715367900954771),(1561,111838699131638170830815282),(1562,132506990485703),(1563,132506990485680),(1564,2072803),(1565,127008022683795),(1566,1085497266528428177),(1567,1715924790516842528),(1568,819708462119526425),(1569,29319845722916825407619104),(1570,127008761258150),(1571,132506990739537),(1572,1040450275608019079),(1573,29319845686869884500394006),(1574,1040451375120122060),(1575,8892357587952868163744),(1576,27808651550416138681237526),(1577,972895730300936330),(1578,8892357587952868188320),(1579,1135039612752363721),(1580,1040450275608092807),(1581,9150670557827942441133),(1582,70126220951324129169359015),(1583,8929061901822569136274),(1584,1135044011469701289),(1585,9187564044325960188108),(1586,12214657078),(1587,1121521666105114777),(1588,170160293263096626972260407897636712235040),(1589,623997044361412295409798979800),(1590,9298280542513911234761),(1591,11806479192865622130720),(1592,98416425255046),(1593,11806479192865622065184),(1594,1040432681274695830),(1595,1139547610493149365),(1596,842273746773524627),(1597,1121529912375042229),(1598,1121523865061089449),(1599,100059182383134),(1600,12654903332112488210463),(1601,11585037204685372932122),(1602,8523413684433464967302),(1603,14020088509751536091179),(1604,11806208973588706598929),(1605,1089990971088363721),(1606,5050916748228279694518374927654944),(1607,1135039612752437449),(1608,1445708812606111776),(1609,10551785325185745502233),(1610,1932097572362125344),(1611,1121530462130856089),(1612,118211795402887),(1613,8265082650124920168495),(1614,968376734960574611),(1615,127558852821207),(1616,127008761372838),(1617,931027628072796158036596424736),(1618,9298280541963282972876),(1619,1085495067505270953),(1620,8523413693779313803398),(1621,15369437304),(1622,11437499272096421175334),(1623,15369691238),(1624,9150634525731381903510),(1625,15503999111),(1626,96718677547955175890878481),(1627,963870386017198219),(1628,133056410730662),(1629,1121528813870399654),(1630,1026944424931369117),(1631,9335092958170382573767),(1632,121510666264714),(1633,1049465171377447046),(1634,1035947225669755014),(1635,136905372827849),(1636,12617969311018801094687),(1637,9335169526511208620205),(1638,15436914801),(1639,8855274911783164182555),(1640,12987070831177165439005),(1641,10603585566),(1642,3209985700644520198175),(1643,8929251051358054056050),(1644,128106460790951),(1645,8412526042313250930856),(1646,284755528881373903497283764250),(1647,56826413423925238221193367),(1648,810742502202261534),(1649,98967590600768),(1650,6899893027719043416128),(1651,96217938935872),(1652,1135039612819210412),(1653,842260551895662656),(1654,101716571013289),(1655,127008760971335),(1656,995415378779332754),(1657,75263159357832243644145800),(1658,1135026963334570077),(1659,8264857502583775559738),(1660,9150287705671201398812),(1661,8892375604000980631728),(1662,8264979100320718872634),(1663,968361891486474387),(1664,96217938935824),(1665,309521584070576447957808644128),(1666,7932924197847889428614),(1667,37782510941183411468107802),(1668,9187519004480523149459),(1669,8412683687543608770707),(1670,995390085313699978),(1671,127558852501670),(1672,1026944424327389329),(1673,12013723786),(1674,8892141388779454971934),(1675,824250551633797150),(1676,15436333086),(1677,12483657899),(1678,102266997956777),(1679,65289410570967669760229521),(1680,9298244507668705976521),(1681,1121528814205984944),(1682,1117024664621359272),(1683,1121528812326559913),(1684,9335174027362191507637),(1685,131957033476281),(1686,8043492053604476100638),(1687,1121523315976298665),(1688,69521389070624137638641798),(1689,1121529362753708233),(1690,9335137994166656237768),(1691,34760011924705551143452694),(1692,1117024664621293736),(1693,1117015867252736089),(1694,1103483076057931942),(1695,986380138286637190),(1696,1008889886528970839),(1697,8929233021562488823895),(1698,96768768655499),(1699,8929061902373466046630),(1700,1067447679351627914),(1701,8892357587951592669337),(1702,1067455378080784550),(1703,8412728725739174199456),(1704,16175112368),(1705,8412728729038447386839),(1706,851281496925184150),(1707,1008925627905581208),(1708,1094498966211305555),(1709,127008761323686),(1710,824246703410618515),(1711,1094475325906346131),(1712,702614872478982169),(1713,792729752087707787),(1714,1040432130981437511),(1715,824246703410593945),(1716,1121523863249158325),(1717,96217871826974),(1718,9187523484988258820246),(1719,1116991675178483832),(1720,9150675063626660118694),(1721,9298122849998177460310),(1722,9298249001915302977622),(1723,1135039612819472525),(1724,1103500670391722134),(1725,8043492070650799120522),(1726,968375087236792473),(1727,8412728729038313152669),(1728,124806650757288),(1729,74962256293718160435437736),(1730,8412557571359201657000),(1731,68915413320611904489603206),(1732,9298249016208954138736),(1733,9150566931049000927325),(1734,8929206002164486258781),(1735,8486515703133926670497),(1736,711637464695160861),(1737,6899906541816393212058),(1738,6936818042713054355603),(1739,1116994424494424089),(1740,711653963410325534),(1741,8117540284311528013854),(1742,103367622207080622914215958),(1743,12349530247),(1744,75263934283211826116313222),(1745,6936818046012461760659),(1746,74962256293718160435454127),(1747,968375087236792467),(1748,1040432681274720431),(1749,8080516174183870578843),(1750,11437499272096421175318),(1751,1121521114201645228),(1752,810742502202212376),(1753,98967590600810),(1754,8412526040113959207050),(1755,828762948898177171),(1756,1884207),(1757,981870484633411611),(1758,10552519480646496944159),(1759,75264524642109965081100456),(1760,96768767647783),(1761,963853886832238615),(1762,564568365803622983227350941789),(1763,1008905284121591904),(1764,711654509138894875),(1765,6862891406993494630427),(1766,7896044219949998620695),(1767,963870386016215063),(1768,564555065922452710034360025104),(1769,1035926881885814886),(1770,11437373169657520111647),(1771,10551803352778528759833),(1772,1135043461982658745),(1773,11806425149670160719904),(1774,11806208974138932191257),(1775,968367938397724810),(1776,16107962464),(1777,114910240514182),(1778,16711983320),(1779,1932094271880691743),(1780,16107880534),(1782,122408351372412926619615298),(1783,123315045737123898500644930),(1784,131955757334575),(1785,6863017558368784269427),(1786,64684431138816591129526358),(1787,100617260679191),(1788,9187528005075795271766),(1789,126458199367766),(1790,15436791894),(1791,1121530463808970936),(1792,1121530462734844057),(1793,76171514199765414411894955),(1794,8892294512816187367510),(1795,123314123327853821684154434),(1796,1085495068646047889),(1797,123709554950289),(1798,1085491219751231641),(1799,8412728726285708402833),(1800,963817603619627039),(1801,7895994680899424231457),(1802,1396207697397170198),(1803,75264598474125008059506897),(1804,96768768688167),(1805,11437733493362508881970),(1806,963137299869344482792256454666),(1807,1026944424662933657),(1808,235847391895578),(1809,4611951758295341195293),(1810,309514329630138465305336471574),(1811,227051298873370),(1813,8966081492409896001622),(1814,128108541165735),(1816,1026944424864317652),(1817,139102582947926),(1818,4340896223888690466743765277343775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2532761,get4 s2532761 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2532761 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2102245cbe71171 0x16b44794b198bea 0x1bec385848b0e5e 0x221c47782b906ba) (w 0x22e43f983750266 0x38ac40b80171142 0x1fcc34481e0802f 0x1c2c37d835d0266)) (q (w 0x22e447982850742 0x1cbc4508e35102e 0x78600b82b3102e 0x5fc35581c91a91) (w 0x2ac0fe82f102f6 0xb5c168800b016a 0xdbc1ba87f30d12 0x23cc450801703c2))) (q (q (w 0x23ba00bc8b90e5e 0x221c45082b91c56 0x4cc3cf8dd68157 0x1aec4af8e3283c3) (w 0x38ac4778dad0dee 0x5c3e78dcf065e 0x1cbc47988871142 0x1c0200bc8171172)) (q (w 0x5041ae82d79bce 0x122e40b855b11c2 0x1fca2d6c133030d 0x122e40b848b1652) (w 0x5043cfce270e15 0x15d423184ea9653 0x254451d874d0a3a 0x28ac47789a30d9e)))) (q (q (q (w 0xcb428681ef0e46 0x23941938a1f0662 0xf540878887107e 0x10fa231c8b90282) (w 0x1b740f782930e52 0x1234204871f0e42 0x2e9428e85750aee 0x1b3c4a88a3b0e9a)) (q (w 0x2ca423183a31346 0x23841ea88e30282 0x1fcc2ad8c230aca 0x122c1b9837506e2) (w 0x20fc47388e5119e 0x10fe29788171172 0x15d41b9848d0141 0xe8c204851d0612))) (q (q (w 0x1bd43a68ddd1702 0x25445948c4b1476 0x257c59286cf0da2 0x23841ea88e30282) (w 0x233c2ad8c230aca 0x14bc41f88e711ca 0xdd40f040a1865e 0x1f3c6e780a10fe6)) (q (w 0x22840558017087e 0x22e439788f3110e 0x22e440b8e11102e 0x14042c24017810e) (w 0x140c68840a1989e 0x2b2a055c5850b0e 0x2c620f0c70b0df6 0x182447543099a3a))))) (q (q (q (q (w 0x17a421a8bba887f 0x190c267869d12f6 0x23b45228dff0d0e 0x133c5d0446391d2) (w 0x10d434e897b0c86 0x291469186290bd2 0x2d22245c8e911da 0x37fc67486870946)) (q (w 0x156e47488ed148a 0x5c391c43f10d5 0x1ca603b87aa802f 0x189c53f8425077d) (w 0x1cae09c872a8e5f 0x2772515c0db1c39 0x2bfc2c44b1995fe 0x2c962af85630ba2))) (q (q (w 0x161c2c4856315fd 0x2d2632e8ac09653 0x195631886550c69 0x1adc36f87770406) (w 0x2cb456746df8d62 0x2e0622e8586965b 0x117417c4be7838e 0x35266e7881685f3)) (q (w 0x1602397c4a10e5d 0x112c3144dd7899e 0x38764fd85849bd7 0x5042f685df1579) (w 0x23ac47086010a6a 0x20fc47288cf0d1e 0x1c34513870b0e7e 0x22841bb81a7073e)))) (q (q (q (w 0x205a2f6c8f111c6 0x1c8c2f68abd810e 0x169c10145ed91e6 0x1a74339875d0bae) (w 0x139451389651bda 0x281438b870d0e1e 0x2af40d3839f153a 0x2284471837711de)) (q (w 0x35d439188cf11ca 0x17b647888f30bda 0x3c438bc07f18e1 0x37f41088c75063a) (w 0xcfc3e78723002e 0x17b647885ed064e 0x21022efc5df06bd 0x13aa3aec343068e))) (q (q (w 0x318a275c6dd0e76 0x17de31386290bee 0x17dc4b0c45512c1 0xd6c05182da98c7) (w 0x181c23142db86be 0x1c343888a2713ae 0xa1414e83a10eba 0x2284479837711c6)) (q (w 0x118e30680170bda 0x289c4eb86070915 0xddc471870d0e22 0xc9c303855a8917) (w 0x23ac231848b073e 0x17b445088f306ee 0x21ac55e860d10d6 0x351468944639bd2)))))) (q (q (q (q (q (w 0x122e1088c75063a 0x118e45c843f08c5 0x69c0dd8729102d 0x238c45c84630ab7) (w 0x17b6217862688c7 0x19da394c5f5053a 0x34ec4b8c0d312e2 0x21041758341064a)) (q (w 0x270c2de85bf0e52 0x347430388e90422 0xc9c34488eb0786 0x1ca640b88f1002e) (w 0x1bec4af899d06b9 0x5041d0870b12a2 0x16f41e78716933b 0xa8442082c50786))) (q (q (w 0x31d4245831d053a 0x23ac30388e90422 0x21c47680170e52 0x14dc719471788c6) (w 0xe7c38889d70aee 0x10d42ca87f306ea 0x188c3138c370cf6 0xd0c3ae8e050612)) (q (w 0xc2600b88a1064e 0x23b47028df918ed 0x37ea394c8eb002e 0x5c47587290916) (w 0x238c38b88ed0612 0x2742184c4631172 0x30e42ea446381ce 0x1c5e00b8d1d0422)))) (q (q (q (w 0xc2643583330611 0x4aa394c2391731 0x116c314475d81a6 0x10fc1844b998b8a) (w 0x172428686868613 0x156c1844c398692 0xc72184c8b911c6 0x37da2adc2ed05e6)) (q (w 0xa1470289c70586 0x214141881713a2 0x299c03f824d010e 0xddc184860111da) (w 0x84445c88a111e6 0x181c47488eb002e 0x10fe21f886b11d6 0x1aaa582cb051141))) (q (q (w 0x351c6d2861b05e2 0xdbc193848b063a 0x270c10883a10746 0x353457e87169a27) (w 0x27ec68982850916 0x37ec1e18211188a 0x23ac582870b0d12 0x10fc184801711ce)) (q (w 0x1a2c55e88b911c2 0x270a184c723087e 0x180430388e9148a 0x23ac21f86890786) (w 0xc2639180170612 0x2aa21fc2091a8d 0x384c39140ab839e 0x22e41848e11102e))))) (q (q (q (q (w 0x268453b892a8613 0xe7a522cce90e2f 0xcc43f54a778662 0x2bf623286be957b) (w 0x2c164a385351201 0x1dec1cf86990ce9 0x369630389309a27 0x37a61c7839110c5)) (q (w 0x1de25dec5bf1779 0x37526fbc73d0c0e 0x18044004a199432 0x182449c4df98ffe) (w 0x384e30389389bf7 0x12ea714c6091275 0x23f2715c3a50752 0x30140494e2f8c02))) (q (q (w 0x38d614180929c67 0xe8a71bc4110d35 0x38ee1968e39852a 0x24a71ec60b0125) (w 0x2d9c5c74e3f8c12 0x38c3574e4181c6 0x1b6c1c546af8e16 0x1b6e21c871e8717)) (q (w 0x1a7a721c07f0125 0x18243ff4e458a6a 0x9b41328d229c8f 0x392e20a84689c93) (w 0x2312726c601118d 0x1bd470a4e4f9c7e 0x394630089089c2b 0x271a28ac2130a29)))) (q (q (q (w 0x38543684e538516 0x39564bf8be09c2b 0x16ea1fac3f50071 0x392c0854e578b96) (w 0x16dc38b4e59899e 0x397630488c49cb7 0x18a272fc5350e69 0x398622785cf054e)) (q (w 0x1f1a731c061077d 0x1f2a43dcabb10f6 0x1f0255dcabb15c2 0x2b862578dcf01b2) (w 0x1a126dac00d1b69 0x1052732c65f0696 0x189a20acbbf0a6e 0x399e22782a50bea))) (q (q (w 0x1e8a66bc92119ad 0xc72734c7bb0662 0x34b44154e6b83c6 0x20041c489409a5b) (w 0x200409a88fc9cdb 0x15142a087209cdf 0xd7c13a83a08a83 0x1b3c4a886fd0e16)) (q (w 0x39c621a8bea8a8b 0x310e26b83311885 0x268a6a3c20d1a8d 0x39ce1bb81410a8a) (w 0x39d62cd85970ce1 0x2e1273bc3750a89 0x170c3434b858a6a 0x238407188889cf3))))))) (q (q (q (q (q (q (w 0x1a7c208825a9cf7 0x9dc4ef425b8d36 0x277e0c489630da2 0x37d273ec53513dd) (w 0x2f4c6f74df582a2 0x240078dd09cff 0x3a0632e86849ba3 0x15562aa80cd02f1)) (q (w 0x24e2735c1e71cd5 0x171c31442418482 0x311e2df8c469d07 0x3a160d981bb0f35) (w 0x7a2743c0e70e11 0x1a12744c58f042a 0x19da745c34b0cb6 0x3382746c33109ae))) (q (q (w 0x5e2747c391071e 0xe3c4204e91929a 0x2af655e88049d27 0x3a5643183311add) (w 0x34004800f0eb1 0xae423286349d2f 0x188c1368ce89d33 0x24ec29a88fa9d37)) (q (w 0xe6413581789d3b 0x3a7e30588c284d7 0x1fba750c19b0fdd 0x17cc5dd4ea38a6e) (w 0x4fc1fd85209d4b 0x3a9e0a8883a87f7 0x3aa645689a31045 0x275629b89d517c1)))) (q (q (q (w 0x23ea755c19b169d 0x66c20a4ea99d52 0x69c0d087ca882b 0x69c0dc87c09d5b) (w 0x6840cd87be9d5f 0x1f040d687e29d63 0x247474b41ad9d62 0x3ac627488b29d2f)) (q (w 0x374212ec34304b9 0x13a44a34dd18f62 0x3ac43e44eb38fc2 0x1f8426c88f29d63) (w 0x3ade26c87d69d6b 0x212c46a8c69125d 0x132a634c8f91266 0xee428b4eb9905e))) (q (q (w 0x3ec08181e89d77 0x3afe0a9852c9d7b 0x3ae61e58caf1d71 0x2dfc1e4864d13e9) (w 0x327c417898f1a72 0x17542d283cb195e 0x263e2d28eb88c9b 0x16d2657c1f91a8d)) (q (w 0x12746134d478b3e 0x132a75cc3cb16fe 0x246c34ec18796 0xf9c28b4d87801a) (w 0x228a761c4c7099a 0x35e43344cfd99fa 0x171c6744d798aae 0x189c20d8bc89d8b))))) (q (q (q (q (w 0x228a763c3cb13ea 0x2c8a764c7ed026a 0x127c5344b2381ce 0x3d46be84c70252) (w 0x2d3c4af87f494d3 0x3b3611a85b69d97 0x127c0954ecf841a 0x3b4e2028e6a9da3)) (q (w 0x3b563ed84d911d9 0x1de276bcd4111d5 0x106402a4ed98c12 0x378e00e8de280ab) (w 0x25226b5c0871ad5 0x63c6cc494984e6 0x3e607780f89b33 0x2b8207fc0ed01fd))) (q (q (w 0xedc6904ae18602 0x35b61a18d6c9a43 0x355253acd5114e9 0x7244f34d5585e6) (w 0x394e0d18e5293cf 0x388a536cd5114d9 0x7fc2fb4edb8336 0x318e0ff8c628bef)) (q (w 0x352a6ccc0af1b31 0x35443974d4b876e 0x318e1528c628e5f 0x2752209c1b30825) (w 0x2a1446749d58336 0x1e6a46dc3a511b6 0x36d276ec7ad0a6e 0x4dc4364edf84c6)))) (q (q (q (w 0x28ec3b685dc90db 0x3b8606b8b4e8bbb 0x144a771c069108d 0x1e6a772c589176e) (w 0x2d4c3e04ee7833a 0x20940ca880096a7 0x2d4c0ca8ee69dd3 0x3bae2818c4e9dcf)) (q (w 0x2fbc7724eed8b0a 0x233a58acb150b12 0x137c3ec4bef9c56 0x4dc47c4eef91d6) (w 0x153c2c34ef18ffa 0x3bd616581e69de7 0x228645084d71149 0x2002001c0030f25))) (q (q (w 0x1e4e3ed88251dc2 0x3b8649d86071265 0x24be49b8607125d 0x1e4e4768793115d) (w 0x3bde48884d711e5 0x3be645686071155 0x3bee3fe86070ffd 0x3bf647c860711f5)) (q (w 0x1fda774cee90fb5 0x33e43fb4eff832a 0x10fe0fc843e99f3 0x32844c782310c99) (w 0x4cc1ae464d993e 0x2c32780c381131f 0x114e2298d1115ea 0x152c2a68d21077d)))))) (q (q (q (q (q (w 0x1f8c0d4879c961b 0xa0a5a9cee716a6 0x135c6e34ee79a36 0x242a781c8411ade) (w 0x3c1649f88ed09ae 0x2062783c8a11165 0x369a784cdc91b76 0x25fc4d14f0b8596)) (q (w 0xb3c6d3443d887a 0x28b607d8a2c9e1b 0x3c3e7568eaf1025 0x34020dbc1b70f4d) (w 0x1f22673cce70376 0x2942680c89d0372 0x3ec10c4f11837e 0x3d45184f138596))) (q (q (w 0x14d461f8e449e2b 0xc9405c8c5e987f 0x24b430389349e2f 0x1fbc0a68ea69e33) (w 0x66e67588130336 0x3a1a231c0f508c5 0x5243ad4ceb81da 0x296c4fe4e8782ae)) (q (w 0x3a9e0db87ca94b7 0x3c6e0c98d6700d2 0x3c7605f81c90249 0x1f0c3848ceb0321) (w 0x3a8675088129e3f 0x133c26b84c70611 0x2bc23187c29e43 0x3c5678a87c288c7)))) (q (q (q (w 0x328a791c1c902ed 0x1d5c3a8871312ca 0x18543088be89947 0x365a308cca30af2) (w 0x3c5473581f103ea 0x328e75188ba97d3 0x3a840d981a70fc5 0x230c0d388209b2f)) (q (w 0x3a8e0dc8f1e9d43 0x53478fc1a70e11 0x20ea792cd970336 0x26346454f1f9e3e) (w 0x322e494896f077e 0x82417a811d06a5 0x3c344c683250176 0x47607d82cf08fe))) (q (q (w 0x376632086891bb1 0x3c9e46186071189 0x24a6b3c1bd1acd 0x3cae03f8f299b72) (w 0x2fa2796c6071b65 0x1a346344f2f9e26 0x182c30488e909ae 0x31a679580931e5e)) (q (w 0x2a1431785ab1255 0x1d3c50a876b0bba 0x191423285750e9a 0x37f4770892f0a6a) (w 0x3cc626b8dfc9e5f 0x3cce3468f2f9e5e 0x3b8449785351a05 0xe8c1428a6c9a07))))) (q (q (q (q (w 0x245c46b825a94db 0x14d432285dd0aee 0x289c4eb8ee1125e 0x3c9c536870d0e22) (w 0x131c265846108ea 0x340c26784e109ca 0x3c2c19380fb0c1a 0x31e41048cb10d1a)) (q (w 0x31a47998be901f6 0x3bf43488f2b0e2e 0x31a619e8e3894db 0x1b925e0cbc1077d) (w 0x96416d81dd0bb6 0x1a8458f8e75067a 0x1af45138965073e 0x1d4443b83770e26))) (q (q (w 0x15d479387570e9e 0xc0426b8ee10a6a 0x32c630387d884b3 0xddc61f4e3992ae) (w 0x2bca73acee10c8a 0x10cc1d983bb0836 0x2a141e083bb9792 0x283c3a68579086a)) (q (w 0x3cce4d186d112a2 0x3ca430380871046 0xc2477c84d70e2e 0x3ccc4104f3594da) (w 0x3be44978f35010e 0xc2426b87171e52 0xc9c56f4f3394da 0x259433886750b4e)))) (q (q (q (w 0x15d43a687510ed6 0x22c445a85350c8a 0x39d479345a79156 0x169e49780fb0b4e) (w 0x2b7e1dc84431781 0x2694266842f182d 0x322c1df87d908ea 0x21c4db882315be)) (q (w 0x3c9c07d86071232 0x374c68e843e9ceb 0x131c25280bb0586 0x26dc56f83bf08ea) (w 0x332c77c8e75122a 0x3ec38b8a6d0b4e 0x3ccc7948f2b17d2 0x19141bb8a9c8b4f))) (q (q (w 0xc9c7708f270a6a 0xa74513898495bf 0xd041cf8cd70e1a 0x1f744dc853506ee) (w 0x2b7c4648921128a 0x133c26584e90e2e 0x374a4c2c32701f6 0x38e41a089b99e5a)) (q (w 0x164c77c89851996 0x2e478b8da70412 0x13a479084cb08ea 0x2fa407d85a7099e) (w 0x3cac53685711e66 0x268a2d3c7171e52 0x1d5c40989858daa 0x233429a8575010e)))))))) (q (q (q (q (q (q (q (w 0x30fc6ac8b5a95bf 0x96474e83770286 0x30fe315858f1dc2 0x30fa6accbcf1345) (w 0x2b7c18482730c0e 0x3cac77c8df7059e 0x3ca42d3868914da 0x50c121835e9ceb)) (q (w 0x1d5c12c8c3f0d7a 0x24cc29a83770aea 0x37dc1678adf1cea 0x1a2431582730612) (w 0x3cac79485a71df2 0x4745f4414394da 0xc2426b8142823b 0x3cac79485a7023a))) (q (q (w 0xbb4355411d94da 0xa0a0a1c2d505e2 0x3bf2121c2a10412 0x182c39e411d823a) (w 0x24bc4e58ee084b3 0x169e349811c85ab 0x39aa39ec0b91729 0x24ce296873d00fe)) (q (w 0x316c137826d02fd 0x2fc5918db314db 0x2b7e30387d91da6 0x2fc5918a6d001d) (w 0x2b7c48a87d71da6 0xcfc77d843f1266 0x28142978547064e 0x3be4497837705aa)))) (q (q (q (w 0x4742d38f291e4e 0x2fa2499cee10e2e 0x135c1848a2d00fe 0x4747948933099e) (w 0x1dac55145a78b4e 0x47434585a69267 0x10ca08ec11d0d1e 0xe2477d45a79582)) (q (w 0x33d416a8ee11e4e 0x3bf216ac11d02a2 0x340c77e4a6d9e5e 0x29b45f48f0b064e) (w 0x278c3e542d585aa 0x1f4475987dd19f2 0xa1479884c701ea 0x2c0298151180a))) (q (q (w 0x133c794811d0ae2 0x131a551c2d509d2 0x4745518a6d08c6 0xb5427484d7099e) (w 0x12240268f1488c7 0xb542748463016e 0x37da16ac695023a 0x3bea231c15f02c2)) (q (w 0xa147708f27092a 0x54c6dc8093180a 0x2192536c00b00a6 0x3c9c77d864514b2) (w 0x53c4978ee11df2 0x21962318a6d1bee 0x2a740ea832714d1 0x19141bb854700d6))))) (q (q (q (q (w 0x3c9c77d8e390126 0x36e44978ee11df2 0x13a42b8815d02a6 0x37dc26784d70612) (w 0x133c26b8309145a 0x47416a846310ca 0x118e12782bc85ab 0xb52432c3811395)) (q (w 0x2fa44e84a2d8d1a 0x29b6193831a94d3 0x24c5bc82851809 0x3bf46dc8ef91df6) (w 0x4740b480531e4e 0x51c6fb4053945a 0x5aa029c11d00a6 0x4740298aa3809a))) (q (q (w 0x1345344053945a 0x14e08e805309ae 0x2bc05a80870431 0xe8a534c11d00a6) (w 0xa1413f871314da 0x330c25986290e72 0x3462536c3bb0782 0x15e43ab86d51346)) (q (w 0x24c2328a6d086a 0x36e44978ef91e4e 0x2dc79083091dfa 0x2d40578a2d14d2) (w 0x29b638b811d00a6 0x322c56fc1d70091 0x17cc35286a70546 0x10bc5f586290b42)))) (q (q (q (w 0x369c19283270b26 0x36e479380931996 0x29a40b28a6d099a 0x2bc05480b71e42) (w 0x1c5c2b88053016a 0x1a2c51682d5023a 0xb56348805385aa 0x202a353c04d1bed)) (q (w 0x19b44bc83b50772 0xc7c32185a3064e 0x2d405780b70c82 0xc2426b86890d4e) (w 0x163c029811d0e2e 0x1345f442d585aa 0x369a336c2d5023a 0x2dc4c686a79bb2))) (q (q (w 0x47416a866d016a 0x1e62029c58f00a6 0x1a408ec1bb0372 0x20ea16acf1b01da) (w 0x29440c882d51d46 0x3a8216ac1930306 0x24c16a866d8c16 0x6cc743480b80a6)) (q (w 0x420cdc19b02b6 0x13441d81bb00ee 0x6ec03b879a945b 0x28b40a28e9f0366) (w 0x202e405809300a6 0x28b66cb81511e49 0x14c405866d0125 0x202e0d9875a8cdb)))))) (q (q (q (q (q (w 0xb5479381a71a31 0x6c43d342d580a6 0x1d40d8ce850fde 0x269a528cce7028a) (w 0xb54528857100f2 0x24c2029c66d00a6 0x19b602982d59c26 0x1c041cf8bf906b9)) (q (w 0xffc57f4a518e22 0x32642438af894d3 0x342c5714a6d800e 0x3b41a94ae395ca) (w 0x78c0f38e6b064a 0x2f02572c1f503e2 0x112c27b84ef09ea 0x167c2d0862095f3))) (q (q (w 0x20be6a3882e972b 0x262c62981e91941 0x11cc5bf4bc18796 0x2fe63948cae97d3) (w 0x1a7261fc0d50fc5 0xffc57a4a9b9536 0x322e5708d4898b7 0x313264cc0d316a9)) (q (w 0x1e62657c9f50832 0x6d43cd4cf5835e 0x33d43df4cf98356 0x340e002840699eb) (w 0x342e0f181f10ba9 0x351e1c486451539 0x426a4c4df17d5 0x8b46304dd9836a)))) (q (q (q (w 0x36fc2e185b71c73 0x126c25386409ceb 0x3a1648e83be894f 0x3a5a717ce2f11f5) (w 0x33e467a4e878c02 0x3a8e55d888299eb 0x1f6a759ce4d1189 0x3c563ec8ed38c02)) (q (w 0x1e6a78dcd4d0c4d 0x14723cdc1a30332 0x257c3a08f218282 0x3c9630089188e83) (w 0x3cb648481a71189 0x208a797c1bb0f69 0x6643fa4f2d9e5a 0x6544094f319032))) (q (q (w 0x1efa0cac7ef0f96 0x6e43ec4f33833e 0x3544aa4f35918a 0x3cbc4844f379bba) (w 0x3ce632d8ba09e5f 0x4743e981b50f5d 0xb6e35e82da823b 0x31f242ec41f10b9)) (q (w 0xd246be4f3b8b9e 0x3cce0cc8f329afb 0x3cf622c81cf0b11 0x206a79acf351211) (w 0x365c45e87f70332 0x2e661518b989b2f 0x3cfe05f80e9024d 0x2d3a1d7c3b3075d))))) (q (q (q (q (w 0x22f25fac37517ea 0x24d2753c11d1d4e 0xd727a0c6050c12 0x13d44fd4f439b92) (w 0x3d161988bea89eb 0x24a4ccc999118d 0x21ec1d14f4794ae 0x1f0c03487989e93)) (q (w 0x33e27a5c1ab035e 0x3d2c3df875b00d2 0x1f040d587e299f3 0x33e40378cf49e97) (w 0x3ccc7a54cf9993a 0x6644664195832a 0x26a44564f33900e 0x3b160fb8ec49353))) (q (q (w 0x30127a5cb9517b9 0x30160a8814d03ca 0x395a7a6c1491529 0x84c2de4e578416) (w 0x9240f243d187a2 0x11640e385889e9f 0x1f8c0d7879c88b3 0x243c0d388289ea3)) (q (w 0x222c0d3880e9ea7 0x1b36366831e9eab 0x11743cdc79b1ea1 0x7927a8c1930b12) (w 0x83e192820f01f6 0xc9419382b3154d 0x2f1a553c21118ea 0x112c3138b830836)))) (q (q (q (w 0x373c645880e978f 0x30645ca8a689917 0x1902534c4f70896 0x6742d846cd8d9a) (w 0x3d5e0ce87a69b9f 0x34c45c180051981 0x1e3e09b878e9983 0x86a7acca110975)) (q (w 0x2c1c2c04f5b8046 0x38b671682829ebb 0x372e0c2895f1b95 0x2f027afc3ff13e9) (w 0x91c1384f618e4a 0x3d9602c81789ec7 0x343a7b3c2f7069d 0x3a9271cc5c31c72))) (q (q (w 0x254c637445188a2 0x1c2c6394ea59346 0x3dae24580929ed3 0x376c1cf8327050a) (w 0xf3c65c4f6d8742 0x1e7c6444215842a 0xb0c6d343cf8266 0x29c607d8a709973)) (q (w 0x5fa43ac10310e9 0xb2c6ca4da784de 0xd0c69e8dfe9b2b 0x1400581069a7b) (w 0x3dc623e8b549edf 0x2e825d8c5f51761 0x9a459d4f738cba 0x32445484f759776))))))) (q (q (q (q (q (q (w 0x6440a2874a9923 0x1ee4034806f1eef 0x209c0d988030376 0x1d2a7bcc193034e) (w 0x3de407280eb00d2 0x6ec41387dd0f72 0x1d2a7bcc1a70372 0x26a7bdc0eb01ca)) (q (w 0x23227bec127129a 0x5d40934f799ef2 0x111c4e441758b0a 0x2d7c0d188271eff) (w 0x243449081af1006 0x3e063dc88c91ef2 0x279c4014f8380ee 0x23247c188270332))) (q (q (w 0x3de448689211f02 0x259460586769f03 0x2c6b14c0b8e1e 0x16144908e1e9ac7) (w 0x3de44868f810326 0x3de448681930b0e 0x1dc4134f799f02 0x1f740da87b9033e)) (q (w 0x24a7bcc8c91ef2 0x11645af4f8180ea 0xd0466b44598b0a 0x3e1630489369f07) (w 0x300a7c3c22117a5 0x14d428d4c038382 0x86642682189f13 0x79a426c86f1175)))) (q (q (q (w 0x1f2a7c5c08500fe 0xe446ca4f8d833a 0x191450b8b089b2b 0x8442de4b099b3a) (w 0x3e3e2258f749b3b 0x39027c8cf590315 0x39027c9c2b90266 0x1cdc5424f958572)) (q (w 0x3e6623285209f2f 0x24a7cdc6a91051 0x32fc5e44f9d8542 0x17cc2e684da997f) (w 0x136e3138b3b0c52 0x186c33d8cc10d55 0x330626d85cd0b86 0x137626e87490a91))) (q (q (w 0x13c46628d031831 0x19e44da45499792 0x36444147498d56 0x21ec75149b58f96) (w 0x71c68885869a07 0x15940e68584838f 0x3e7e15c83109d47 0x16127d0c9c30125)) (q (w 0x38727d1c5650382 0x19743404e1d93ba 0x1dbe3b7851c9f4b 0x2e5a7d3c5cd0c51) (w 0x3ea62e78a430786 0x17d42ca865d18c5 0x35660a08d589f57 0x21225bacb750d55))))) (q (q (q (q (w 0x3400485f308ce 0x3dd45dd8d81001e 0x3ea42d1865f1582 0x37da424cba11ee6) (w 0x26007800d0012 0x1a042fa8d270cbe 0x365ca86210d0e 0x173c5ca85f50011)) (q (w 0x2e540044d27801a 0x3ca2004c00d0b9e 0x349c3138009053a 0x186c78d8f288013) (w 0xd0c2e7821b0d1a 0x34004865f0d0a 0x349e7168f288437 0x1c2c7b9c9511b79))) (q (q (w 0x65477c8f270746 0x21c7944fad8d52 0xa146118fad1f5f 0x1c9410d86270d56) (w 0xc9c73281fd1982 0x197c34282f30d16 0x2e5400685cd0012 0x2422004c8490d1a)) (q (w 0x15dc006c9070c0e 0x3c9a10dc71113ae 0x10d410d8cc1873e 0x24227844b134e) (w 0x26e27d6c36f1092 0x1a341cb4fb1872a 0x7fc7408ac0872f 0x3eb41938fb1072e)))) (q (q (q (w 0x1fda1cbc8490012 0x3a0645e88a510b2 0x330479383751df5 0x1a1410d83271df2) (w 0x7fc560865d0d1a 0x113c22589a7086a 0x19745ba421b9372 0x33062248ac11846)) (q (w 0x241cb821b1bca 0x197458e421b9092 0x2410d81fb1582 0xe5e6e588a28437) (w 0x3eb632f82f30d09 0x1a341cbcecb072d 0x10d42bb87570daa 0x34c5768c8a9f67))) (q (q (w 0xdd434688a495db 0x222c3e98a6b1e6e 0x2bb47d988bd0fee 0x1a1424d834b0686) (w 0x3eb4660868b16ea 0x80432f86a91582 0x112c4d3821b03fa 0x2d2210dc009089e)) (q (w 0x29ac79b45a38b46 0x29ae45e888b0fa6 0x97c1328d270d01 0xbcc58e8fb11b8a) (w 0x2dd4342844b0d16 0x328a576c52f0b46 0x206258ece81073e 0x1f8c40d8b498a6e)))))) (q (q (q (q (q (w 0x33f458e870b1ee6 0x1a2c34689b9072a 0x112c4d38aed1e76 0xbcc193836f089e) (w 0x14bc2d18b750d0a 0x24424821b1bca 0x86e04380928013 0x21264248faf0011)) (q (w 0x26e606a819f1415 0x3022576c19f1e6d 0xcd456c4b1d89be 0xff4393824496eb) (w 0x1c9e0cf86c887fb 0x205a604c44f0c4d 0x328e45c80771c22 0x644660c1490611))) (q (q (w 0x22e2693c19301d6 0x1eac69388170346 0x6bc45c4d279946 0x328c3d58d270fe6) (w 0x1f3c0da88b89a4f 0x349e65187ab1a4e 0x37166a58b5f1dd9 0x26246f2c07d13a1)) (q (w 0x6d40d187cf102e 0x1eac69383091172 0x1612651c1931946 0x379265ec589197a) (w 0xc244c4819101d6 0x15d2660ccc1037a 0x1a344794d278a6a 0xc240108df49bcb)))) (q (q (q (w 0x23b450f896c9c23 0x279c6e2850b0f56 0x239c2678d2711c6 0x1d3438588b91946) (w 0x15dc5e98e0692db 0xe7c47884e109ca 0xd34693853516ae 0x5d409688e3064e)) (q (w 0x28ec385874d12da 0x20fc47286cf12a2 0x23840988ca3119e 0xc410f81f902aa) (w 0x22e470883091bea 0x330440b8ca3030e 0x1a3418440318262 0x384604280929c0f))) (q (q (w 0xc60188e0711e5 0x1a344798e2712d9 0x4c440b8ca312db 0xc24660815511c2) (w 0x4c465181869c0f 0xa2403880929c4f 0x1c845e9832d0746 0x15dc24683dd0812)) (q (w 0x147c28e86a11a4e 0x84093448d8a6a 0x3a06017809b02e6 0x3792146c28d11d9) (w 0x289c385874d091a 0x389c36789511476 0x233c41f88e50bd2 0x238409888171946))))) (q (q (q (q (w 0x37d44438cc102aa 0x239c4f388e30612 0x1e7c1d1448d9172 0x4b4776c3271c4f) (w 0xbc0988ca30042 0x205c651896d1bea 0x33040aa88e10262 0xa324b6c8b90612)) (q (w 0x210404d8f6312c2 0x239c06680cb02e6 0x5ce1428df5005e 0x10d462585351bc9) (w 0x381c0938e8101a6 0x12344b6828502e6 0x4c440b8ca31172 0x33041b3815511c2))) (q (q (w 0xc246fa802f0062 0xbe47389e711c6 0x21aa018c8e713cd 0x55614f82a71be2) (w 0x389a0b9c3911d25 0x724017428d850a 0x23e0478e90805f 0x13843228e370e41)) (q (w 0x15d42bb82bf09ca 0x1ac435b852f0dda 0xb7412a817b0716 0x1c2c3a6839f06de) (w 0x1b3c4a8809d144e 0x62459b8963021a 0xd34069802111e2 0x23940978127064e)))) (q (q (q (w 0x221c65188cf107e 0x22e410f816d06aa 0x37c214fc817002e 0x26c43582a792c2) (w 0x4b402c806b0466 0x334473810d03e2 0xcc017829f017e 0xd360e4803111c6)) (q (w 0xa9c04d83f71cc5 0x21ac09682330472 0xd340388021004a 0x724473829f019a) (w 0xbc019803111c6 0x494066850e80e3 0x26a14fc23907e2 0x2582153c06108aa))) (q (q (w 0xd360e4808f019a 0x18a42df8971053d 0x319c4788a1f069a 0x72465188e7054e) (w 0x133c01780330062 0x184214fc81700e2 0x319c4788a1f1946 0xc447188e700c2)) (q (w 0x23b403884cf1172 0x376c43542a7853e 0xdbc0f8871300d6 0x25ec0be80bf0eae) (w 0x26c21a894d011e 0x239c14f88ed054e 0xc447181c91946 0x133c01788b90066))))))))) (q (q (q (q (q (q (q (q (w 0x55440b807100e6 0x9dc14d406b9982 0x1c7c375843700e3 0x95411081ef0db2) (w 0x13841d1839f061e 0x287c2ba857709ca 0xb6467988b911e2 0x109c02f808d1082)) (q (w 0x1d340bd81770a5e 0x254405f86f50e16 0x6246fa810d0da2 0x20fc47280d30042) (w 0x221c0458ca3119e 0x205c01888e30392 0x5c03581731982 0x184403889ac82ab))) (q (q (w 0x1bb43758645057e 0x8a435886d90716 0x62433b825501b6 0x1be44b283a3073e) (w 0x1d5c3a887130daa 0x23c445c857506f6 0xb6467984cf064e 0x2344208127024a)) (q (w 0x5dc297842700be 0x328c41f88e502f6 0x5b41aa88870116 0x205c01888e30392) (w 0x5c03581731982 0x1b44e8403182aa 0xbc01880bf00e6 0xc625480d0805f)))) (q (q (q (w 0x1a1a035c2f31ad1 0x2eb2038c6811ece 0xa0a045c20b1d9a 0x7144fc408d9eb6) (w 0x36e197896281a3 0x3cf20aac0b905a5 0x2ac4fd82218a12 0xa6e346801684ab)) (q (w 0xa7e314842f0b71 0x27ec2ae85c519f5 0xb4e11486d6854f 0xdb440b815b0e35) (w 0x22e4142827b1372 0x7f403582eb19d2 0x10bc59d434d840a 0x23c42e185b51c0a))) (q (q (w 0xd2c1a687ce86cf 0x16d4015868306ce 0xae47885c30b6e 0x33a21a6c2f706cd) (w 0x39e43f381fd0e86 0x221c00b802b069a 0x23c42e185b70536 0xdb2015c33311da)) (q (w 0x1fcc1b782b31bea 0x1be459c839f0616 0x287c33987850e26 0x221c65180171172) (w 0x81401188f30cde 0x10bc2da430b8506 0xc2c2df8629069b 0x386a185c33311da))))) (q (q (q (q (w 0x16fc1b68d0f0566 0x259404286731bea 0x1c2c38781731406 0x287c60083a30fe6) (w 0xa8c15087ab1172 0x1a4c470830b050a 0xccc47688871946 0x5ce479866f002e)) (q (w 0x259433985bf1a1d 0x22e450f83a30e1e 0x328c00b828504f6 0x25a459c430b8cde) (w 0x19bc65188b9143e 0x139427086da86cf 0xe2e29a837b0aee 0x238c21bc1cb1b89))) (q (q (w 0x1eac71d81ef0716 0x233c41f88e5005e 0x23b447388871946 0x322c0c4402f8666) (w 0x275c1cf8387005e 0x1e143c187130daa 0x1fcc45c8a1f0ce6 0x2384043881706ce)) (q (w 0x23cc3378ca30d26 0x210416c8ce90b7e 0x91c19988ed1d8a 0x35d40b9830b002e) (w 0x37f414d88ef0056 0x16fc4b5402b8786 0xbe3138621050a 0x5ce6ff87e71cf1)))) (q (q (q (w 0x5c348802b0e45 0xae38e86ee802f 0x7be35085d90a3d 0xa6e1c8838f19b5) (w 0x1c82185c4190865 0x2d12199c4d109aa 0x2b521b3c70b0ef6 0x2894437438b95ea)) (q (w 0x161a246c4d90af2 0x19145c444e18e5e 0x95e12b81908d03 0x28a222bc457160d) (w 0x147a36bc4390876 0x14bc2a788fd1cde 0xda36dc6cf1476 0x8bc048801d023e))) (q (q (w 0x162434383f70b76 0x7628385c9078e 0x216201bc1a7118d 0x84438b40918332) (w 0x5340a88758823f 0x33b41328e9687ef 0x1d62375c2f30506 0x1fc16586ef810a)) (q (w 0x3a5a38dc11f064a 0x1d6238ec341068a 0x1c6c07b80fd00f6 0x1c8e1198d448e43) (w 0xf0447684df0b61 0x1c5c67685bb041e 0x1c84412819f0e46 0xc5c74b8239118e)))))) (q (q (q (q (q (w 0x1c743ed871b062a 0x35c438b45bb927e 0x7e438d83170d22 0xd1c74b45bb8b76) (w 0xe7a2ddc5bb0686 0x1346bd471d92aa 0x841b6818f07ee 0xc5418b86930dd6)) (q (w 0x63e2dd82470e36 0x368c2ddc07f0eb1 0x1bae38d8021031e 0xd8c08fc11f0639) (w 0xc72375c18f0dd6 0x63c140802118e2 0x63e375871b0492 0x1d62375c7e90d0d))) (q (q (w 0x22ea38dc0fb0206 0x14f43ff47219e62 0x39ec40c47239276 0x22723e7ca850972) (w 0x2b9a3f3c8b30662 0x1fa670580ab0442 0x1ffc49b819913c5 0x231449d88231272)) (q (w 0x201241fc60911f6 0x22b2435c8cb0332 0x208c0cc8e730d22 0x182447d88c51276) (w 0xa144fc883f1c8e 0x382c28589e70fd2 0x1fa603c80770126 0x225c4138f7908d1)))) (q (q (q (w 0x23f40a088ae907f 0x238e75688bc910f 0x1bf45138c8706b5 0x239e56287f691cb) (w 0x25560fb85f514e9 0x2eb24b4c9eb1e01 0x28346d6496b8542 0x3644b8c4b912db)) (q (w 0x26e6345840692f7 0x24da50fcf850125 0x319c73c4a758c02 0xcbc19887dd1286) (w 0x347a562c921064e 0x70458b4ae78392 0xcbc06a8962962f 0x2e26043883e968b))) (q (q (w 0x2eb6197819f0789 0x49409483f315d5 0xfce0a68176824b 0x2bae0718f5908d1) (w 0x41a397c94d0e5d 0x2142600c4f71c02 0x90c1418851853a 0x67c4714c878582)) (q (w 0x238e78787d31036 0x330677a83151b3d 0xabe2e8856f055d 0x321a426c84d1171) (w 0x5cc7944ced8492 0x33b416082cd0d1a 0xc64660831514f6 0xb0676a890a82e7))))) (q (q (q (q (w 0xe82166c07f1981 0x1a1218ac8c71cda 0x34b440d43199802 0xb340b98a809803) (w 0x201c2d6882a82e7 0x385c7ba42cd916a 0x11345944cc183fe 0x37fa679c1cd19db)) (q (w 0x31ea67dc3430cb6 0xd0c162865b0d9a 0xd2428586868d9b 0x29fc587851098f7) (w 0x37fc73c8b3b0946 0x36425c45119aa2 0x3312696c4d91a3f 0x25a45a744bf897e))) (q (q (w 0x161c5fb89fa92d3 0x112c5ca89f31de6 0x3c843168e4493e7 0x1bf451d8a2706ba) (w 0x14d44d181410d9e 0xc8e0b98322998b 0x13326b4c44b1729 0x35c61e5847f01f6)) (q (w 0x2baa6bac6011189 0x135c2ba4d9f88c2 0xc8e191831c9b8b 0x6426edc5cf0c51) (w 0x13c44244de58386 0x37d62d08ede9be3 0x1e9a702c06d1495 0x1e6c3f78813032e)))) (q (q (q (w 0x23340d389109c0f 0x33ae0788cea9c2f 0x2c8a00ec4470039 0x1c7894b238682) (w 0x38de0a28f109c37 0x38e2280c5011f49 0x73c3f44e398d1a 0x2d160cf8b448fd3)) (q (w 0x2d1a397cd510e5d 0x2e545794b47972a 0x391e0288b8295e7 0x2c323c9cee90f25) (w 0x64c67c4b0d8a9e 0x7760ee86e499f3 0xf3a372c0b9098d 0x165c16943cf8332))) (q (q (w 0x165e0028e0485a7 0x11623a4c5f30e91 0x12bc3e741bf837e 0x12fe01484be88b3) (w 0x1b92029c66f00a5 0x256c0c346e58162 0x52c54947cf8516 0x2a4e26b837a92b7)) (q (w 0x32a2564cac9101d 0x18e42614e059966 0x18e606b87d08987 0x398e40c8afd1051) (w 0x136475a85350fa1 0x3a0625785790aee 0x7ca680cd011149 0x1f4a081c10301f6))))))) (q (q (q (q (q (q (w 0x241a0d6c1ad1dfe 0x9ac0bd4e919d42 0x20ac43e881284d7 0x61a43ec8191022) (w 0x232a6decdbd1d92 0x2b244144e939ea6 0x1f9e3f388809d2f 0x22544638331127d)) (q (w 0x3ad61988c6e9d5b 0x1e72764c37715d9 0x21f440988250532 0x3b360748f1c90fb) (w 0x2ea76ac96f1e7d 0xe2445a4edf81d2 0x5fa52cca590fda 0x2142551c0471546))) (q (q (w 0xddc4ed48518542 0x28041e08f9093b7 0x2ace0ae8ab29de7 0x3bfe1888a0d0975) (w 0x18d4780c2b31441 0x1646315858b0b22 0x2512787cb95086d 0x38c4104d8d9b1a)) (q (w 0x253420b4f119122 0x6bc3d744178942 0x6c60d887f7117a 0x2272789c4ff098d) (w 0xa846ed4f1d94b2 0x3c8612781dc9bb7 0x1061ae835b0082 0x3cc63e0833f1051)))) (q (q (q (w 0x2bba0b7c3dd02dd 0x2fc1f94aef80a2 0x2f8c2268d4e87e7 0x35f66be81d09e6f) (w 0x37242efc3810bbd 0x16045bb852f0fc6 0x29a47ae4f3d903e 0x3cf679e88109ea7)) (q (w 0x3d6e31086a5168d 0xb3c786867d0c81 0x35c42c786a7131a 0x19f64c682cf08fe) (w 0x204c3f181951671 0x105c63e8ce08d4f 0x295467d85c31982 0x105c635498d903e))) (q (q (w 0x263452a8c6b8b86 0x1a9a4c6c81f13f6 0x31f640987c1067e 0x1784101802b0575) (w 0x147428d862f0146 0x20642328e630d02 0x3d4760402b9052 0x169419c802b102e)) (q (w 0x1e2c3b5873f0602 0x204c1c488290e06 0x1e6c70488248147 0xe7c2df82850c26) (w 0x205a15dc673073a 0xce4051802b09f2 0x1dac4b28c7d0576 0x1e2c3c887130e7e))))) (q (q (q (q (w 0x169455787030f2a 0x1f8c40983890602 0x3452015c8291056 0x28e2458da9058a) (w 0x208c52a83271c7e 0x2d7c4c6802b104e 0x14bc40f8b0713f6 0x28c1a08d148c27)) (q (w 0x112c04986911e36 0x208c52a8d170c12 0x2d7c4c6802b104e 0x14bc40f8b0713f6) (w 0x1a443c788108147 0x289c35085d90bb6 0x184c05186a70e1a 0x263401588271046))) (q (q (w 0x206429788130712 0x1f8c4fd882b160e 0x3cf2015c81f16be 0x28e37d873f144e) (w 0x1c2c3868691099e 0xa143cd839d17d6 0x2064212885d00f2 0x1824049844b160e)) (q (w 0x20ac3f1838914aa 0x184e40f8b5f13f6 0x1a4438580a30e19 0xefc2508f511672) (w 0x2f744148e970c26 0x2d7c3f188190896 0x208c52a89fb1056 0x204c40f8b070056)))) (q (q (q (w 0x2abc15d88128147 0x25943ca871316be 0x14bc41387030f22 0x29540518c6b1052) (w 0xaee40f89fb1056 0xaea309c46514a5 0x29546358e971b22 0x27ec415802b0146)) (q (w 0x346440f8b5f0fc6 0x28e1a48e008057 0x20ac74b8b391025 0x333474242bb8fc6) (w 0x15762b0855d13f6 0x30d2340c079129d 0x112c5ca89fb0d4a 0x30bc41046a78e2e))) (q (q (w 0x2f223c7c8f90ffa 0x1a9c2a785610896 0x209436d8be0931b 0x1e3c301880111fa) (w 0x21c2a785650a5e 0x111c21983f9129e 0x1a9e4c686a70aba 0x1a9c0c989f916a5)) (q (w 0x157434083b7010e 0xede2b2898d129e 0x15763fd81991181 0x157440f46818056) (w 0x1a9e22085808abb 0x7dc1f68a8d1a71 0x322c0b343ed83fe 0x1ae20b3cd031e92)))))) (q (q (q (q (q (w 0x1ae60c981d11916 0x72c09580d3072d 0x24e235cc1930d72 0x1b6e4628893158e) (w 0x20047568859118d 0x59c0e586db0c02 0x1b444a886f50e16 0x26a40c98a550d72)) (q (w 0x8141a88039010e 0x2a042db8b7f010a 0x127428084ab0e2e 0x7dc0fe8285076a) (w 0xf0c345868d04ce 0xfb42c280990d12 0x9a435585810d4e 0x16040ff85d104ca))) (q (q (w 0xab44e1871682cf 0x1aac35383ed02ce 0x161404c86890786 0x112c13282690b02) (w 0xf241db40998b02 0x2640ff89fb0a9e 0xcc401740998d12 0x4b417a812682cf)) (q (w 0x4d46e487ec825b 0x2c72156cdbb1146 0x2e2c0c243ed9422 0x1a9e2858e788a03) (w 0x1e8a35cc4df06cd 0x1f423c7c8830346 0x238445d89011306 0x2f8423487ea8ff7)))) (q (q (q (w 0x20940cc880091c3 0x20a426f87c0929f 0x81c38c86c09307 0x124416f802d017a) (w 0x29436381110226 0x137c0c48c070da2 0x543638112805b 0xf140c4802d0da2)) (q (w 0x5619a84df01aa 0xd8429085e71d31 0x1b3c37e8a3b0eda 0x1fd4156839708ca) (w 0x1fb415c87ff0fc6 0xcc42f18654805b 0x1b643bb8705071a 0xb8c11f82230d6e))) (q (q (w 0x3d0c1b08dad0622 0x1b4437e876d0dea 0x1f943fc83970d9e 0x1a2c15687f50d2e) (w 0x200c15c87ff0fc6 0x2f02052c7ed0d12 0x81e39289f500a2 0xe7c2bb816f0ae9)) (q (w 0x1b2c385874d0742 0x5be1ba86cf12a2 0x269a111c62b18d9 0x2cea16fc1930b0e) (w 0x269a171cd230842 0x3e9a1c6c193189e 0x2882248c3bf1582 0x131a2f3c2cf015e))))) (q (q (q (q (w 0x1fda32ac47309e6 0x390440d46c78356 0x3cc41d46d99116 0x9f4049470581d2) (w 0x1f965af8afa8eef 0x36fa3fcc221160d 0x263665d8d23045a 0x209211dc23b07e9)) (q (w 0xfd646387b70346 0x3e323c7c78f101d 0x284646087a7086e 0x68c3cc87b1086d) (w 0x295a508ca11033e 0x1cc41d4a57885e 0x14860a08520951b 0x2b1e41d8e5d1c21))) (q (q (w 0x2bee3ec86070fad 0x12ca10ac6910429 0x2bf43de4b1d89ae 0x1f5a57ec7ad0f76) (w 0x2d4e22587fd1e1e 0x85604282151e51 0x20a25c5c0851e51 0xf0a5cac7df033e)) (q (w 0x10645bd4bdd8d22 0x1c9c3ed441f883e 0x14a2603c825110e 0x21454045298b86) (w 0x14a60498db90a52 0x30be637895312bd 0x23e2294c0850a51 0x39cc47c499d933a)))) (q (q (q (w 0xeea636c60b1042 0x1a042294c7d9582 0x64c11085890b0a 0x365c0ca84f91c0e) (w 0x365c2268e0688a7 0x64c0ca84f90b12 0x8846cb46819b2e 0x1dba666ce07032a)) (q (w 0xacc16586bf055a 0x1dbe0c985888d7f 0x48c18f4d179b2e 0x345c59f84270136) (w 0x39c2268193059e 0x6546cb8e070fd2 0x29f40b24d398aba 0x46c09186bf0176))) (q (q (w 0x21ac390809b08ca 0x142c58384270902 0x345c6668b3f0a06 0x11343408ca30326) (w 0x95479987e901ce 0x381c0ca855d1b2e 0x2ac69c8f790a5e 0x381c6cb855d032a)) (q (w 0x2a340cc875a8237 0x381c08d807300da 0x48e03c8a828237 0x2bc20b2c5150125) (w 0x8e42ea442783f2 0x1c4c68942398b6e 0x1ffa240c739142a 0x185c34e45038c02)))))))) (q (q (q (q (q (q (q (w 0x1dc0d84515873a 0x161c70f85848c2f 0x183c30a87528d03 0x18564ec8c6e8c1f) (w 0x1afe3da82991189 0xefc1f284c31855 0x2f5c5d08a43179a 0x170c6a882e309e2)) (q (w 0x361c6c08cba87cb 0x1c863a18ca08987 0x2fa23a9c82d1941 0x27666578ac1129a) (w 0x1a1a541c4f70b11 0x257a2e7c5cf194e 0x3adc4834a8d81aa 0x97c7248e2c95e3))) (q (q (w 0x209c55785dc97d3 0x1a4434b88231492 0x29261408ca08bbb 0x24e2615c00b1545) (w 0x180449f4ca78c02 0x344e0438828999b 0x84449842418482 0x1da268bc6070506)) (q (w 0x73479b4d3980fe 0x315422b8d4e9b03 0x334626b8cd088af 0x354649833516cd) (w 0x153458c8b0696cf 0x13a4648454d8142 0x273258cc1b9067e 0x1fa439744e189c2)))) (q (q (q (w 0x73c648c0ab1c16 0x324e76088ee839f 0x20403d8f7b1eed 0x287a6c8ca1f037a) (w 0x1a344a24dbb810e 0x380603f8a1e9b93 0x1d5a704c3a11191 0x3a166e28e1f96c6)) (q (w 0x2afc3ee80e911de 0x232429a87971286 0x1a4c1b7894511fe 0x31c4057836d0d1a) (w 0x1804042893d0e96 0x24dc0698a1f125e 0x82c150829e957f 0x9ec674429f8b8e))) (q (q (w 0x3a144a185c31976 0x23fc524853511de 0x24f434689450d26 0xf0c069892f0c02) (w 0x209c55f8247126e 0x380450f8f791b76 0x3ade300893c957f 0xa6c2f48d8d0d41)) (q (w 0x1b3c1428a270c4e 0x21c4138189138e 0x22c49e844b1192 0xdbc4a2892f0c02) (w 0x24841b6868d0d26 0x24340698f79143e 0x31c449b83c3157e 0x3636700874b015e))))) (q (q (q (q (w 0x161c1dc81190a25 0x189c20e877f15aa 0x112c140827d1976 0x1804524893d1a42) (w 0xf0c55f890d125e 0x287c6c68247126e 0xc3a55fc0210d1a 0x6244134d8d866a)) (q (w 0x24f2700c0d31ef6 0x24dc66b8601053e 0x3c3650f82470786 0x24f414f829d19ad) (w 0x287c1e189370c02 0x38261428e089e1f 0x9142f886e70ecd 0xfc02b83fc848b))) (q (q (w 0x5c41af851f04a2 0xfe36586fd1476 0xbfa02bc4df1a3d 0x61c41341718696) (w 0x250a128ca1f010e 0x225c562833105c6 0x1aec12843fd8916 0x23241bb835f0e02)) (q (w 0x1b9e53a893c8d97 0xe7c19383fd125d 0x1c2c70488c9143e 0x30aa1fec35f0df6) (w 0x3345e0868b1b22 0x13a426b87dd11de 0x15e426788491286 0x2b04042890d1846)))) (q (q (q (w 0x10d4497844b0892 0x2f223b3ca1f1242 0x1a2c49785f30b66 0x1d9c31386291e36) (w 0x297412889510e9a 0x1d9e464836f143e 0x2b0461186630d55 0x335c490861d0892)) (q (w 0x187650f82a1053a 0x36a44a18167112d 0x190c17b865f05e2 0x59e50f86ab125e) (w 0x59c6118acf125d 0xa7466b88c91242 0x942567ca1f0542 0xe8c615c70b12a2))) (q (q (w 0x24bc4e18897158a 0x2b3c30d85f30786 0xa144648a5d0c3a 0x287c1fe836f0ece) (w 0xff6365894506aa 0x3b9a365cc230d55 0x3e0a562c1f70462 0x3c344974acf868a)) (q (w 0x225c5678c7499af 0x34c06b80e30fba 0xd2c73c4acf943e 0x133c6a184d71286) (w 0xbac5104d1f8ae2 0x2e265c48a1e9b23 0xb4a701c5c31c05 0x84463c4f0d87be)))))) (q (q (q (q (q (w 0x2f0420d896e9e6f 0x2ad666c8ab50866 0x287c0428f710e95 0x3cf634588fe99b3) (w 0x29ca7a1c32f1191 0x5dc5ef8119022e 0x2fc12f826102fe 0x23fc03f874b049a)) (q (w 0xff409981411006 0x3de44908abf1162 0x24bc0428dbb104e 0x24dc300893d143e) (w 0x11243124117847a 0x5fc47f8bdf0b8a 0x97c13182610282 0x2484458824d07fa))) (q (q (w 0x3a12130c23d1ef2 0x250c29a88ef01c6 0x380c44b88ff1492 0x1a345108693128a) (w 0x2fc1308cd7058e 0x24f46dd88271ef2 0x45c1e189370c02 0x287c49780850e96)) (q (w 0x4d43d088ee84c3 0x3de450f88ff1492 0x24bc1e18dbb104e 0x347c5c98cd08b8b) (w 0x171466c88ef01c6 0x225c23085471286 0x288405d89451c06 0x335c16380c10d1a)))) (q (q (q (w 0x24f46dd88271ef2 0x1d2c08b89370c02 0x200c50f892f010a 0x4cc1fe411784c2) (w 0x98440181171162 0x24f46dd88271ef2 0x1fc11e89370c02 0x387c2bc4117943e)) (q (w 0x209c06b8f79086a 0x2dd444b42619b76 0xf044b28d9d0b72 0xa040c485b10da2) (w 0x35c1308b3b1286 0x209c2b88f791a86 0x180449e83c31b76 0x287c49787dd126e))) (q (q (w 0x98452488ee84c3 0x287c49783c3022e 0x1bd47a1830e822f 0x209c06a89bb0da2) (w 0x170c1a642619b76 0x135c5a545c59676 0x2b0449488ef1712 0x1e867bc8921086a)) (q (w 0x29ce4b28e8d1191 0x29cc4778ab50c4d 0x225c04289210da2 0x29ce2df8a1f0422) (w 0x38044778cd91d8d 0x36ec7bc8a73107e 0xf0c2e289430f42 0x81444b82610fba))))) (q (q (q (q (w 0x844042807f0e96 0x24f44978a1f0506 0x284a130c9370c02 0xf045c484d701c6) (w 0x98464f85b511de 0x84444b8dbb104e 0x287c2e289430506 0x24bc49b8601127a)) (q (w 0x45e08b82618786 0x23fc4a28d1f1a4d 0x22c40af868d19ae 0x23bc130823d07fa) (w 0x9444a8874d1876 0x287c6b180850e96 0x24bc08b81311ef2 0x45e49b8601127a))) (q (q (w 0x3c3c2678d1f1925 0x180449e8117125e 0x9fc6504251926e 0x283c67784b884c3) (w 0x3de413f81890da2 0x9844778acf04a2 0x7f450f83c3157e 0x36ec41381171e1e)) (q (w 0x1b5c2bc4251925e 0x1c444fe89d70a7e 0x16e21fecc7306ee 0xf0429781670c36) (w 0x251425c85750c3a 0xddc52e8a0f0e9a 0x271c368895106de 0x347c567827f0312)))) (q (q (q (w 0xa146dd88271ef2 0x24bc78781fd0786 0x24dc300893d1192 0x9444588117143e) (w 0x9466ce872082cf 0x24bc0b3826111dd 0x45e50f81170786 0xf0c50f825111dd)) (q (w 0x30420b3c8ef0796 0x13dc6924251846a 0x59c1538ad48c3b 0x1b9c4908117121a) (w 0x2bd42bf8a468f43 0x1b9c1538c550f42 0x23bc08b890d1242 0x21c431342a782ce))) (q (q (w 0x59c4908af50afe 0x2b544778117121a 0x45c486892118aa 0x2afc34a47a191de) (w 0xf241df849b098e 0x1e84586885d0e5e 0x23bc08b890d1242 0x59e37382a702ce)) (q (w 0x3de41988c2b073d 0x1142068244854f 0x1cfc4ed851f04a6 0x2d7a122cc730e16) (w 0x2e22129c72f13ba 0x59c6ee870b12a2 0x10dc40143c9912e 0x254453a8b4f127a))))))) (q (q (q (q (q (w 0x45c4868f791242 0x250c3538eb6881b 0x1c2c63783270662 0x38c1e487dd081a) (w 0x45c4868f79112e 0xf261bb893702ce 0x35141268a671d6d 0x24341e482110506)) (q (w 0xd5449b8a1f022e 0x1b9e2e18dea8793 0x3de40a08767054d 0x250c1e4894506aa) (w 0x243453a893d0dce 0xf244a28f3d022e 0x16f42178f1a854f 0x24f415388970422))) (q (q (w 0xf0c50f835514ea 0x1c2c17486b2854f 0x254414a829112ca 0x2cdc4b187b90da2) (w 0x38c19880791712 0x1d2c04e8f37112e 0x37ac042807f0b7e 0x2afc7bc891f10ae)) (q (w 0x1b9c4a182a71162 0x45c4868a1f02ce 0x209a153c9371d6e 0xa9e46482a71b76) (w 0x200c46483891b91 0x23241428f79138e 0x59c78781fd159e 0xba61538dbb104e)))) (q (q (q (w 0x1f721e4c9510311 0x3de417481cb01b6 0x23241428117121a 0xa9c78781fd159e) (w 0xba66dd882702ce 0x72c3858a5d1c11 0x22c45a287dd081a 0x45c4868f7905d2)) (q (w 0x7f456788c9050a 0x209c0b382a71e1e 0x35243ee42e99b76 0x1d2c6db8b23064e) (w 0x34f430d894300fe 0x225c10889c3095a 0x3c3c49e844b05d2 0x45c4868f790c02))) (q (q (w 0x24dc1e18167143e 0x3b92174c8c9054e 0x243475b844b1976 0x24dc0b384af022e) (w 0xf0c1088c4505d2 0x1fc3a54167943e 0x12b40b38f0f1646 0x59e15383c3143e)) (q (w 0x31ac20e8f451285 0x27cc2c384cf191e 0x24f40fe844b139a 0x3de449086011e1e) (w 0xa9c49b8117121a 0x59c44b82e91192 0x17cc5794117925e 0x264c45d41678766))))) (q (q (q (w 0x8e42f68d9c854f 0x219c1e1848b0422 0x19bc30089c485d3 0x169418082e9081b) (w 0x9f46a683c3118a 0x1032174c8670422 0xf0c46285a50602 0xba61b482e88bdb)) (q (w 0x1a4c26f82a71199 0x22e446587cb0d1a 0x339410783430682 0x2b72153c3270492) (w 0x1d2e12681f301ce 0xa439482a7009e 0xf041748a211b52 0x84408b83c31b3a))) (w 0x153c5ed10ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1139547611097399454),(6,15436873824),(7,1026919682631073939),(8,657604719695413264),(10,20106642457449452346293632247106052113),(11,14362787926),(12,103375185313602399407587400),(14,136904701649097),(21,1013431425616298014),(22,36225235804561441511615714346810966038),(23,596758433233301089616807788576),(24,995394484165582994),(27,1080925489729904671),(29,515043509127709532471063355532),(31,567608602161276513951392656056229189337105),(32,52174349017582079009859655311515041832),(33,156547503123621811077211596800598703620128),(36,544755279439118145865691332752),(37,111611974123661),(41,1035928528602734689),(42,14832722075),(43,12618117929805699014681),(53,136904768463029),(56,9187523502580377649304),(69,1040455770481967273),(70,8486322025807343861928),(71,564566249851307184059699069073),(72,11806208973589243486237),(73,1425454),(76,9335065929974877135021),(80,9187564041576979857568),(81,1121530462734835865),(82,626453880758888218428386279446),(85,1026944424863801489),(103,544757696257681158551681302668),(104,1139536065151099033),(109,19647073926776208520060950),(124,968361341193633816),(127,824246153117777944),(129,968374536809668746),(133,14564114486),(139,1982578),(141,824245603696648223),(142,1008889889078911009),(143,1080965077921054895),(145,1187953),(146,564567458592767445992035500180),(150,7969808679346279465096),(161,76473487377727441545355410),(170,1089987120515678387),(178,127558852075566),(179,9335169526511208890573),(183,390660774542806199975480254115423709274138),(184,75264635128894884081246356),(185,1121499123834839191),(186,557138306314228841378277933192),(199,1080966727188471920),(202,86871888822305),(205,6899798441129268748321),(214,8264852999535111446559),(216,123155772473377),(219,648571676950536217),(223,8412728726285641293969),(227,8412728728488221335697),(231,1085492869622603921),(233,8892271984371414827160),(237,10847144907794660253702),(238,262473513392659557448776220682),(240,11843327642267988451354),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(247,940939006552453628518105317402),(248,92918531571846),(249,95117554827398),(250,99515601338502),(257,194620672491619),(259,127008090284240),(263,64986515114354248252702858),(266,12550856839),(267,819750800968704134),(268,1035928531555958934),(269,1302574),(270,1035927981531652230),(272,123708548259985),(273,9298280541962477576307),(277,1121530463137489065),(284,9150666051479267647654),(285,128102769434758),(288,1116994970222682142),(289,1085468127255675049),(290,1393949039022681677936019624959045249339228186),(293,95669055742090),(294,102266125508746),(296,127006882013353),(297,72846193360510443337285789),(298,1139536065151049873),(299,55012028466727876987764790),(300,1035908187906162735),(301,517249969260297448407461202620828797698114),(302,1139547609419407541),(304,1040455773166379183),(309,623988277582909994478114914452),(326,6530440166857433669658),(327,9335174022963675136160),(329,123616834470152191827386402),(331,93696068076206599713513494),(333,68915745429563624255717533),(335,1085494518957334697),(339,8929264563806135648302),(342,8043618172539943247899),(343,76473745650164372365648081),(349,792357796619683900137452863518),(350,282280554095039643588122443794),(351,11289920815357093109778),(352,8855446079355061403737),(356,1044962122311000233),(358,86447494099215538185011232),(360,1089973376620331187),(361,277330306866150144393750085666),(362,16644882552),(363,1418683914360455199),(365,71946777714159531832689697108019986472),(367,990906277835178017),(369,1121528813870227632),(370,1013428126947156118),(371,114859759342597481028821024),(380,1085491220019650705),(388,14362820694),(389,121509995192518),(393,136351858450599),(394,96723363809133163582980128),(396,616567892340979451651708567686),(401,1121499123901980838),(405,123617129618052973334986786),(409,123314123386405015691821122),(422,127558852821201),(435,1020135437826175646525613670425),(445,36574286124867380446691360),(453,8892357587952868188364),(454,72846193337987496190017569),(459,86446239720617418101612566),(471,1008927827197239452),(472,14794739153262386675778),(475,139103657795805),(477,9150670554528602521798),(478,8929264565456209174663),(481,1982691),(482,2066283061724913590297),(484,227051298873366),(487,2398342468350616248337),(488,1040455773166362759),(498,9187573055923462791344),(502,10588976081698453446681),(505,56826413324833400894414988),(506,1080950781652107297),(507,8855279414832968810608),(509,12765628834200420605963),(510,528139004677211781937263213393462801203217),(513,8302021236950171861131),(518,75263970681273222359859246),(521,4612122915974116999197),(522,29319808829440772280672285),(523,8892375604000712237256),(526,138554371711148),(527,14832738439),(531,131953543487632),(539,1085492869622636697),(542,309519165554827392302450991121),(543,8929061902373466005673),(552,9335174030110903509197),(553,968360791773462561),(555,72846193360509346443264160),(556,846816880043695580120248672326),(561,2312442299146564760276648040136722),(563,136904701657289),(564,1288077325875019807),(565,12470404365078758055954),(566,282280555275775397087943393298),(567,12470512453668838203410),(576,849264650346164774728439889952),(581,1040432681274704047),(582,284755528844462396549617623062),(584,9187564041576107311280),(585,517249969341432039186687935647780430217282),(586,4612122915974116933661),(595,1094498969097773234),(598,127008761110663),(607,126458401448087),(609,75264524642111064458494120),(610,1121528813870399686),(621,76473745654661373983588528),(622,168796671290074395025922142542957067337753),(624,1085491219214500000),(629,2434136767347830231678982132613144),(632,1121521666105204940),(634,9335079445721964552407),(640,27808651527870649867649046),(641,10469908508),(648,75264524642103368145567896),(650,7708107968795989421022639869624376),(656,12765556771658043711519),(658,133055739748507),(659,837768498281513018),(660,16711606407),(661,309521584070535900715809177632),(672,123314123386407213708361757),(674,86742825904327641916506138),(676,75264118800225148891431116),(678,9187564041576979849376),(681,309521584070535900715808981017),(682,66196547657538609962229900),(683,1117027414004408500),(685,103916131229862),(686,125904685858849),(693,41875225666782005104206695762565955729),(694,124829265238709666251997271),(695,1121521666642092241),(710,1621353595046060072),(711,1884387),(712,111834013960417611940257874),(713,136355079839911),(714,9335151509361906786461),(715,936857585822449803),(721,1139547611366039761),(723,1085492868750590150),(726,1288061931168718877),(728,3247018808625517027353),(733,1080960127635341424),(736,13282160193960348811304),(738,1121528813870399664),(743,1121528812863619241),(744,125359426797777),(745,1117020816129196200),(746,9150666051479267508390),(750,8458378879505343916514096951517214),(751,63145348290970494991996903881921765402),(755,8966158051953823932563),(757,1121523315305160857),(760,13429734148749316948012),(763,9187564032779745624237),(765,138554573168812),(766,131957301805228),(767,9799082030),(775,37783101264017565484982304),(776,36574175444400737622622240),(777,36574286205931623916429337),(778,13023964301730452537376),(779,123155973898273),(782,8855486617803384610984),(793,111829918476942290041921591),(796,8043465012764586795031),(798,3394610782210772688922),(803,13872496542212319518776),(806,9150675063626660593879),(808,13724918087124272185396),(809,2515308503280075497729613917339700),(810,1094492921246458006),(811,1139547611231748280),(818,1135043461982863577),(819,1135043461982863540),(820,1117027414004367540),(821,1135041812513849524),(822,1117019163707097185),(830,133605092679827),(832,1026944424863858841),(851,9187564043226247004313),(852,9335174030106943537182),(854,14351864145614343323654),(855,11843201539279130345503),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(858,15089733908562725388294),(859,15089887040847405711394),(860,1020135437826175645975857856537),(861,3514655),(862,3547451),(863,79172421369905),(867,8264843959344669401113),(868,10551929440923711389721),(869,76473561164708135369670813),(870,9187573047676252905653),(873,1121530462063755417),(874,3547423),(875,117269494288329120636485649),(876,4543710409148386094868209466605594),(877,11807033199944372977696),(878,14499591248083033849922),(879,4125806661722910743014263376384913609589063714),(880,720663362091032723),(881,3186983),(882,118761685672083),(883,1121528813870391472),(884,3383599),(885,9298280542513306992820),(886,3186995),(887,1080960127635374192),(888,8265127720761850642528),(890,3449143),(892,3547447),(893,3383611),(894,3416379),(897,14020088512500852293692),(898,968358042658750528),(899,9150404784419448447030),(900,711649014735487006),(905,3547457),(906,68008497545426953695215750),(907,1966310),(908,3187015),(909,8855405529915917942896),(910,19647258430245742634549270),(911,14942313105852063088706),(912,1040455773166420145),(913,1134992875118633051),(914,14497276039),(915,10551929459065653248025),(917,117570471193471488694116358),(918,3187027),(919,132505983983792),(920,2810177),(922,284755528881373903497283764246),(923,3514711),(926,116010826260627),(927,3383643),(928,27808651527885493341773846),(929,12215263399),(930,3514715),(931,40047212384116887434380128643958702106),(932,626472924402994984521878175920),(933,614074481362280256629311094918),(937,8523413693779313803432),(938,11437373169657520209951),(940,1080944184179867760),(941,702641815480746012),(942,7969822186296535220247),(944,1089990971155439762),(948,1116972981198831736),(949,3383667),(950,3416435),(951,123709555343393),(955,11879669806),(956,80273610948714),(959,138554371571884),(960,26296350451642499535708185),(963,1589821252104241226),(964,9187582063123053093072),(966,1878069771338743868),(967,819742003264143393),(969,708174245916458614943049252976),(971,5050916748228279694518374927663136),(973,711654512695713825),(975,176473763995674),(993,684627416971264024),(999,19647258389713345988214801),(1010,8412728721890346262685),(1011,1116994974383554617),(1012,1026944421978120337),(1020,8412728729038446862481),(1021,113648177610738079072419930),(1029,47153494035810483368894497),(1030,11678236702),(1046,100067236446375),(1047,9150666051479267909830),(1049,819735405792378934),(1051,837749804301860922),(1053,80273610948672),(1056,963869287847886934),(1058,981864992377716826),(1059,1008886590141939808),(1060,139104932995288),(1062,103371201321300479883870230),(1064,8892357563211104788655),(1066,7708108006276379231926934898696224),(1068,11806208973589243494429),(1072,1135006073687965820),(1073,819754099772031030),(1074,2535600816706162261670368614023197),(1077,1116978477548183583),(1078,29319808829438023770046493),(1079,12618090910408166268950),(1081,116009685147786),(1082,118761685704839),(1083,309514329630174497402702397472),(1084,1040449725516931207),(1085,1116992773347090489),(1086,41875550185327804406229248822024077342),(1087,9297978754048064987190),(1091,8855419042361449373723),(1104,8265105217604838694970),(1108,14430126215),(1133,12618662935181008764995),(1136,86444911419900391755874335),(1137,123155906756641),(1138,126035128903319903525101618),(1139,1008892086827352125),(1172,118211795427475),(1177,1670901989187977272),(1188,131951059410991),(1189,15435964432),(1190,125359158403281),(1191,8855148809891133005857),(1192,3383583),(1193,2629919),(1194,9335169526511208628397),(1195,9150621011629736509529),(1196,1117015865104793657),(1197,986375740105891990),(1198,9150666047626010296409),(1199,10551947470165694996502),(1200,1085492868750647441),(1201,2398328957551801262102),(1202,3449209),(1203,3088705),(1204,37781108803955435071840278),(1205,1085494515534741673),(1206,12654984380961251581974),(1207,1026940026482163865),(1208,284752808613717738307371589654),(1209,3247018815222586794006),(1210,3088737),(1211,309519768837001462063827255318),(1212,36574286124865180886564896),(1213,284752808613717738307371589657),(1214,8486484160886587252763),(1215,2892063),(1216,3088695),(1217,9150296712869919252510),(1218,1950108670390173727),(1219,8855148803293056737310),(1220,842261101920067731),(1221,127008090284179),(1222,75264524664630714949877934),(1223,11584825526706189361181),(1224,1026937276897755275),(1226,86441553801713007995387935),(1227,708131022280062442320593084447),(1228,1080949679992578107),(1229,131956428562528),(1230,313096002762565009300133821917569363476511),(1231,16108011584),(1232,16108011627),(1233,1288079525166710815),(1234,10551974509357860085791),(1235,123155906691105),(1236,16107651130),(1237,981894127019573334),(1238,11437526296992653131814),(1239,1666430276136091730),(1240,123709823385745),(1241,11806479192865622130736),(1242,819738700904136727),(1243,119861197480086),(1244,139101912785034),(1245,1288082823433150489),(1246,2629947),(1247,1445688469694595114),(1248,995363693812990016),(1249,1044962122311065775),(1251,2398346971950310744086),(1252,1013424278857834649),(1253,309521584070576447957808676896),(1254,132506252411040),(1255,968361891486449817),(1256,963850593868234838),(1257,16107618358),(1258,436899197002965021),(1259,3514721),(1260,73451135912689123448275159),(1261,37782916774043986778521632),(1263,19647110851797799735123990),(1264,819684821210177553),(1265,309521584070549411513952895005),(1266,707150362641645626),(1267,1026944420635943057),(1268,819740897712545809),(1269,2580767),(1270,37783211917454912755327005),(1271,1134987379708313724),(1272,1139536065151606993),(1273,139104395993248),(1274,127008023118026),(1275,123709823754400),(1276,1139536065151107225),(1277,1139536065151606984),(1279,1008893737504391264),(1280,132506252296390),(1281,3383607),(1282,309521584070535900715876286496),(1283,9187573055923462873301),(1284,19647258430258388293386262),(1285,19647073926779507122053142),(1286,2810167),(1287,3449175),(1288,8892344039765488967711),(1290,3383639),(1291,3088727),(1292,10588822942266880737311),(1293,1292563332980850710),(1294,7896026205551691227270),(1296,1040432131183337622),(1297,9150593984536427307062),(1298,2892119),(1299,3416445),(1300,14315123807345938333762),(1301,117570471175457090184601610),(1302,6899793937529641377825),(1303,10671505472),(1304,824241204979908742),(1305,716156463526002742),(1306,18136064262251954405949466),(1307,986406526632845459),(1308,9335137994166656278737),(1309,3416411),(1310,2842967),(1311,41875225666765077449196669880588877850),(1312,12765664863547799822362),(1313,1139547611231748312),(1314,1135034664882667692),(1316,1040455773166362795),(1317,7674737343057508827270),(1318,68917073707744515891708064),(1319,8117409665079062012051),(1320,1059731987518848873676346228762),(1321,4464634531228745654297),(1322,16107421726),(1323,1044962121170215087),(1324,1135009371148263485),(1325,38219077793270734001204855832526061600),(1327,102810176348224),(1328,12482723887),(1329,12483674170),(1330,981904030141407378),(1331,1085491216999882918),(1332,9187564042676491477209),(1333,4543799548086983461980589080707103),(1334,1089990971020722311),(1335,9334975834338937225364),(1336,972895731307700371),(1339,11806461178467179749408),(1340,8486340030308973068315),(1341,16711983288),(1342,842274297670213779),(1343,132505715417264),(1344,1966254),(1345,1121520016703488160),(1346,12618090910408166268998),(1347,15033172015),(1348,15033811040),(1349,1135030266030686301),(1350,86441553675610017862246425),(1351,94905289007702009469853725),(1352,11806208971939372072977),(1353,36574286124867380379582496),(1354,968361341596418201),(1355,136351858475181),(1356,833263249520951440),(1357,37783211994006760236449824),(1358,37783211921949166198521888),(1359,309520072027714081350872203293),(1360,3039543),(1361,4462669911486872341406305186103435),(1362,37783396497499936803749944),(1363,4685689757393953241241532473016346),(1364,127558852731046),(1365,1693481561117065272),(1366,13872496542762679066649),(1367,9298275992726473170974),(1368,8117414157133615882380),(1369,986375739971518528),(1371,136346555850807),(1372,571996609764109550677930729494),(1373,136349642858551),(1374,9150404801458388541468),(1376,132506453704913),(1377,37782879880561336984756250),(1378,1049440979571302569),(1379,9799024704),(1380,819742001720664094),(1381,11585073225236054728730),(1382,1103514963975757970),(1384,132506722107501),(1385,132506722107441),(1386,132506252443864),(1387,12214255663),(1388,1693481561116835896),(1389,1080959577744744497),(1390,136351858401432),(1391,37222846517226809697148522232261279888),(1392,711652309847171095),(1393,8412728725738905321619),(1394,9150409306712719835270),(1395,65289410557456870878118033),(1396,702630265642000443),(1397,3210102802481504583711),(1398,2398346975798534291481),(1399,132505581199499),(1400,8486511163792654278743),(1401,9150670557827942711496),(1402,1026944424662982860),(1403,851282596235452572),(1404,76473450457222097026097367),(1405,15436283928),(1406,7505115550092362133623752429551632),(1407,1121521666642092236),(1408,100065357209654),(1409,1860004240370647062),(1410,9298276025712023183453),(1411,1026944424931451080),(1412,309521584070549423609117614102),(1413,113643639274792352479641625),(1414,8892371100401353335003),(1415,1085492869623087313),(1416,9298280542513307254996),(1417,123709555318944),(1418,74961702832842558600904856),(1419,1013430875927601309),(1420,36573585072016539659739153),(1421,1013412731167121555),(1422,12618117935304398225478),(1423,11806479223652350337056),(1424,284753715345052498618726211606),(1425,100617461899411),(1426,9187505493132287672477),(1427,1094475876803010707),(1428,9187505493131415257245),(1429,37781330205426611837419537),(1430,1085497268072161446),(1431,1292566082363932698),(1432,1035948325181456589),(1433,1121520016703504534),(1434,170976205856790),(1435,2066283061724913590294),(1436,11806479192865420607517),(1437,1121528813870252208),(1438,29319698144468883111936022),(1439,1026944424662892697),(1440,132505110650929),(1441,113647919311233919278841905),(1442,292764215570325529),(1443,1135039612819579088),(1444,8043492038211044360221),(1446,3579064711049474465818),(1447,10551803340134145040406),(1448,117269494144196338226946082),(1449,8892366595144202551320),(1450,127008023134358),(1451,12765709902292852490266),(1452,7674737343058112921744),(1453,29319845736440270149648410),(1454,35063091961364546388115530),(1455,1026944424931295389),(1456,101167352111270),(1457,238046415151126),(1458,103370832332375810365915223),(1459,36572035410387666330664985),(1460,16926990841650492131721238),(1461,29319698112917294823981078),(1462,26599578080272879938953242),(1463,1085494518957400233),(1464,1117015867454570701),(1465,981902930227069129),(1467,8412728726288929980573),(1468,29319808829428677921341469),(1469,13960298631),(1470,132506252296327),(1471,127008090284242),(1472,1085491220019675281),(1473,1035945575999684808),(1474,12987485177736650776608),(1475,1121520017039089872),(1477,1884295),(1478,1562802403186180128),(1479,10551929453568162258970),(1480,15436529718),(1482,9150296712871999447073),(1483,1121523315976634537),(1484,1085494517279613073),(1485,1121523315976364201),(1486,1855536378965327952),(1487,127008761045127),(1488,1121530463808970968),(1489,1135039612819472587),(1490,12765561280205473407007),(1491,12987052816778589241376),(1492,614085967264501865862003212471),(1493,36574286156395326617550880),(1494,292764215704543257),(1495,1121530461929537689),(1496,1139543210836074669),(1497,1697892797673570336),(1498,544755278406032920444406988938),(1499,123709354016928),(1500,1585381974309797920),(1501,1121528814205984976),(1502,1292661194280861752),(1503,86441553801710807428620317),(1504,1040450275607920774),(1505,15101206702),(1506,34759975017706602023346201),(1507,72846267147485091458515120),(1508,119860727742662),(1509,12765709898993713274909),(1510,1135039612819472588),(1511,1292583126337929242),(1512,1012721393541574235948188950538),(1513,123617277192009961460531234),(1514,4612172457219889520669),(1515,9187573055923462799573),(1516,11806713413031996907552),(1517,1022417731398590602),(1518,1859771),(1519,1026942225773822109),(1520,1288079523354763293),(1521,123708816728209),(1522,1121528813870399703),(1523,1085491220019667089),(1524,616566985941785177053134708909),(1525,596758433233301074223644999712),(1526,5050894460773731803735194545209366),(1527,188030850195478),(1528,1121528813870309581),(1529,127000640020519),(1530,19647221536757595215470614),(1531,14631510217),(1532,8929264587446643253417),(1533,114852565067372739238002739),(1534,1544770410074472480),(1535,284744042757759830836367278102),(1536,9298167939323516395550),(1537,1013412731167154326),(1538,6899875013319594303622),(1539,5801363423756554793225886947270721),(1540,132506990280849),(1541,97025189417681388663668792),(1542,14462751814677760114728),(1543,13651113095330674655303),(1545,4381495706021261461097490666356870),(1546,10551929440373620023313),(1547,710650428004830577800832614425),(1548,1035947225669828810),(1549,13651153631026661310546),(1550,931039717331005828323848421448),(1551,990912328639242394),(1552,972895731106177177),(1553,1139536064882999453),(1554,1558357077675171922),(1555,8929206035155875692742),(1556,1085494518957547718),(1558,8117553798962190958742),(1559,309512515282083774287235506198),(1560,64383048328715367900954771),(1561,111838699131638170830815282),(1562,132506990485703),(1563,132506990485680),(1564,1121523314298642585),(1565,127008022683795),(1566,1085497266528428177),(1567,5829873719072537124887),(1568,819708462119526425),(1569,299610809352780439751368302624),(1570,127008761258150),(1571,132506989699153),(1572,1040450275608019079),(1573,29319845686869884500394006),(1574,1040451375120122060),(1575,8892357587952868163744),(1576,27808651550416138681237526),(1577,972895730300936330),(1578,8892357587952868188320),(1579,1135039612752363721),(1580,1040450275608092807),(1581,8412728727938801524939),(1582,70126220951324129169359015),(1583,8929061901822569136274),(1584,1135044011469701289),(1585,1121528812594897041),(1586,12214657078),(1587,1121521666105114777),(1588,11806461178465904492561),(1589,623997044361412295409798979784),(1590,569518310358178036727345963040),(1591,11806479192865622130720),(1592,98416425255046),(1593,11806479192865622065184),(1594,1040432681274695830),(1595,1139547610493149365),(1596,842273746773524627),(1597,1121523865665069209),(1598,74962293182703810087911622),(1599,100059182383134),(1600,12654903332112488210463),(1601,11585037204685372932122),(1602,8523413684433464967302),(1603,596756014607177867081553363110),(1604,11806208973588706598929),(1605,963870386419859479),(1606,5050916748228279694518374927654944),(1607,1135039612752437449),(1608,8892357587948841148561),(1610,1932097572362125344),(1611,1121530462130856089),(1612,127008023134231),(1613,8265082650124920168495),(1614,968376734960574611),(1615,127558852821207),(1616,127008761372838),(1617,14362001441),(1618,9298280541963282972876),(1619,16643981425),(1620,8523413693779313803398),(1621,15369437304),(1622,11437499272096421175334),(1623,1040453024588947664),(1624,10201391128),(1625,15503999111),(1626,96718677547955175890878481),(1627,963870386017198219),(1628,968375087236817043),(1629,1121528813870399654),(1630,1026944424595423389),(1631,626467483757213892972176343244),(1632,9187573055923462873261),(1633,1049465171377447046),(1634,309519770017737200168606105631),(1635,136905372827849),(1636,12617969311018801094687),(1637,9335169526511208620205),(1638,136355548954731),(1639,8855274911783164182555),(1640,106390084357094681826557981),(1641,10603585566),(1642,3209985700644520198175),(1645,8412526042313250930856),(1646,284755528881373903497283764250),(1647,56826413423925238221193367),(1648,810742502202261534),(1649,98967590600768),(1651,788217355762933793),(1652,1135039612819210412),(1653,824242854582894622),(1654,9187505493128194007185),(1655,127008760971335),(1656,995415378779332754),(1657,1121521666641600657),(1658,702645114417717281),(1659,8264857502583775559738),(1660,64986662602727998372716577),(1661,9187573055923462529205),(1662,8265123232005697019962),(1663,968361891486474387),(1664,1008908581313396769),(1665,136351656902713),(1666,7932924197847889428614),(1667,37782510941183411468107802),(1668,9187519004480523149459),(1669,74962256293718157952106630),(1670,995390085313699978),(1671,127558852501670),(1672,1026944424327389329),(1673,136351186878494),(1674,8892141388779454971934),(1675,74960153117167739621802091),(1676,15436333086),(1677,12483657899),(1678,102266997956777),(1680,1135039612752502985),(1681,1121528814205984944),(1683,12987070831177367224352),(1684,9335174027362191507637),(1685,131957033476281),(1686,12618009843414642122777),(1687,1121523315976298665),(1688,69521389070624137638641798),(1689,1121529362753708233),(1690,9335137994166656237768),(1691,34760011924705551143452694),(1692,1116988924654305400),(1693,1117015867252736089),(1695,986380138286637190),(1696,1008889886528970839),(1698,96768768655499),(1699,309521584070553915114117136413),(1701,1085491218744606873),(1702,1067455378080784550),(1703,8412728725739174199456),(1704,16175112368),(1705,8412728729038447386839),(1706,103916131229846),(1707,1008925627905581208),(1708,3357676757270472687647),(1709,127008761323686),(1710,824246703410618515),(1711,1094475325906346131),(1712,702614872478982169),(1714,1040432130981437511),(1715,824246153520562329),(1716,16175112417),(1717,11745247262),(1718,1121523862846480534),(1719,1116991675178483832),(1720,1094501717473943699),(1721,9298122849998177460310),(1722,925760),(1723,1135039612819472525),(1724,9150688575523980214422),(1725,8043492070650799120522),(1726,616559126079233723450562674832),(1727,8412728729038313152669),(1728,1026944424528289937),(1729,74962256293718160435437736),(1730,8412557571359201657000),(1731,1026919682631073959),(1732,9298249016208954138736),(1733,9150566931049000927325),(1734,11437526291493953937430),(1735,8486515703133926670497),(1736,8523229028602338467990),(1737,6899906541816393212058),(1738,6899906537418346700947),(1739,123155906789409),(1740,10403110942),(1741,8117540284311528013854),(1742,1040455772025577647),(1743,7784917850759610236959),(1744,75263934283211826116313222),(1745,6936818046012461760659),(1746,136354877866091),(1747,71636972226331059042861204),(1748,1040432681274720431),(1749,8080516174183870578843),(1750,11437499272096421175318),(1751,1121521114201645228),(1752,810742502202212376),(1753,98967590600810),(1754,1026919682631098536),(1755,828762948898177171),(1756,1884207),(1758,10552519497145680920607),(1759,75264524642109965081100456),(1760,96768767647783),(1761,963853886832238615),(1762,12987052816778924843040),(1763,1008905284121591904),(1765,86445058993852977741291542),(1766,7896044219949998620695),(1767,3247018808625449869329),(1768,810742502202146832),(1769,1035926881885814886),(1770,11437373169657520111647),(1771,123709823778905),(1772,44131105699797613446176793),(1773,1121528812326477993),(1774,11806208974138932191257),(1775,968367938397724810),(1776,16107962464),(1777,14027128969),(1778,716157013416132753),(1779,1932094271880691743),(1780,6973711533059362496566),(1781,132506722246832),(1782,122408351372412926619615298),(1783,123315045737123898500644930),(1784,9335174030110702100684),(1785,6863017558368784269427),(1786,130304208887976),(1787,126453636219014),(1788,16107405340),(1789,16643981359),(1790,15436791894),(1791,1121530463808970936),(1793,9298280541963484004523),(1794,1040455773166420142),(1795,86871888756769),(1797,123709554950289),(1798,1085491219751231641),(1799,8412728726285708402833),(1800,1105966),(1801,16643981415),(1802,1292624905967648790),(1803,1135030259721445407),(1804,96768768688167),(1805,8486470650642897944723),(1806,9335137994166656237728),(1807,194065950040086),(1808,235847391895578),(1809,4611951758295341195293),(1810,309514329630138465305336471574),(1811,2398328957551801262106),(1812,16912449583),(1813,188022327369750),(1814,8597218666330316988586),(1815,16107913306),(1816,1026944424864317652),(1817,792727003308638254),(1818,96768433111086),(1819,824246153520504977),(1820,1121528813870080169),(1821,11806208971389213605905),(1822,1425511),(1823,1425515),(1824,26296202859679909463449626),(1825,1138734),(1826,14020088509750865256508),(1827,1035945575999668363),(1828,1121528813870096557),(1829,29319845722928919699783711),(1830,16107003968),(1831,1425472),(1832,15033311328),(1833,2398346971400487747601),(1834,1589820698388586525),(1835,1121523314097250473),(1836,65590940765836210233147423),(1837,131956966441126),(1838,524335),(1839,309519770017737215563647942678),(1840,136905372278929),(1841,7505105637502890508614596360028190),(1842,1139547609419391129),(1843,139104395567249),(1844,9150404794861318774800),(1845,828762946549137542),(1846,9298239962829606625341),(1847,8855419025868774957083),(1848,596758430023418982762189094944),(1849,37782289463144991374442527),(1850,76171514199764864320585902),(1851,86742825899817444212711450),(1852,1121528813870317752),(1853,8043744286519219970071),(1854,76167713706561583562072155),(1855,20771215915288153484462613428554760226),(1856,871585958027008451779867836448),(1857,1085494517749383337),(1859,1080962878159519851),(1860,1022417731935420554),(1861,1121529912375025817),(1862,113643491624268673533354039),(1863,6973711525362110013470),(1864,1035951070201561121),(1865,1117015863494377505),(1866,74960116241692341310070841),(1867,1116992773749678110),(1868,111829881506892948957519927),(1869,1135039612819316912),(1870,1135026959979126877),(1871,15435563055),(1872,1035914782559707169),(1873,1139534415279661201),(1874,37782289463144991978422303),(1875,123155504037921),(1876,10552519497145815744544),(1877,10551974491763392094230),(1878,1117024661197946937),(1879,711652310518341665),(1880,9150422813660022513722),(1881,1966144),(1882,96718677800160054364004384),(1884,9039994594235728462039),(1885,9150593986187239162008),(1886,1022435325195247754),(1887,8117553796212875042955),(1888,127008090284182),(1889,74961665925842512922214550),(1890,1135039612752101545),(1891,8892371094903124000944),(1892,37781330205429360616488985),(1893,86446239585456102966550550),(1894,64986551913254707258335368),(1895,1040455771018895529),(1896,65289853522526062416937096),(1897,131951596757016),(1898,564565645203929936007949082760),(1899,1008923974476578905),(1900,80273610948655),(1901,4612122900030191558685),(1902,8043483056850581823504),(1903,64987511238522682488291475),(1904,16913318012),(1905,8264857497636711743584),(1906,74961702814824861019668632),(1907,837766299459616934),(1908,8855148809893817745441),(1909,72846193360509896332935321),(1910,6825588067638739984410),(1911,963853891262038105),(1912,8486484144393913065499),(1913,596755108465783079420752510998),(1914,842273747645841542),(1915,9298167937122211668057),(1916,15436562490),(1917,15436316700),(1918,15436824666),(1919,26297162157928486757777430),(1920,1040432130981806131),(1921,74961665921321318558793817),(1922,9150666047630171045977),(1923,9150593984536695742522),(1924,981871590654828571),(1925,968376736571383955),(1926,277330306866190676790396420130),(1928,8486322015906839584791),(1929,1121514518809354390),(1930,16107372568),(1931,8929174493463661822102),(1932,16108011632),(1933,8892267494516890919078),(1934,1135009371148230714),(1935,5829828728713110102049),(1936,262473513392673069347169959946),(1937,56825306493165181198278796),(1938,1876081),(1939,1884224),(1940,1884334),(1941,1884299),(1942,123155906379809),(1943,1008885488482263073),(1944,9150296712868308394014),(1945,1134992876326101023),(1946,123155503726625),(1947,8523238035801190350995),(1948,9187573055923462799541),(1949,1121528812863414441),(1951,65289927079803932852248712),(1952,1966127),(1955,1044962120432017454),(1956,96723215973969593341706272),(1957,9298280541963484373200),(1958,968376734893449369),(1959,842269349062525062),(1961,616566985831280376638730797256),(1962,8264961087019841667105),(1963,648553532928286745),(1964,1292580927314640918),(1965,132506722214096),(1967,1040451924875935949),(1968,127008090284170),(1970,66496823744058005491163275),(1972,15200680102428179562528),(1973,1040432681274703918),(1974,96722588789153246367678496),(1975,963857191877664907),(1976,1040451924875460755),(1978,1121528813870252205),(1982,37887480728195765903539943364824760456),(1983,123708548309145),(1984,10671497262),(1987,1012672734756945604285275889698),(1988,12765709902292852555850),(1989,12013920402),(1991,1121528813870391469),(1992,3210102802479893921814),(1993,284752505349182113926925770781),(1994,284752505349182113926925770778),(1995,15827824379233628250182),(1996,12765664862997775466522),(1997,9335137963375833579550),(1998,132503030800430),(1999,11437499272096353927190),(2000,1044962122311065646),(2001,1139534415279677597),(2004,9335174030110903435433),(2005,76473745654651475627057297),(2007,1884319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2532761 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x373a174c07f10cd 0x22e43e5881309be 0x7d407d80e701ee 0xa743d38ce305d2) (w 0xf0446585d50546 0x22c10882831b3a 0x219c15383c31966 0x23142d28301081a)) (q (w 0x214472642e98786 0xba463a8a2105d6 0x84446082a70506 0x3dd2153c8c510ce) (w 0x170c1a384c314ae 0x359425c42e999f6 0xba446584df0cee 0x25945078d75118e))) (q (q (w 0x1f2c0ce81890da2 0x22e406980e7064e 0xb3c33e8a211b52 0x21403f88131076) (w 0xa9c43388c1010e 0xb1442842e98f4e 0xba2162cda90916 0xe62174c86700f2)) (q (w 0x9fc049440d9c92 0x1f6465086090bdb 0xf0c3268ec70786 0x27d41ff84f70c56) (w 0x2bd427785d115f6 0x21471f47298faa 0x1d9e3ec8d710f86 0x64c3e58d0317d5)))) (q (q (q (w 0x1d9c30087db18aa 0x106420d8729022e 0x1f6457d89f50802 0x13dc3ef8af5099e) (w 0x1ca627787d50ba2 0x14f45ea81370e8d 0x163c253474786ee 0x1d9e04381d0894f)) (q (w 0x36a23d0c44b040d 0x1e8457d47b98566 0x386a3eacf150e52 0x1f763928a311316) (w 0x1f62401c5650b09 0x1d43e288278c12 0x1d608e87d31d5e 0x45a344c689022d))) (q (q (w 0x1d43e5468f8d1e 0x1eec0d2890e8f8b 0x153c65f41a59052 0x1f4426f89008a9f) (w 0x137e25c84bb08ca 0x20fe2af8b0f1651 0x13d670e84f518a9 0x352c70e89fb1dd5)) (q (w 0x2176348811690af 0x1aaa433c0d50fa9 0x1382438c5610be6 0x3543e448978896) (w 0xed41f48c7c9163 0xbdc35543e98ba6 0x22e662e85b68ba7 0x2963df8c3f0149))))) (q (q (q (q (w 0xade1bc82b706b9 0x370a1bcca1b08d1 0x21bc00b486790ce 0x243a460c4cf09ee) (w 0x14041fc85371de6 0x24fc42e84651f32 0x1b3c51d89390c02 0x23c444c80e3171e)) (q (w 0x384c4988c3b1442 0x20a4402890110d6 0x2d40ab814d02be 0x20a2464c131015e) (w 0x2f2a477c0870312 0x251c4808d8b17f6 0x814188868d0d26 0x45c14d8283100a))) (q (q (w 0x289c37a8691050a 0x1b3c36889c71476 0x226404388ef1052 0x23fe465836f124a) (w 0x271c1428d171271 0x232c47f80871052 0xb2c1b648ff86de 0x1fc04287691192)) (q (w 0xa7470c490d91fe 0x180437a893f0622 0xb1c6b788ef0da2 0xacc49c890d1132) (w 0xdb47c588ff06da 0x21469c48ff91fe 0x23fe47f88c9121b 0x8d41508d0f0e2d)))) (q (q (q (w 0x1a3452242358506 0x8d4105827f0462 0x2b04763420b83ee 0x23c43ef82611252) (w 0x24fc47f80e301aa 0x1e43dd86010346 0xd8c4658da91132 0x24e4349820b124a)) (q (w 0x384c49886910786 0x2e544f387ba846b 0x23fc0d1886b1d26 0x2d5447880e31196) (w 0xdb444c8c710172 0x384c49882351b46 0x2c003820b124a 0xd4211ac1831192))) (q (q (w 0x345a130c2cb058e 0xbcc6b7835104ca 0x82c11a826106da 0x243468989391192) (w 0xd141a08db48417 0x22643ef82cb0636 0x34c49280e301ae 0x23c46508da4846b)) (q (w 0x21c4148939046a 0x1da41058281048e 0x1a441e1807f010a 0x24c414f893e846b) (w 0x12ea130c6070c02 0x23c4480846519de 0x24c408b86931942 0x1a441e189390c0e)))))) (q (q (q (q (q (w 0x1b44507820b0502 0x293a11ac23511de 0x64c43581a504a6 0x20a4300893f046a) (w 0x1a441e182611b6a 0x9f403f80850ed2 0x91c49c808700f2 0x293a0d2c9250416)) (q (w 0xe3c06281771a1a 0x381c11ac1fd029a 0x15842a742538326 0x48433282fe84c3) (w 0x24c03c8e068637 0xd8e4638605068b 0x19967ba8f390985 0xd8c0cc8503129d))) (q (q (w 0x64c648436394aa 0x654703855d06c6 0x289c0f743639b2e 0x1d44da41ef9476) (w 0x3a1c6d9450381b2 0x20ec0dd80108abb 0x20ac4d988108d23 0x301c463486b9026)) (q (w 0x60421180489193 0x1e62024c2f505e6 0x1f0217ac79d033e 0xbd617a81b50346) (w 0xd723ccc46513d9 0x1021aec14106ee 0x10611382b90652 0x89e2028bdf1d7d)))) (q (q (q (w 0x45a32dc65b022d 0x18ac33446418c82 0x19ae315866a8cd3 0x45a1e1c62b0785) (w 0x18ec08b463f8c7e 0x18de31b81168c77 0x45a243c62b090d 0x11dc08b447388e6)) (q (w 0x11ee23d811688ef 0x1222242c62b0909 0x11fc08b44898c56 0x1a56315869488ff) (w 0xb42333c62b0ccd 0x196408b42d18c56 0xb3e16781168cb3 0x155a477c62b1599))) (q (q (w 0x18ac58845578c56 0x23fe3158c2691e3 0x45a486cbd7022d 0x2c9c08b491f940e) (w 0xef631583bc9243 0x317a492c62b1a65 0x18ac292492f8c56 0x24c63158d888a4b)) (q (w 0x193232bc657022d 0x18ac6bc464d8c56 0x24f63158eb8926f 0x10fa46dc62b11b5) (w 0x18ac78b443f8c56 0x25163158a6c9287 0x2fe20a1c62b0285 0x290c08b498b8c56))))) (q (q (q (q (w 0x26ce67d81169327 0x45a375c62b0dd5 0x18ac3b049b59982 0x1b3636681168ec3) (w 0x45a4e2cd71022d 0x276408b467d8cfa 0x27763158c6a93b3 0x45a32ac655022d)) (q (w 0x18ac0aa45e78bce 0xf961f2811682ab 0xa9a4fecd5f022d 0xb1408b42a78c56) (w 0x129e2538116858b 0x45a18dc62b0635 0x3a2c08b462b8cca 0x199673487a6822f))) (q (q (w 0xe823fcc7f90155 0x2664457424f849e 0x6de0dc81b6940f 0x64403b81450361) (w 0xcc46a34a138326 0x290e6828832943f 0x3d243ec8dff1da5 0x14f42ef4a0b9416)) (q (w 0x280c6d645df826e 0x23d426b8900948b 0x293e062817e948f 0x9ee65d827b1c05) (w 0x295e6a6861b0b6d 0xc6e2c0831b189d 0x1b364d9858f0d99 0x3c9c36783890f19)))) (q (q (q (w 0x3b8477d8d1917c2 0x37d452782531516 0x10742f48ddb170e 0xdac0f280790852) (w 0xf4c77e808706ca 0x1a4c12583b316f6 0x169c221804f049a 0x1dfc2d083b90836)) (q (w 0x7bc449478d84c6 0x2f8450f83890d9e 0x3464793853d026a 0x62250fcee11df6) (w 0x3c9c08580d5182e 0x3b0c39484cf1a32 0x2b405380bf098e 0x6941c68a1f02fe))) (q (q (w 0xf4c1078efd0f1a 0x169c21483b3083a 0xa0403c85a10772 0x1a4c1b58b7b03ca) (w 0x9341b4836510ba 0x13c125841b010e 0x29e131877f0886 0x1fcc0698a2111c1)) (q (w 0x222a1c6cbe10312 0x133c26b8a210b02 0x12ec5428aeb01a6 0x14f434d478d88ca) (w 0x1e343f988f31ae6 0x1b3c3688a27141e 0x133c6cd438d871a 0x1df43a7867119a2))))))) (q (q (q (q (q (q (w 0x1f8c40b853d0bba 0x21741c6882b155e 0x34c5108e7a871b 0x2a2c060831a8bbb) (w 0x289c507869b09be 0x17740c486cf0da2 0x240c4d588190c8a 0x37d45278253071a)) (q (w 0x292413d8ec5034a 0xf0c2df80a70b4a 0xd941b4808719d2 0x7941b5869310ba) (w 0x92c1e0807904fa 0x13c2d38b7b049a 0xee4221841b0852 0x17a42d0841d0efe))) (q (q (w 0x2894542404f84c6 0x29e29b84d71b8a 0x13c126c68d1a35 0x9342fd404f84c6) (w 0x218a027c263009e 0x149c1938349195a 0x1a345cb86851cca 0xc9c3ae424d8d12)) (q (w 0xae465680390622 0x3044168a2300f2 0x3c0c2ea81f51646 0x268a060c4cf0766) (w 0x934060425385be 0x31d2060c4cf0d12 0x322c6d88d3b0686 0x2a1426785810182)))) (q (q (q (w 0x34c06b86f5141e 0x5041298f910da2 0x22c52a8e2f08ca 0x2a044d4808700f2) (w 0x13c38b89f50612 0x1a8c352868b0d1a 0x2dec2fc86890786 0x108420d84330782)) (q (w 0x93615882828183 0x2a0438b80790116 0x17e406082050786 0x38ba060c689009e) (w 0x5ac0be42538d16 0x286c0c5416b9562 0x26dc30e845e8317 0xc244fa8ec1193e))) (q (q (w 0xae40c580d301c6 0x1e452a814113a6 0xa0c0438211040a 0x94c54087171352) (w 0x17f44dc81f704d2 0x1a2c346804f0182 0x3b9a060c6890786 0x1d2c141418b8d1a)) (q (w 0x8434683171a8a 0x9a64a686aa84c7 0x3c2213ecb611501 0x308c28e82df810e) (w 0x21c52a43178a5e 0x2a041298acb0282 0xc6e34689a90d12 0xdbc355807f0181))))) (q (q (q (q (w 0x26a408583170636 0x94c345868d1502 0x1ccc35e8a3b04fa 0x19e41e08a850e72) (w 0xf0c2db85bd188a 0x1a341848465099e 0x19bc655868904a6 0x34ac72d40c18e2e)) (q (w 0x30634483c30182 0x371c03ac1b900e9 0x1bc771427d99c6 0x3046508716862f) (w 0x95a060c6890786 0x95e034806f1466 0xc6e364846507d9 0x220a1b2c56116e1))) (q (q (w 0xecc75d43698356 0xfb612a87a2871b 0x10761df8423019d 0x129465b808f1769) (w 0x64420e83b909de 0x52c2a88b170b0e 0x1e24355408f8382 0x108e25586688843)) (q (w 0x222a1b4c3690fd5 0x223c0d981af07da 0x3d5444141b39106 0x64c12b888f04aa) (w 0x95c0d987ea84af 0x6cc1b487c68367 0x222c0858ea284af 0x6cc3e388830372)))) (q (q (q (w 0x67c44141b384ae 0xda60d9878e84af 0x6ec445810b1f45 0x6cc3d183691106) (w 0x6ce0d987a313d2 0x1e8c0cc8077101d 0xda63f58883035e 0x1a41f6c06f1065)) (q (w 0x117e01088328853 0x137e0c9810b025d 0xda426f80bf1601 0x8cc179886289bf) (w 0x49c05f83ec8a3b 0x16408581931466 0x279c7aa43ed86d2 0xda4447888307da))) (q (q (w 0xe640a8845e87db 0x5e40c080af05e6 0x223c676855f152e 0x6ce1b481b30326) (w 0x28ca22fc2650731 0xfb40d98f5500d2 0x26a0d9c4df022a 0x34447918a970a3a)) (q (w 0x20cc7aa80af19da 0xda40c9888f1466 0xfb444181b3022a 0x456010806d09be) (w 0x34441a882330135 0x223c2148f5519da 0x33409683ed09be 0x64c08a8127017e)))))) (q (q (q (q (q (w 0x26e44183690216 0x33644180771ea9 0x3345af810b0b05 0xda40c9888f012a) (w 0x222a04ac09b006a 0x223c44181bb0d02 0x26e04a87a30326 0x6ec4458f7f16bd)) (q (w 0xda444788830f1e 0x25604d80950f46 0x1e8a04dc50b022d 0x95c3e340cd93c2) (w 0x6fc0664115812a 0xda44478115101e 0x33608580950f8e 0x1f1c0668c411115))) (q (q (w 0x7347074095812a 0x322c584885c819b 0x22243e38b73002e 0x4547528880822b) (w 0x22242c481c1101e 0x158c2a8889b088e 0x254447856516be 0x340c441810b1132)) (q (w 0x42c56a89d2822b 0x2ddc0e5801d022a 0x2e44085888f0b12 0x189208ac9d30896) (w 0x302208bc45b054a 0x7c01c8127854a 0x7f41a88129025e 0x1fea00fc1f70602)))) (q (q (q (w 0x280c39b877b10de 0x34ec2818dad0dee 0x5c0c9801f1a02 0x1542d3412d8602) (w 0x99c0d886ab02ee 0x30dc61a82a504ca 0xed40c985f503fe 0x7f409683b50cd2)) (q (w 0x7fc70e868b0bea 0x2cb46dc40558326 0x30dc14e8093105a 0x4b62fa81f70602) (w 0x16540d884551879 0x7fc0fe8669077e 0x30240d841b38bea 0x1aac2ca8265037f))) (q (q (w 0x4b40d984a90956 0x7fc70e85f500aa 0x49c0d840558326 0x7fc70e85f50b2a) (w 0x15602a86430326 0xa744168b2d18f9 0x1541da8c37186a 0xc042fa81ff03ee)) (q (w 0x3d6c35540558d16 0x16541ca83f107d6 0x4b60fe85570bea 0xd941df83f11eb5) (w 0x95e0ff894d0942 0x112c1b4ce670361 0x4b412b86ab1762 0x17d40fe80550aae))))) (q (q (q (q (w 0x6fa02ac6890d1a 0x95e13283950bea 0x95a1f5c1af0021 0xfb60c981ff09ea) (w 0x1540c981ff09e9 0x308c61a88fe87e3 0x108c0c044298ace 0x6c409684290d56)) (q (w 0x7fc0fe82a504ce 0xa962fa86890326 0x7f435585571279 0x1cbc24d8b7e8847) (w 0x30dc4aa81b30846 0xfc42fa8689054a 0x156345805507da 0x6c20d9c1470321))) (q (q (w 0x64c0f981b300d2 0x29bc092817a854b 0x399c0d880bf028a 0x15455d832703fe) (w 0x20c15241258326 0x2cb474f4125824a 0x51c02d817d1846 0x1a433281b10376)) (q (w 0x7cc03d8093042e 0x7dc09280eb01ca 0x256455d85f503fe 0x16e180819300aa) (w 0x16c2fa8127134d 0x64c0ff8abb10ae 0x215c0df405b80aa 0xe540c985f503fe)))) (q (q (q (w 0x16c02a8abb04ca 0x28451c828e80ab 0x7fc12b805b8326 0x173408b412580aa) (w 0x24a08bc5f51f56 0x51c30481f30102 0x12420dfcab102fa 0x3cbc0df826700c6)) (q (w 0x17d40ff86ab0cba 0x18e08b89a70326 0x18c2b48c671091 0x7fc0dc87c500c7) (w 0x85e02a8369024a 0x7fc12bccc71845 0xa3e02a85f506d2 0x3c9c0df82671a45))) (q (q (w 0x17d410b828f118a 0x4941b48117134e 0x4720dfc19300aa 0x45c0df88bd00c6) (w 0x15409281ff06d2 0x1560ff805500b6 0x19740ff8ac10841 0x36fa02dc5f50d56)) (q (w 0x18e0fb8d23053a 0x95c1ca805b1091 0x4b402dc5f503fe 0x49661a8c28822f) (w 0xf0c09281ff1845 0x3c1c4bc412d8bea 0xbc21b8435114a 0x6fe44e87e70f92)))))))) (q (q (q (q (q (q (q (w 0x135c2bc8c470ce1 0x1dac3bd877113ae 0x1f4c0de801e842f 0x265410b8ad51036) (w 0x6fc31987730daa 0x1540ff83010c26 0xf0c09281170d1a 0x7f433484ab0c86)) (q (w 0xe5409686ab00b6 0x25e200fc4af0bea 0x10d456a88f509ae 0x7c45d8331005e) (w 0x190c08b868b00aa 0x17d41ca812d0d56 0x7c5bf8016803f 0x19a424e81170602))) (q (q (w 0x4b4355805b03fa 0x344a00fc5f5072a 0x1dcc71f86d5132a 0x24e45bf80170c66) (w 0x127400f89011166 0x4b435586430cd2 0x1a2c02a81fd0602 0x16c1ca85f50d1a)) (q (w 0x332c794401f822e 0x24a00fc05b003e 0x7c344405b853a 0x22cc7c98804803f) (w 0x337440c41179052 0x3c2436c8e4109ae 0x2042096c3010572 0x228c45288a1082a)))) (q (q (q (w 0x6fe18080170fda 0x1b647208b490fc5 0x6fc15c8f09025a 0x45e1808017022e) (w 0x752096ced1098d 0x49e00f85f5024e 0x4b6624823b0259 0x13e404c87a112a9)) (q (w 0x4aa093c1270133 0x4b424380ad0476 0x4b60778c2118b2 0x188c096844312dd) (w 0x17d40ff89550c4e 0x7dc18083510d16 0x2bca096c68903fa 0x6fe1d7894d195e))) (q (q (w 0x121c05680251825 0x6fc61084cb0936 0x4b413286ab075e 0x7140e180ef126e) (w 0x1a2c2fa81ff024e 0x7f41a88689003e 0x21b2012c1f70602 0x1ffc456846509ae)) (q (w 0x2a2471f88fb1272 0x34d2093c301002e 0x17d40ff8db9024a 0x49c04986890786) (w 0x1a3400f80550d16 0x2042092c0250d12 0x45a096cdd5195a 0xa74313844b010e))))) (q (q (q (q (w 0x7c02a868b0bea 0x6fe01286890d1a 0x15f42bf8bb10d55 0x6fc09381250aae) (w 0x1a2c2fa81fd004a 0x1a24346801f00aa 0x23142f18e98804b 0x2b2c1b083751176)) (q (w 0xb436786fd0eda 0x3c2415c80e3171e 0xb404c8016805b 0x15434581c51d2e) (w 0x1a3401287e7003e 0x75204cc6890602 0x24c14e8c09010e 0x9404c8ab70c12))) (q (q (w 0x74a012c01f0bea 0x38fc14e8627010e 0x266012801f0bea 0x4dc42c837503c1) (w 0x23ec3ff88c5115a 0x946818099024b 0x7c02a868b0602 0x38fa012c6890d1a)) (q (w 0x38fa04ccacb05be 0x2960528127810e 0x1a34092809906ea 0x1a243458055003e) (w 0x1c2c42c80a48133 0x340c09280990df6 0x7c34686890602 0x204a04cc68b00aa)))) (q (q (q (w 0x2d9c30480a58436 0x232c3f787cb026e 0x49415c80991176 0x1a3434483011a06) (w 0x2663458055003e 0x1d44311896515b1 0x3ac471f8575053a 0x22cc4f98cfd114a)) (q (w 0xc0468181250132 0x7c02a868b0bea 0x26601286890d1a 0x24a409780310d55) (w 0xdbc00b84cf0c86 0xe7c74686770ce6 0x32cc38989650072 0x16fc2bb87570ea2))) (q (q (w 0x188c60484351582 0x17d44aa8c370c4e 0xd4434483c300aa 0x227445981f703fa) (w 0x7c67e83010fce 0x26442b88a50d16 0x9634681ff004a 0x94018c29d1c7d)) (q (w 0x20c2178c84804b 0x3a5a04ccf09010e 0x292400b8117005a 0xc04043806504e2) (w 0x36f474b402d8786 0x81435d86f5195a 0x2b2c14187010dfe 0x21c016836f04be)))))) (q (q (q (q (q (w 0x264304809300fe 0x189c604844b0886 0xc04012803112aa 0x7c02a868b0bea) (w 0x9634483c30d1a 0x1a2c0128ab70249 0x1a24346801f00aa 0x1cbc12f8748804b)) (q (w 0x212414e808d18ce 0xcbc3ec8db90126 0x7fc0fb88c5024a 0x1a3400f80550d16) (w 0x1a241e1802500c6 0x9a200fc3010bea 0x7fc5f488490cf2 0x188c3138301004a))) (q (q (w 0xc400f8e3f0bea 0x91c046401f803e 0x2ecc339402583ee 0x3a82018c331005b) (w 0x64c4f98907010e 0x17cc221862680ab 0x10d406b848c80c7 0x1a2c47c85490612)) (q (w 0x2454278868d0d12 0x1f5c043882100c6 0x18c57f890718ce 0x212471f8055122a) (w 0x21c41040659256 0x36b4344409981aa 0x22ac4958e3f0132 0x1a2c1b7899c8133)))) (q (q (q (w 0x21c3558821022f 0x224463b83430c36 0x14bc34688ab0132 0x1c4450189d70aea) (w 0x212426783a30e16 0x374c32f828500aa 0x230c032829d0542 0x1aaa04cc92b1c7e)) (q (w 0x296c4834117822e 0x45c29783b71846 0x21c34688211156 0x224463b861b0b9a) (w 0x133c48a8327065e 0x197c14280551092 0x19414e82a11ba6 0x24ac71f87171186))) (q (q (w 0xe4c7788f98822f 0x23a434483f91156 0x363c346887111f2 0x27cc57f8a6909ee) (w 0x26438589070e7e 0x212448a81170746 0x374c32f828500aa 0x230c032829d0542)) (q (w 0x1564958e3f0e2e 0x2de43fe83930d95 0x17cc59888ab11f2 0x13fc3468ac1120e) (w 0x1414285850d18ce 0x374c32f80550fae 0x19414282a1053a 0x245442488c3099e))))) (q (q (q (q (w 0x1564958e3f0e2e 0x34546db855b0ba5 0x367452b842f0c4e 0xf0c6b5868d0422) (w 0x366a032c0870d12 0x187c5f584cf09ae 0xc242db88131592 0x266043872104fe)) (q (w 0xe4c7848ac91469 0x81433186ab06de 0x264313818b1582 0xae440f868b0d1a) (w 0x3e6c14f8ce10d12 0x266043880f003e 0x18a208bc6190699 0x1d0c08b8bc90b66))) (q (q (w 0x1a2c34685f314ae 0x269a08bc6890786 0x45c04c819313e6 0x21c03c80651022) (w 0x19634483c30d1a 0x47204cc0f3108d 0x3ce47188bd00ee 0x1f140798077036d)) (q (w 0x20ea079c56511c6 0x45e67f806900de 0x22f208ec1b90d8d 0x4763e2811d1ac2) (w 0x1f2c0d480770f4d 0x4be07981950fde 0x4bc67a80770329 0x1d8c60e40f381e6)))) (q (q (q (w 0x22144468ded0e0e 0x211a097c9651132 0x1ee03d808119ce 0x3a62040c64514a5) (w 0x20ea09bccad1542 0x6ec41d41b79016 0xefa0dfc011108e 0x2a420e1c50f05c6)) (q (w 0xbdc26141d38e62 0xa8414e8e791742 0x85e7d4807083ab 0x242212bcb05121d) (w 0x97e300893b0c1e 0x2332133c6451555 0x2902134ca5915d2 0x180448e42718a7a))) (q (q (w 0x2462147c9191ad2 0xb7e6e982a58c0e 0xb8e1938a7b1d29 0x19c217bc4f91841) (w 0x3c9448e434d899e 0xda671f891886a3 0x375216fc9c305bd 0x16dc4208ce1040a)) (q (w 0x245464f80871406 0x6ec1d182a50e16 0x167c14282a30f62 0x7fc10081fb19c6) (w 0x35442ce828f120a 0x7ec671830105c6 0x223a147c1ff0402 0x167c2ce828f05be))))))) (q (q (q (q (q (q (w 0xda410081ff03f6 0xcc426b861083f7 0x7ee0fd835083ff 0x3c7c423420184aa) (w 0x269c147c06d04ab 0x2cc6b5880c854b 0x2174349848885bf 0x12dc50b867685c7)) (q (w 0xda66b5809286a3 0x169a1c9c7870aed 0xe560fd8aef1322 0xebe2ff8bc104b1) (w 0x12f443a80b300da 0x7c4081824c87db 0x2cc03f887303ca 0xfb454084bd10ea))) (q (q (w 0x2a22081c1fb0b4e 0x38fc47d87ff13aa 0x93621a81d702f2 0xc9c19f8319127d) (w 0x1f5450088c712c6 0x34c3028433049a 0x1fba126c09301ea 0xc6645d88bd13aa)) (q (w 0x12f443a80b30499 0x127c23882df07da 0x1fc081849b093a 0x381a126c047009a) (w 0x15da1f8c19302f2 0xc6464d828b1dba 0x10cc0eb843502f2 0x25444a4874d1402)))) (q (q (q (w 0x24c1f88189049a 0x34c03f804d008e 0x11c416f83ed01ea 0x40e081849b093e) (w 0xc9c126c28512c5 0xbd4141ce6b0506 0x21cc0f2883b0112 0x21d405980d30206)) (q (w 0xb7c1f680f5097a 0x6240a08bce8207 0xbd47ab87d48633 0x38fc3da43ed934e) (w 0x1086336800c882b 0x79441d82830111 0x34c1f6805110e6 0x12f443a82df0166))) (q (q (w 0xeba07ac10301ea 0x3d425e88750166 0x40c03680f48207 0x2cc5c5810681eb) (w 0x3c46fb410381ea 0x7a2078c0b30206 0x2cc07885bd0042 0x154434040f190e6)) (q (w 0x46c152810383f6 0xa9208dc193000a 0x11c1f841e5800a 0x7942c1844d009a) (w 0x33c4241849f0326 0x23ea023c11b14ca 0xdbc551411b9c7e 0x24c71f88c51ca6))))) (q (q (q (q (w 0x1b403f841500fe 0x22b473b87fe83cb 0xab4141ce3f118a 0x1fc04981e5072e) (w 0x33c4241849f05c6 0x3c47b7804701a6 0x79605982df01ea 0x1fc23b85a71501)) (q (w 0x7ec07881e5080a 0xebe26b897283cb 0x2a0449c8ad51512 0x126424d8c971c7e) (w 0x34c0f2848511de 0xb7c7b7804708c2 0x3c4171830900fe 0x622023c0f50166))) (q (q (w 0x16144d340f181a6 0x360a078c0f10326 0x1b407840f59316 0x126c25d87390daa) (w 0xc2434784850932 0xb7c23080d305c6 0x11c26080b30782 0x7960e48f6481e3)) (q (w 0xba21f6c6010f69 0xfb40d183f19cba 0x3d640c443ed87ea 0xb8c18483ed080b) (w 0x33c4532846115aa 0x1184202830887db 0xfb442e89a70782 0x12241da83d300da)))) (q (q (q (w 0xb7c06980f10906 0x130405980290782 0x5047c840f1808e 0x1224422885d106e) (w 0xf0416f846101a6 0xa407884c113a2 0x25ca1e9c0b3008e 0x7cc4e881f11e06)) (q (w 0x2b1c42381a703ea 0xfb41a48e6a87db 0x2c1c71843ed88c2 0x28c66185c9093a) (w 0xf4c1f68da118f6 0x1304014810701e2 0x34c05982df008e 0x464340440583f6))) (q (q (w 0xf1c2ea8b0715aa 0xfb42028df703f6 0x21cc0f881e907a6 0x1304014810701e2) (w 0x2cc06982df008e 0x3c677b8946808f 0x432083c2691e39 0x43602380b30042)) (q (w 0x25da08ccc81096d 0xa2c06d4269865e 0x1f8444d87bd119a 0xb7e03f8a8081b7) (w 0x3d821e9c0211bed 0x1fc65443ed897a 0x1fc10e44058786 0x11c0138c53080a)))))) (q (q (q (q (q (w 0x9e08684bd0982 0x4340138ca11e55 0x328405983d30786 0x9e1e1810d004e) (w 0x9c239839505bd 0x269a013c10d0982 0xfb41e9404780da 0x9e059810d004e)) (q (w 0x18043bc410d810e 0x2f0a1e9c759043b 0x2c1c53243ed821a 0x7144e485890b0e) (w 0x4260fd80b30212 0x9c25e818d0b11 0x84084440587da 0x4261f68027080a))) (q (q (w 0x33c41f6c4850d1d 0x40405985810936 0xfb2202c0270212 0x2cc2028a650932) (w 0x42601381090202 0x40405982e30611 0x6342c242e3804e 0x4242e884990936)) (q (w 0x2a02084c1fb004e 0xc9c18e410d821a 0x10c42de8db8831b 0x21cc043809317b6) (w 0x74c25a43ed804e 0x10cc03b83c10022 0x24c23080d307da 0x6e417184d9010e)))) (q (q (q (w 0x3fc5638c71031a 0x2cc01380fd10e6 0x1d5c3898a9083a7 0x10d422785790022) (w 0x13640dc818d03a6 0x3fc5638c710126 0x3f4059808710e6 0x1f408682e3004e)) (q (w 0x2cc07e89ff004e 0x321207ec109004e 0x1de207ec0fd0042 0x21c71f80ff80fa) (w 0xa601480b3004e 0x3f4010807d03d1 0x9c01480870166 0x24c05982588053))) (q (q (w 0xa60148027010e 0xa207ec07d004d 0x9e01380fd0106 0x3c2014c58f0c81) (w 0x3f633986770c8a 0x27e2084c1fb077d 0x7ec4fd410d83f6 0x74e0fd896e831b)) (q (w 0x174212cc1fb1499 0x7ec57a42e383f6 0xfb60fd8b0e877f 0x2cfa202c1fb15fd) (w 0x7ec007442383f6 0x10a60fd8ca4801f 0x3152223c1fb09e1 0x7ec627445583f6))))) (q (q (q (q (w 0x11de0fd894c88b7 0x319a241c1fb17bd 0x7ec5bb448583f6 0x12360fd856e8913) (w 0x3442248c1fb1845 0x7ec560449d83f6 0x12a60fd8cda893f 0x2c9225ac1fb1b09)) (q (w 0x7ec05544bd83f6 0x13060fd89e68157 0x2c3226fc1fb1b69 0x7ec2d344f183f6) (w 0x140e0fd8af889eb 0x316a286c1fb15c5 0x7ec583450f83f6 0x155e0fd8d7e8a3b))) (q (q (w 0x25822afc1fb16bd 0x7ec7be456783f6 0x15260fd85488ad3 0xa6a0e3c1fb038d) (w 0x7ec21b429b83f6 0x15be0fd8d4e886f 0x3422bec1fb0fd1 0x7ec67940d183f6)) (q (w 0x16760fd8d868aff 0xaba2cfc1fb190d 0x7ec6f842af83f6 0x169e0fd8f528b43) (w 0x33b220bc1fb082d 0x7ec42845d183f6 0x17e60fd8d808ba7 0x27722fdc1fb13b1)))) (q (q (q (w 0x7ec26145fd83f6 0x17fe0fd8e308987 0x73a30cc1fb0fc9 0x7ec34041cf83f6) (w 0x15360fd854c8c3b 0x28222bc1fb08ad 0x7ec3fc40a183f6 0xfa60fd83e88c47)) (q (w 0x18aa162c1fb0589 0x7ec41f462b83f6 0x89e0fd82268c67 0x153a130c1fb04c1) (w 0x7ec20e454f83f6 0x23e0fd808e883b 0x332320c1fb13e1 0x7ec65e40cd83f6))) (q (q (w 0xe2e0fd838a8cc7 0x354a334c1fb1da9 0x7ec0e1466d83f6 0x7560fd81d48387) (w 0xee41d9855f08b5 0x19e606c8d8c83f7 0x1a060cc80e317e9 0x14563bd85150ce5)) (q (w 0x177c7848381007d 0x1e43cd403f8a7a 0xea41d58c1a8703 0x189c20d81d28d47) (w 0x3b02103c20713ea 0x111c352cb7f004e 0x37743e646c797e2 0x234c31784370d32))))))))) (q (q (q (q (q (q (q (q (w 0x14d4389876d0fe2 0x314439c87330a7a 0xe9c1d280e31c56 0x205234cc3a90756) (w 0x22dc34c86cb810e 0x234434688df10ba 0x24cc35146998d26 0x133c2df88dd0662)) (q (w 0x233c3528c9f17ca 0x22dc34688df0d32 0x1a6671f885d0786 0x1cdc71580e30d95) (w 0xeac15c86350ee2 0xd5c3aa46ff8752 0x1cbe1978ddd0e4e 0x69c5c78357073d))) (q (q (w 0x1d543f8843711a6 0x22dc39787cd0d02 0x69c5ec81c286af 0x234c2518c8f11be) (w 0x1a9c6ff8e790cae 0xc9c19888dd0b86 0x1be439787cd06ae 0x38ac39c87130daa)) (q (w 0x1bfc093881501c6 0x38fc44f88b7095e 0x356446841c38d32 0x234c22181a71ebe) (w 0xea41d384f903a6 0x19dc46e43578d4a 0x1b441f282d312ca 0xad415c82850522)))) (q (q (q (w 0x2eb45a289bb0f52 0x18341d6883d00f2 0x1a942678e3f0b4a 0x233c1ab87cd065e) (w 0x22dc34c889f0386 0x143c50042b591a6 0x35418c88d1056a 0xe9c1ab87cd033e)) (q (w 0x1a6444f88b70752 0x70c46786a50796 0x5ea0e1ce3f0d96 0x148215ac483029e) (w 0x236a1abc3a9074e 0x70c46b43ad899e 0xea41d38f888387 0x143e30388d687cb))) (q (q (w 0x18a414283a3116d 0x15e433b84350b7e 0x2854389874d0ef6 0xe9426b84b30e72) (w 0x285435c45218752 0x1a1234cc0570caf 0x143c46a46a78cb2 0x1a920e1c1c30a1f)) (q (w 0xe9458e46cb89ee 0x181443446ff8752 0x180446b472f91b2 0x70e0e1873191b2) (w 0x23623a4ce3f11ad 0x14d45c6474b8c02 0x10d44698ea707ca 0x130c31589b518c6))))) (q (q (q (q (w 0x39e479d88df0692 0x170c4d9890d1326 0x1a3c46881c3110a 0xea41d383928ebb) (w 0x14d434488de8727 0x1ea40dd83930efb 0x22dc1f6856711a6 0x1dfe21a868f11a2)) (q (w 0x1df6347877d11a1 0x15cc32a84d7119d 0x1d43a6881501da 0x146c1c9873f034e) (w 0xea41d385710efa 0x23440e18885116e 0x112c46940758d1e 0x23743bf807580ea))) (q (q (w 0x1fc2076c4350eba 0x34842af81930e8e 0x22dc1d385810b12 0x28f437f439391be) (w 0x217444f457387ca 0x237c2b988d30726 0x1d7446e868f11a2 0x3b635288cf01da)) (q (w 0x3b21c9c2610b01 0x186440a40ed8d12 0x177c1ab88d30fe2 0x1bec39f8a2707ca) (w 0xa141ce870b0e1a 0x8441628f1b064e 0x315c44f83770e92 0x70c44288b710ba)))) (q (q (q (w 0x235c34788d111be 0x1dfc21a8074873b 0x1cfc5ce4075873a 0xfb21f2c3e50a6a) (w 0x23741f288d3123e 0x237c1ce843500ea 0x3b4267868f11a2 0x215203ac50f0d12)) (q (w 0x1d439840ed970a 0xe76043874880eb 0xd2463a8e790e5d 0x133c26c88dd0f9a) (w 0x2fbc25986ff01a6 0x22141d483a5119e 0xdd44c743a58386 0x1a9423b89f487cb))) (q (q (w 0x11de139874887db 0xc9c3b689af1b51 0x233c1d285210e66 0x23642e18ca111ba) (w 0xeac1e189c30c02 0x20540d380750752 0x84446988b7073a 0x2214287847710d2)) (q (w 0x2b521cec8d70386 0x14bc39b83cb075a 0x18045ae877111b2 0x237c6ce86450d46) (w 0x1a3446b83c311a2 0xea41d583a70d26 0x221403a88dd073a 0xe9628787490386)))))) (q (q (q (q (q (w 0x23642df834d15a9 0x235c1e186011386 0x1dec3c5869f0a5e 0x191435183770ed6) (w 0x1d2403a839d116e 0x1921a6c1c3110a 0x23443b8874506ae 0xf0c622818d0d16)) (q (w 0x22143a4821100ea 0x2bda1abc39d0386 0x156c1318353086e 0xacc3558a211b52) (w 0xd5c31786350c86 0x262c0c68d8314ae 0xd3446f83c3188a 0x143c10883a5113e))) (q (q (w 0x1d41d483ab11ba 0x70c4428749073a 0xf0c65d874a84c7 0x1d24108807511ae) (w 0x3c0203ac1c3110a 0x1d413141c381a6 0x159c31340758a1e 0xec13282aa84c7)) (q (w 0x9960c788ae8077 0x19dc33a864905a5 0xd360d388cc8557 0x23321abc49d0b05) (w 0x12742c0439d833e 0xe9e23a8c30874b 0x204a1d4cb2f0309 0xbd43e587a7033a)))) (q (q (q (w 0xeb64c3887c8757 0x24e21d4c1410751 0x14c43294477999a 0x3dc2259c0750a66) (w 0xe7441544d981f6 0x143e0d58858873b 0x22ea290c1b51521 0x96a2adc8bd1a0e)) (q (w 0x349c1ee84d10ca2 0x2544513874d0aee 0x96e03a85350d9e 0x14b22b3c6891281) (w 0x2bc447445739286 0x19262a388648c5f 0x231a328cdb71be5 0xf2c4174653833e))) (q (q (w 0x69c260890a8cab 0x1a8e463882507ea 0x1bfe35284ff0c99 0x72c79f82370251) (w 0x24a11bc0bf09f2 0x3dc438b472f9442 0x231c5038aec8e63 0x3ab23a2c8250e67)) (q (w 0x2e3c04888ed1e26 0x1c0437d86bb0e16 0x1f6c463894f07ca 0x2dc05781310e8a) (w 0x53c4008159104a 0x22540af88af0572 0x1d265c788ec8123 0x209409885450b59))))) (q (q (q (q (w 0x57c5038801115e 0x53c0ac88c7129e 0x288404841598126 0x56438b80b5015e) (w 0x253c46340918d1e 0x2d60438a80815f 0x19d20acc97f1b89 0x19d23a5c7551302)) (q (w 0x2bc4b4475d9d5a 0x31c439847719002 0x2092398c0070016 0x2a9c44a47718ee2) (w 0x2bc3b880e30e2e 0x1c0058c71199e 0x231c1bb86090126 0x209415988af126a))) (q (q (w 0x1df62418c1e8ee3 0x270c6ce8d830b92 0x1dfe38b83c31316 0x24c04387710d1e) (w 0x94c4a089350c12 0x24439888ed0a32 0x385477347718172 0x1e41fa842708d2)) (q (w 0xb440fe882501c6 0x24c0438771112a 0x24d4159868f0c12 0x2092168c73111da) (w 0x10c46ce4427806e 0x8142dc892c8863 0xc4411d858b0b56 0x1db437a812b0c6a)))) (q (q (q (w 0x1b3c36883c1099e 0x38c2348aeb12e6 0x1184347800707ea 0x209423e88ed015a) (w 0xb022c5c0b3010e 0x6744b984cf0bfe 0x33522d5c8ed0fb6 0x16ac2c5832707ea)) (q (w 0x38c23c84610f6e 0x11f44768087104a 0x1c5a291c0790a46 0x288478c458b9442) (w 0x148a059c0b30172 0x225434788af0572 0x2ce54086930166 0x3ab4233877d0b79))) (q (q (w 0xc446d68717040a 0x24405983c30de6 0x1a3c45782b90602 0x1214342452381a6) (w 0x190c241852d07fe 0x3ab438b88e508ce 0xddc1808935064e 0x22bc3458941118e)) (q (w 0x16ac35189768b57 0x250446382b90786 0x9a22d5c8af0d16 0x148c2d587db033e) (w 0x2d4412868f01a6 0x2cc3458941118e 0x25da134c8af0122 0x148e19780d5033e))))))) (q (q (q (q (q (q (w 0x9a405d80bf0fb6 0x2094457868f118e 0x1a2c4a082d1016a 0x1d12134c0910166) (w 0x1aec3a442d1999e 0xf9438b87010dfe 0x333c16887db118e 0x20941348801015e)) (q (w 0x1a3c1e182b9016a 0xc9c38e4269915e 0x84406980b1063a 0x2bc6678717154e) (w 0xddc5408087104a 0x231c28c82531282 0x1dfc4578269112a 0x2cc5408269112a))) (q (q (w 0x246349868f0122 0x2c675589eb07c9 0x159a059c5090abd 0x1482134c74d1a4e) (w 0x63c54042d1865e 0x1426197850e863b 0x3a423f84f9098d 0x254c234450f91da)) (q (w 0x18722d5ca770a43 0x16bc00a40b38166 0x24fc47680570cf2 0x5b425e8557002b) (w 0xefc00a45af833a 0x16bc2c38441091a 0x62436886f5141e 0x2cc3ed8867033a)))) (q (q (q (w 0x2a0403c87b70cc6 0x560b680b5104a 0x2ed401485e71501 0xb8c23d80c70946) (w 0xb3c00585870882 0x1c7200ac015112a 0x23b41bb833f01ae 0x12f42ab8941127e)) (q (w 0x231c0cf80150aca 0x209442e8887115e 0x250200ac091016a 0xcfc2b2871d06ee) (w 0x23b449f858701ae 0x542fc85d1089a 0x217445788870cc6 0x2d4412819f0122))) (q (q (w 0x198a00ac7db118e 0x5600a80b38166 0x1c7406b867d11d9 0x159c05a882506ee) (w 0x24442e88af110e 0x1f6c0c980b5104a 0xc9c00a88c70396 0x22bc4438ec8833b)) (q (w 0x1a244a0885d091b 0x2440ce84a3912a 0x72c3ed80b5104a 0x159a0cec015118e) (w 0x47c04945af86ee 0x22bc44385af0f9e 0x64c05a88250122 0x540e687b7118e))))) (q (q (q (q (w 0x128c42e82cf033a 0x540e587db118e 0x5605a88250122 0x231c1bb885d115d) (w 0x2444d188fc823f 0x294435d80b5104a 0x221c463800b0e36 0x22bc04880b5104a)) (q (w 0x221c6f38a50833b 0x24447e80b5104a 0x73646388af06ee 0x772059c1cb0165) (w 0xcec19b870b049e 0x1f6c4a880450bca 0x6141d4871d0632 0x11940e680d301ce))) (q (q (w 0x5448d819d11da 0x209444383771ce6 0x23f446388af016a 0x389a0cec31d0122) (w 0xd4a0e6c82515b6 0x2e41618d1d1666 0x231c19381cd1442 0x24405a8825110e)) (q (w 0x22205cc00b0e36 0x2d400380b918ea 0x1a3438b800b0e36 0x137205cc19d1282) (w 0x283c20584b709a6 0x35c36887410632 0x23f448d84651192 0x1d43ed88af104a)))) (q (q (q (w 0x23b42fc80b8839b 0x15c405a8091039a 0x2504346801502da 0x72c08640b9833a) (w 0x2e60ce89410172 0x6763ed84c107e9 0x2d441280b9033e 0x24c43ae40b9918e)) (q (w 0x332450a877b021a 0x142c476893f08ca 0x24447e84cf09f2 0x2e444a80b5104a) (w 0x72c33181cb002a 0xecc1f7856e8397 0x73679f82370072 0x27da0eec6a50e2d))) (q (q (w 0x8de33183bf0aae 0x250404084bd127d 0x1f6c05c88950aca 0x8dc47684650396) (w 0x20604888fd002a 0x4c4063c0c71769 0x161c60a844105c6 0x133c43787390daa)) (q (w 0x8dc47680810b0a 0x24447e800b0f6e 0x72c43387db002a 0x2e444a80b5104a) (w 0x23f45e288248103 0x2d44128653099e 0x24400a81cb0fb6 0x23b211bc0811c16)))))) (q (q (q (q (q (w 0x20604082370bf2 0x8de457888717fd 0x2f7427b864d0e2d 0x231c197823703ba) (w 0x219c04081930fb6 0x5405c88950396 0x77604880b5104a 0x93e05a84691049)) (q (w 0x8141e083c30b79 0x283c6ea84bb0e2e 0x119412786d10dea 0x2040c988c7065e) (w 0x5405c889510ce 0x24447e80b5104a 0x77447681cb0fb6 0x22bc4cc8aca802b))) (q (q (w 0x209400a8e6f0d1a 0x1b3c37e8091016a 0x24400a8e6f030a 0x24d2040c0b5104a) (w 0x39b446340b98bb2 0x14f428f80b90d42 0x200447e80811282 0x6143678a271476)) (q (w 0x209404880151cde 0x2d400a80af016a 0x13e45e087168103 0x38c476800b10ce) (w 0x1c05a88250102 0xf0c684864c8103 0x2be0c78f0b1c36 0x225405780910d29)))) (q (q (q (w 0x28c49f40af8102 0x35c32189310fb6 0x23b4232850113da 0x23f44a0853d015e) (w 0x2444128e6f1002 0x20444a88c7129e 0x2092057c0b5002a 0x1194463894f0c7a)) (q (w 0x24c55387168173 0x253c4578a070f9e 0x39bc0408895118e 0x1edc0698091002a) (w 0x209406b87db0402 0x2bc34680af016a 0x31a40228f208397 0xea415b8c891342))) (q (q (w 0x16446ce84ed140e 0x39c139818f04ca 0x1edc0e88089021e 0x161436e844d0e76) (w 0x133c1e083d90b02 0x1c2c7cc886f0976 0x1bf451d876d141e 0x61436786d112a2)) (q (w 0x14bc29c853b0396 0x2c00384650172 0x20042b888fd1236 0x253c04888251cde) (w 0x540408895118e 0x161a003c075016a 0x1c5a022c56f0ac2 0x23b427b83c30caa))))) (q (q (q (q (w 0x158428640b9800e 0x1c476800b0e36 0x2be0578081112a 0x225405c8a71074a) (w 0x63e00388ed0102 0x2e40e880af0b09 0x2e60c78015016a 0x13e449480af0bfd)) (q (w 0x1e00388ed0172 0x38ec35940af8d12 0x254416e83850e16 0x2efc3408b690e3a) (w 0x2e644a8ead01c6 0xc9c75686a70bfd 0x64c44a80e30e3a 0x162a0c7c8c70b0a))) (q (q (w 0x24c0c782cf01ce 0x231c0578e6d0f9e 0x2ac2c287b70326 0x209400a8e6f0a1e) (w 0x63e0038091016a 0x65c48d88530171 0x162c04940b9918e 0x2bc45789411ce6)) (q (w 0x2e416780e710ba 0x2ac3db8197118e 0x63c27c850b11da 0x39bc40088fd013a) (w 0x24405a8825002a 0x7bc36740af800e 0x39b449a8be10173 0x142c21183651282)))) (q (q (q (w 0x14bc737880111fa 0x122c756418f895e 0xc5459c8285064e 0x24d438b81ef0e1a) (w 0x231c73689411002 0xd8c4128e6f11fa 0xedc320854e832f 0x14bc54081970ac2)) (q (w 0x5405a80af0122 0xc9c071871c832f 0x28e0518685112a 0x1a7c3ca86d517c1) (w 0x250473680a30c86 0x14bc737880111fa 0xd8c0cb8689031e 0x1c057850f118e))) (q (q (w 0x24405a8825002a 0x225442e87328147 0xaf41f240af9cde 0x8fc37e833b066e) (w 0x35c3c086cf0e3a 0x22bc50388ed0f26 0x2bc180885d138a 0x3ba44638717126a)) (q (w 0x246c04e80a30fb6 0x209400a8e6f1002 0x1e0038091016a 0xc7c193879f073d) (w 0x209446381a7059e 0x39c003890b016a 0x1a2408f8940802b 0x28845404015802a)))))))) (q (q (q (q (q (q (w 0x28e16780fb0e2e 0x1c9c057c95104d1 0x1f6c05188ed0582 0x23f446381a7002a) (w 0x242c05a88250122 0x14d42b34015800e 0x96a07dc8fd0147 0x1d943ba85f103da)) (q (w 0x1024249871f0bb2 0x1344344894116ae 0x3ec2ba8c4b09aa 0x254451d8a270e9a) (w 0x23f448d8b8f0d9e 0x19bc47680e31216 0x242c048803700ea 0x209400a8895000e))) (q (q (w 0xb8425940fb816a 0x1d3433a85751a4e 0x1b444a883d712ca 0x2e3c5b68b6b1c82) (w 0x3ab40d3811f81c6 0x24fc44a891b118e 0x23f447680fb1e0a 0x242c05a88250122)) (q (w 0x12ca07dc015000e 0x15d469382e107be 0x25943a686750cee 0x2dac5b486d112a2) (w 0x28c485418f830a 0x28e04888fd000e 0x15d43ab86d5030d 0x1c48580b5104a)))) (q (q (q (w 0x2d441280370146 0x131a01bc0071216 0x133c4ae80a381d2 0x3ec23f8007006e) (w 0x28ec204851e806f 0x140462586cf08da 0x138c2738535030a 0x1a243ed89410342)) (q (w 0x133c26380d301d2 0x209447e891b013a 0x12bc003890b016a 0x65e04880fb08fe) (w 0x68406a80af0309 0x1f6c27f80a2815f 0x11fc01b8197015e 0x23f400a889501f6))) (q (q (w 0x242c05a88250122 0x1d435a4015800e 0x28e03a8bd0806f 0x1c7a057c0750761) (w 0x1d451440b580ea 0x61603a86dc81f7 0x10a0cbc0750d59 0x1d46f6404380ea)) (q (w 0x77603a8dee8397 0x1caa0f6c0751455 0x1d42a0424f80ea 0x99603a84ea84b7) (w 0x1b5a134c0750665 0x1d40b742b780ea 0xe03a800282df 0x39fa15ec07507f9))))) (q (q (q (q (w 0x60c0d6407580ea 0xab60c182ac835b 0x28b211ac00b0469 0x7f4024419b8336) (w 0xb7631980a08093 0x29aa157c44b055d 0xc0450541ad835a 0x1a943b08b5485c7)) (q (w 0xc7603f8a62862b 0x39e2199c07f1c7d 0x18d219bc9390692 0x9e415e83590962) (w 0x10dc10182051212 0x93c3ec875f125e 0xc2407080d70146 0x1ffc3e78917109e))) (q (q (w 0x394c069828b079e 0x1dac374895106ee 0x23140d18cb50e16 0x2d5423883948147) (w 0x394c06980a30796 0x23141bb807d1046 0xf400583331276 0x1a3c03f80930b4a)) (q (w 0x1fc0368415063a 0x2844703403d8d26 0xf479540a3934e 0x274a01ec68b05be) (w 0x24e2101ca5501c6 0x224c46288ad1d6a 0xae471142799276 0x224c45688230ffe)))) (q (q (q (w 0x11a16fce3f1276 0x40c1d5404780fa 0x11c0c9807d00da 0x11e03e806d1c0e) (w 0x141e18ca91b71 0x1a3c03f8093007a 0x208c6cf82268207 0xf0471f82df1126)) (q (w 0xf0c7958c85078e 0x1434586930d1e 0x5c023807d00fe 0x20aa002c03d0206) (w 0x1ef201ec911069a 0x3ccc0d1855f06ae 0xe743f084f9119a 0xee41d9882b0326))) (q (q (w 0x2442023c82b1c2e 0x233479981a7019a 0xe743f081d31056 0x68c4664047808e) (w 0x11e41580470f7a 0x3362c7863f10f1 0x19d2081c4611ab1 0x25ca113c331052e)) (q (w 0x26fc639429781a6 0x242c26087da85bf 0x253c1fa81a7033e 0xe8218ec8c7104a) (w 0x35411b41e183c2 0x1bf46414237865e 0x119418cc6cf0632 0x1bfc00b80e3171e)))))) (q (q (q (q (w 0xae418089350786 0xf0c37f87168667 0x390418482370fb6 0x8de45782b9110e) (w 0x26ea19dc1a10789 0x18b45ad434d8d76 0x2bc15f813f0a66 0x1b0436186ed032e)) (q (w 0x4c04f8497017a 0x684089811107c6 0x25444dd401385c2 0x19dc18780130d8a) (w 0xd343c186f7155a 0x4e27480d50676 0x43c2b8808711c5 0x38fc0878f34810f))) (q (q (w 0x284a043c571010e 0x1f4041801101ca 0x15c404387c5134e 0x20c509883a813f) (w 0x28ba057c9a700fa 0x27c0dd80af01ca 0x21c2b887c5134e 0xcd406a8b68810f)) (q (w 0x2be6c88c74813f 0x8441428eed1be5 0x27e15c809e817b 0x39656589bd14ed) (w 0x1c044d68dc106c1 0x3a404c41118dee 0x44e3ea87d28133 0x3b8a09fccff062d)))) (q (q (q (w 0x33a0cbc06f193a 0x1fba067c4ef0aae 0x68667a87a70352 0x269a15fc0730755) (w 0x20c39284f900e6 0x65215fc083057e 0x3cb2170c8e30bf2 0x53c29643178c02)) (q (w 0x180418e433588fa 0x117c1cc826d04c6 0x7942aa817d0196 0x95402c81531e5a) (w 0x238c15f8193066a 0x5f634b89a71b2e 0x79615f800504a9 0x2fc24181d315cd))) (w 0x5f42ac81e501d2 0x5f64d38d9711c6 0x23c68b008d 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,143617366974359995321851920390),(2,1794187),(3,131956496031856),(4,1139547611097399454),(6,15436873824),(7,98967590600851),(8,657604719695413264),(9,164713282907300581937537245383196120678425),(10,1080944732324888602),(11,14362787926),(12,103375185313602399407587400),(14,136904701649097),(15,139104395567159),(18,8486344547104082747565),(19,1728663),(20,1099004767009914994),(21,1013431425616298014),(22,36574286156377732552261664),(23,596758433233301089616807788576),(24,36574286156377732552253472),(27,1841990940500246534),(29,39881059109978179613914924384286548108),(30,1135030262003892257),(31,312071160099040055815785258366232608255925964108963857),(32,427413762655321143917864083924467887513646),(33,19109802627395240610011181250072821792),(34,1139534415212970144),(35,986406526498340897),(36,66498631651092862805975184),(37,111611974123661),(39,1941675),(41,1035928528602734689),(42,139104932905062),(43,12618117929805699014681),(45,132503030833198),(49,139104395829424),(50,9335137995815587799070),(53,136904768463029),(56,9187523502580377649304),(58,2535548817784198423395765091368994),(61,1008902534469926945),(64,8855450546118566215735),(67,9664471073),(69,1040455770481967273),(70,8486322025807343861928),(71,68010158004608361229951128),(72,131956093378672),(73,1425454),(74,12214255649),(76,8265109703064537874528),(77,1121520014421336178),(79,299616248301339463385859964953),(80,1121528813467697312),(81,1085454381278830623),(82,4295344158),(83,299616249703454172813558284317),(85,123709823328401),(87,1040432131384664214),(88,29318849468124207614500886),(89,15100780697),(90,1824012830304206920),(92,86745039725303814443991066),(94,314451815297975808918025971585248762519578),(96,1139547611030298790),(99,4462657536921223530864991035064458),(102,8375790184001348624498),(103,4564079491784342178976005706940556),(104,139103321710745),(109,5111617876239015191376102059925526),(114,299616248522722925113529073690),(118,517287690242628605853346771535619414253600),(120,9298276029016866521177),(121,139103053217825),(122,614090803558139171936910303347),(124,968361341193633816),(125,1747451636638908488),(126,7626810007714493832351594782195768),(127,87420973400170),(129,7784935867357411409951),(131,138550948626493),(132,14228750536),(133,14564114486),(134,139103321718937),(136,8681307118151712408278467210526746),(137,118207701319704),(138,123707273224246),(139,7932820615057198161984),(140,240186967199498103152007438358),(141,14631157850),(142,123155772538913),(143,1349350269887736214376939605601358411091664922),(145,1187953),(146,539798077934940003345044529184),(147,1302635),(150,767579045237236939775961128998),(151,4694644454641154232316379653527020616353906742),(155,284755831075917288663650066470),(159,67707778719034290981707872),(161,76473265944722270825103475),(170,950359589014364275),(172,10588976087196683132960),(178,127558852075566),(179,9335169526511208890573),(181,4462669911486872350414054800588938),(183,47688082829932397421023843468236267546),(184,75264635128894884081246356),(185,1121499123834839191),(186,557138306314228841378277933192),(190,554663334221484045187144458273),(194,1769969634775760968),(197,1139507474493440166),(198,139103322218696),(199,1349350269887736214376938461898709597021224982),(202,86871888822305),(203,67707778840632030810742880),(205,842258351462817825),(206,72543850923365980084379672),(208,702645114417455129),(210,136351992635512),(214,554663030772336848386302378015),(216,123155772473377),(217,720663362091008139),(219,5756041752418271895585),(223,8264798949741574537249),(225,1040432130980995095),(227,1013430876665798801),(229,14942425704640249831496),(230,37388918914287727404696021911299293318),(231,132506251894929),(233,119311441690777),(234,9187564043225642967215),(237,10847144907794660253702),(238,15053106169082507141192),(240,284745856294081232413839851546),(241,91819019944070),(243,98416089710726),(244,124804368777350),(246,14351814606019314769930),(247,126035128862779262621941786),(248,92918531571846),(249,95117554827398),(250,99515601338502),(253,1085491219013042333),(255,36574175444400187866800160),(256,139103321661585),(257,1080963976730959895),(259,8892371093253386535065),(261,1116995523670524024),(263,64986515114354248252702858),(266,12550856839),(267,626472924403049035414726164632),(268,1035928531555958934),(269,1302574),(270,80273610948721),(272,123708548259985),(273,9298280541962477576307),(275,7626953570371634206016490975977494),(277,1121530463137489065),(282,6899897523071393882256),(283,39881261899389527615105452437173174303),(284,9150666051479267647654),(285,128102769434758),(288,1116994970222682142),(289,1085468127255675049),(290,1393949039022681677936019624959045249339228186),(293,95669055742090),(294,6530440166857433669654),(295,14351832620417824284678),(296,127006882013353),(297,16980508762),(298,8264852994036614610977),(299,9298276029017134923869),(300,8301989710652933456032),(301,15052993577442286829597),(302,1139547609419407541),(303,76170591286023999340290080),(304,1139537714419048656),(306,297135835857889432578000748568),(307,13873000950870357991480),(308,15052993577442018517068),(309,623988277582909994478114914452),(312,104576695600647841765367834),(316,96723363845178457974456352),(317,76171514199764864320528555),(318,8264952087524081336353),(321,86747290529857163462180890),(326,6530440166857433669658),(327,8264852994037084373025),(329,123616834470152191827386402),(331,5571313074861752188959),(333,6973711529761297465501),(335,1085494518957334697),(338,1008893187748577313),(339,1040432126954569774),(341,511804786755282129721090455014657052999714),(342,981886983817388059),(343,1139547610359275729),(346,66196068168295132548989075),(347,14315123814493300858897),(349,792357796619683900137452863518),(350,64470093344386203849759068954793607185),(351,14429511713),(352,8855446079355061403737),(354,8892371076209278574706),(356,1044962122311000233),(358,86447494099215538185011232),(359,100617327632498),(360,11806208971389616201745),(361,277330306866150144393750085666),(362,16644882552),(363,1418683914360455199),(365,71946777714159531832689697108019986472),(366,1121528813467205789),(367,309504657079788835163043348512),(368,968360791504986145),(369,435601975798364899486815421310841001345046),(370,1013428126947156118),(371,114859759342597481028821024),(372,127005874454574),(378,711652313672458273),(379,1013428127752511641),(380,1085491220019650705),(388,14362820694),(389,121509995192518),(393,136351858450599),(394,8523377664980147126387),(395,123155906437153),(396,47688224791941319975341748846529298454),(397,299616249482075199291347124249),(401,1121499123901980838),(405,123617129618052973334986786),(409,326709456805972643791691455264168085807130),(411,72846304000421596683501674),(418,86871887953953),(424,36573843362474465589395478),(430,94905288935630121780789279),(433,10604478497),(435,1020135437826175646525613670425),(436,9798271006),(444,26296165943667166837727254),(445,36574286124867380446691360),(448,788216806677946401),(453,1085491220020125900),(454,1117015867454496920),(457,1139537714419007696),(459,86446239720617418101612566),(467,64987621918987124745617555),(469,86871620321313),(470,5111761497232397998807281349951518),(471,36573585103551081893584918),(475,139103657795805),(477,9150670554528602521798),(478,8523233532200489115763),(479,123709622509772),(481,1859699),(484,227051298873366),(487,2398342468350616248337),(488,1040455773166362759),(489,131951194357894),(498,11584848044704326213661),(500,9150670556178675351720),(501,44131105699797613446176797),(502,127008425828554),(504,15503646784),(505,56826413324833400894414988),(506,1080950781652107297),(507,8855279414832968810608),(509,12765628834200420605963),(513,8302021236950171861131),(514,136904298930380),(518,76171514199764861837590708),(521,4612122915974116999197),(523,1085495068377948360),(526,4462655062553777987662172801679512),(527,14832738439),(528,1117019166458962054),(529,123709622419609),(531,1080950779504500769),(532,1135044011469996236),(536,1040455772361121967),(539,132506251927705),(542,309519165554827392302450991121),(543,6863017558368448749683),(547,136903762043084),(552,9335174030110903509197),(553,968360791773462561),(554,1085491220020125856),(555,8892344073855115559072),(556,846816880043695580120248672326),(557,1085491220020101280),(561,2312442299146564760276648040136722),(563,136904701657289),(564,1288077325875019807),(565,12470404365078758055954),(567,12470512453668838203410),(569,118211795902578),(571,16644964472),(573,117112149532786),(576,849264650346164774728439889952),(577,121510733349021),(578,136903761952921),(579,981901281160478835),(580,1013428677374443677),(582,4868318102953192130084776423186457),(584,139103053611165),(586,4612122915974116933661),(590,123709286916241),(591,16174973137),(595,1035949424625729650),(596,810744701695393960),(598,127008761110663),(601,2515308503280075556285756197109812),(602,842273747646120104),(606,1121520017105748125),(607,126458401448087),(609,9187564043223227007144),(610,1121528813870399686),(620,1040451924875731091),(621,76473745654661373983588528),(623,98967590625448),(624,1085491219214500000),(632,1085494518890602715),(634,132505379881158),(640,27808651527870649867649046),(641,9335137995266167873751),(644,11806208973589176360985),(648,75264524642103368145567896),(650,68462949890891963628448042178331508792),(654,123709890977992),(656,1445703312832987167),(657,37783174906860529969782809),(658,121510196109427),(659,837768498281513018),(660,16711606407),(661,309521584070535900715809177632),(674,86742825904327641916506138),(676,9187514496482983674060),(678,1121528813467689120),(681,309521584070535900715808981017),(685,554663028669101740723697614874),(686,131953476337832),(687,123709890822301),(692,4482848325663525781442146834940040),(693,41875225666782005104206695762565955729),(694,124829265238709666251997271),(695,1013428127618662560),(697,4462672391598191393412995985096819),(702,123706937647249),(703,136904298438801),(710,1621353595046060072),(713,136355079839911),(714,9335151509361906786461),(715,936857585822449803),(718,98967590600871),(719,72844680538322124993282214),(720,1139547611097391308),(721,1139547611366039761),(723,75264524637605818181222600),(725,36573216069578322816008223),(726,1288061931168718877),(728,3247018808625517027353),(733,1080960127635341424),(736,13282160193960348811304),(738,1121528813870399664),(743,1121528812863619241),(745,1085466478256726191),(746,9150666051479267508390),(750,571994192503022884788084400151),(751,940939013525403961419945697309),(757,1121523315305160857),(758,11879637038),(763,9187564032779745624237),(764,123709487816849),(765,8892371096552592826482),(766,76171514199764863985188979),(767,123709823844564),(775,37783101264017565484982304),(776,36574175444400737622622240),(777,36574286205931623916429337),(778,13023964301730452537376),(779,123155973898273),(780,1013424278790725789),(782,123709823385753),(785,123709756219537),(789,75264524642104469267742834),(791,8486511197880870289497),(795,16443531378),(796,8043465012764586795031),(797,15235440754),(798,3394610782210772688922),(803,13872496542212319518776),(804,309521584070576445756839034909),(806,9150666051479267893363),(808,6863017558367844589683),(810,9150666051479267909847),(811,849299712404793168039778713625),(812,136905641074802),(813,136905640812658),(817,123709554950301),(818,1116992772810154000),(819,1135043461982355571),(820,64987289796530653948436616),(821,1135041810500321395),(822,1013431426891849943),(828,11437526309087280939033),(830,118209782112370),(832,26296534919090934823247901),(836,2072690),(839,1794162),(840,5387097863744826122273),(842,138553096355955),(844,4888575734109611382464715327537177),(850,15503917271),(852,9335174030106943537182),(855,11843201539279130345503),(856,14315123789751604543522),(857,2312442300355490579888528234397714),(859,15089887040847405711394),(860,1020135437826175645975857856537),(861,3514655),(862,3547451),(863,79172421369905),(867,136905372786903),(868,10551929440923711389721),(869,136904701649111),(870,9187564036076602826866),(873,1121530462063755417),(874,3547423),(876,4543710409148386094868209466605594),(877,11807033199944372977696),(879,4125806661722910743014263376384913609589063714),(880,720663362091032723),(881,3186983),(882,118761685672083),(883,1121528813870391472),(885,9298280537012527595635),(887,1080960127635374192),(888,8265127720761850642528),(890,3449143),(892,3547447),(893,3383611),(894,3416379),(895,8855477611153750958195),(897,14020088512500852293692),(898,968358042658750528),(899,9150404784419448447030),(900,711649014735487006),(905,3547457),(906,68008497545426953695215750),(907,1966310),(908,3187015),(910,19647258430245742634549270),(912,1040455773166420145),(913,1134992875118633051),(914,14497276039),(916,1013429227599626264),(918,3187027),(919,1040432131183132718),(922,284755528881373903497283764246),(923,3514711),(926,116010826260627),(927,3383643),(928,27808651527885493341773846),(929,12215263399),(931,4888575735318684794046332956573725),(933,299616551602849651702133833759),(937,8523413693779313803432),(938,11437373169657520209951),(940,1080944184179867760),(941,702641815480746012),(947,788218455946100880),(948,1116972981198831736),(949,3383667),(950,3416435),(951,123709555343393),(955,11879669806),(956,80273610948714),(971,5050916748228279694518374927663136),(972,309520072913274905323253260317),(976,1085494518890561751),(988,1040432681274695731),(993,684627416971264024),(994,123155503128600),(1002,123709487775768),(1006,65289927201415417851723914),(1011,1116994974383554617),(1025,1139534415279685789),(1043,10200932376),(1049,819735405792378934),(1051,837749804301860922),(1053,80273610948672),(1058,981864992377716826),(1059,1008886590141939808),(1060,139104932995288),(1062,103371201321300479883870230),(1066,7708108006276379231926934898696224),(1070,1532018),(1072,1135006073687965820),(1073,819754099772031030),(1075,1013393482733314071),(1077,96723363565939879458504734),(1079,12618090910408166268950),(1083,309514329630174497402702397472),(1085,1116992773347090489),(1087,9297978754048064987190),(1091,8855419042361449373723),(1099,132506252083360),(1108,14430126215),(1112,6862873374452841963543),(1116,8560329705972183736494),(1120,846826250805483333048840445974),(1137,123155906756641),(1138,126035128903319903525101618),(1139,1008892086827352125),(1144,9298280537014675341427),(1158,9187564043225643262066),(1168,828762947421626482),(1170,1121516168412733555),(1172,118211795427475),(1186,981902926334189683),(1189,15435964432),(1192,3383583),(1195,9150621011629736509529),(1196,1117015865104793657),(1197,986375740105891990),(1199,10551947470165694996502),(1201,2398328957551801262102),(1202,3449209),(1203,3088705),(1204,37781108803955435071840278),(1205,1085494515534741673),(1206,12654984380961251581974),(1208,284752808613717738307371589654),(1210,3088737),(1211,309519768837001462063827255318),(1212,36574286124865180886564896),(1213,284752808613717738307371589657),(1214,8486484160886587252763),(1216,3088695),(1217,9150296712869919252510),(1218,1950108670390173727),(1220,842261101920067731),(1222,75264524664630714949877934),(1226,86441553801713007995387935),(1227,708131022280062442320593084447),(1229,131956428562528),(1231,16108011584),(1233,1288079525166710815),(1234,10551974509357860085791),(1235,123155906691105),(1236,16107651130),(1240,123709823385745),(1241,9187564043223428407410),(1245,1288082823433150489),(1248,995363693812990016),(1249,1044962122311065775),(1250,1040449723704696946),(1251,2398346971950310744086),(1253,309521584070576447957808676896),(1254,132506252411040),(1255,968361891486449817),(1257,16107618358),(1258,436899197002965021),(1259,3514721),(1261,37782916774043986778521632),(1263,19647110851797799735123990),(1265,309521584070549411513952895005),(1266,707150362641645626),(1269,2580767),(1270,37783211917454912755327005),(1271,1134987379708313724),(1273,139104395993248),(1274,127008023118026),(1278,824250001945419890),(1279,1008893737504391264),(1280,132506252296390),(1281,3383607),(1282,309521584070535900715876286496),(1284,19647258430258388293386262),(1286,2810167),(1287,3449175),(1289,1008893737772933153),(1290,3383639),(1292,10588822942266880737311),(1294,7896026205551691227270),(1296,1040432131183337622),(1297,9150593984536427307062),(1299,3416445),(1304,824241204979908742),(1307,986406526632845459),(1309,3416411),(1311,41875225666765077449196669880588877850),(1312,12765664863547799822362),(1313,7932816104309470052406),(1314,15237528551280588808214),(1315,9150593986729276547159),(1317,7674737343057508827270),(1319,66497856869814173953056908),(1322,16107421726),(1323,72846525428928117323718822),(1327,102810176348224),(1328,12482723887),(1331,1085491216999882918),(1332,9187564042676491477209),(1336,972895731307700371),(1339,11806461178467179749408),(1340,8486340030308973068315),(1342,842274297670213779),(1343,132505715417264),(1344,1966254),(1345,1121520016703488160),(1346,12618090910408166268998),(1347,15033172015),(1348,15033811040),(1349,1135030266030686301),(1350,86441553675610017862246425),(1351,94905289007702009469853725),(1353,36574286124867380379582496),(1354,968361341596418201),(1356,833263249520951440),(1357,37783211994006760236449824),(1358,37783211921949166198521888),(1359,309520072027714081350872203293),(1360,3039543),(1362,37783396497499936803749944),(1363,4685689757393953241241532473016346),(1364,127558852731046),(1367,9298275992726473170974),(1369,986375739971518528),(1371,136346555850807),(1372,571996609764109550677930729494),(1374,9150404801458388541468),(1377,37782879880561336984756250),(1378,1049440979571302569),(1381,11585073225236054728730),(1384,132506722107501),(1385,132506722107441),(1386,132506252443864),(1387,12214255663),(1390,136351858401432),(1391,37222846517226809697148522232261279888),(1392,711652309847171095),(1394,9150409306712719835270),(1395,65289410557456870878118033),(1397,3210102802481504583711),(1398,2398346975798534291481),(1405,15436283928),(1406,7505115550092362133623752429551632),(1409,1860004240370647062),(1412,309521584070549423609117614102),(1413,113643639274792352479641625),(1417,123709555318944),(1418,74961702832842558600904856),(1419,1013430875927601309),(1420,36573585072016539659739153),(1421,1013412731167121555),(1423,11806479223652350337056),(1424,284753715345052498618726211606),(1425,100617461899411),(1429,37781330205426611837419537),(1432,1035948325181456589),(1433,1121520016703504534),(1434,170976205856790),(1435,2066283061724913590294),(1437,1121528813870252208),(1438,29319698144468883111936022),(1440,132505110650929),(1441,113647919311233919278841905),(1443,1135039612819579088),(1446,3579064711049474465818),(1447,10551803340134145040406),(1448,117269494144196338226946082),(1449,8892366595144202551320),(1450,127008023134358),(1451,12765709902292852490266),(1452,7674737343058112921744),(1457,238046415151126),(1458,103370832332375810365915223),(1460,16926990841650492131721238),(1461,29319698112917294823981078),(1462,26599578080272879938953242),(1463,1085494518957400233),(1470,132506252296327),(1472,1085491220019675281),(1473,1035945575999684808),(1475,1121520017039089872),(1477,1884295),(1479,10551929453568162258970),(1480,15436529718),(1484,1085494517279613073),(1485,1121523315976364201),(1487,127008761045127),(1488,1121530463808970968),(1489,1135039612819472587),(1490,12765561280205473407007),(1491,12987052816778589241376),(1492,614085967264501865862003212471),(1493,36574286156395326617550880),(1494,292764215704543257),(1495,1121530461929537689),(1499,123709354016928),(1500,1585381974309797920),(1501,1121528814205984976),(1502,1292661194280861752),(1503,86441553801710807428620317),(1506,34759975017706602023346201),(1507,72846267147485091458515120),(1508,119860727742662),(1510,1135039612819472588),(1513,123617277192009961460531234),(1518,1859771),(1521,123708816728209),(1523,1085491220019667089),(1525,596758433233301074223644999712),(1526,5050894460773731803735194545209366),(1529,127000640020519),(1531,14631510217),(1534,1544770410074472480),(1536,9298167939323516395550),(1537,1013412731167154326),(1538,6899875013319594303622),(1541,97025189417681388663668792),(1542,14462751814677760114728),(1543,13651113095330674655303),(1547,710650428004830577800832614425),(1548,1035947225669828810),(1554,1558357077675171922),(1558,8117553798962190958742),(1559,309512515282083774287235506198),(1561,111838699131638170830815282),(1564,1121523314298642585),(1565,127008022683795),(1569,299610809352780439751368302624),(1570,127008761258150),(1573,29319845686869884500394006),(1574,1040451375120122060),(1584,1135044011469701289),(1586,12214657078),(1588,11806461178465904492561),(1590,569518310358178036727345963040),(1591,11806479192865622130720),(1592,98416425255046),(1593,11806479192865622065184),(1595,1139547610493149365),(1596,842273746773524627),(1599,100059182383134),(1605,963870386419859479),(1606,5050916748228279694518374927654944),(1610,1932097572362125344),(1611,1121530462130856089),(1612,127008023134231),(1614,968376734960574611),(1615,127558852821207),(1616,127008761372838),(1617,14362001441),(1619,16643981425),(1620,8523413693779313803398),(1622,11437499272096421175334),(1623,1040453024588947664),(1624,10201391128),(1628,968375087236817043),(1629,1121528813870399654),(1633,1049465171377447046),(1634,309519770017737200168606105631),(1635,136905372827849),(1641,10603585566),(1642,3209985700644520198175),(1647,56826413423925238221193367),(1648,810742502202261534),(1649,98967590600768),(1652,1135039612819210412),(1653,824242854582894622),(1658,702645114417717281),(1659,8264857502583775559738),(1660,64986662602727998372716577),(1663,968361891486474387),(1665,136351656902713),(1666,7932924197847889428614),(1668,9187519004480523149459),(1669,74962256293718157952106630),(1671,127558852501670),(1674,8892141388779454971934),(1676,15436333086),(1678,102266997956777),(1680,1135039612752502985),(1681,1121528814205984944),(1683,12987070831177367224352),(1684,9335174027362191507637),(1686,12618009843414642122777),(1687,1121523315976298665),(1688,69521389070624137638641798),(1691,34760011924705551143452694),(1693,1117015867252736089),(1695,986380138286637190),(1696,1008889886528970839),(1698,96768768655499),(1702,1067455378080784550),(1706,103916131229846),(1707,1008925627905581208),(1708,3357676757270472687647),(1709,127008761323686),(1710,824246703410618515),(1715,824246153520562329),(1718,1121523862846480534),(1723,1135039612819472525),(1725,8043492070650799120522),(1726,616559126079233723450562674832),(1729,74962256293718160435437736),(1733,9150566931049000927325),(1737,6899906541816393212058),(1738,6899906537418346700947),(1739,123155906789409),(1740,10403110942),(1742,1040455772025577647),(1743,7784917850759610236959),(1747,71636972226331059042861204),(1748,1040432681274720431),(1749,8080516174183870578843),(1750,11437499272096421175318),(1751,1121521114201645228),(1752,810742502202212376),(1753,98967590600810),(1755,828762948898177171),(1756,1884207),(1759,75264524642109965081100456),(1762,12987052816778924843040),(1763,1008905284121591904),(1765,86445058993852977741291542),(1766,7896044219949998620695),(1768,810742502202146832),(1769,1035926881885814886),(1770,11437373169657520111647),(1771,123709823778905),(1772,44131105699797613446176793),(1773,1121528812326477993),(1775,968367938397724810),(1776,16107962464),(1777,14027128969),(1778,716157013416132753),(1780,6973711533059362496566),(1781,132506722246832),(1785,6863017558368784269427),(1787,126453636219014),(1788,16107405340),(1789,16643981359),(1790,15436791894),(1791,1121530463808970936),(1794,1040455773166420142),(1795,86871888756769),(1797,123709554950289),(1798,1085491219751231641),(1800,1105966),(1805,8486470650642897944723),(1807,194065950040086),(1808,235847391895578),(1809,4611951758295341195293),(1810,309514329630138465305336471574),(1811,2398328957551801262106),(1812,16912449583),(1814,8597218666330316988586),(1815,16107913306),(1817,792727003308638254),(1818,96768433111086),(1819,824246153520504977),(1820,1121528813870080169),(1821,11806208971389213605905),(1822,1425511),(1823,1425515),(1825,1138734),(1826,14020088509750865256508),(1827,1035945575999668363),(1828,1121528813870096557),(1829,29319845722928919699783711),(1830,16107003968),(1831,1425472),(1832,15033311328),(1834,1589820698388586525),(1835,1121523314097250473),(1836,65590940765836210233147423),(1838,524335),(1839,309519770017737215563647942678),(1840,136905372278929),(1841,7505105637502890508614596360028190),(1845,828762946549137542),(1848,596758430023418982762189094944),(1849,37782289463144991374442527),(1850,76171514199764864320585902),(1852,1121528813870317752),(1854,76167713706561583562072155),(1856,871585958027008451779867836448),(1857,1085494517749383337),(1860,1022417731935420554),(1862,113643491624268673533354039),(1863,6973711525362110013470),(1864,1035951070201561121),(1867,1116992773749678110),(1869,1135039612819316912),(1870,1135026959979126877),(1872,1035914782559707169),(1874,37782289463144991978422303),(1875,123155504037921),(1876,10552519497145815744544),(1877,10551974491763392094230),(1878,1117024661197946937),(1881,1966144),(1882,96718677800160054364004384),(1886,1022435325195247754),(1890,1135039612752101545),(1891,8892371094903124000944),(1893,86446239585456102966550550),(1894,64986551913254707258335368),(1895,1040455771018895529),(1899,1008923974476578905),(1900,80273610948655),(1901,4612122900030191558685),(1903,64987511238522682488291475),(1904,16913318012),(1906,74961702814824861019668632),(1911,963853891262038105),(1914,842273747645841542),(1916,15436562490),(1917,15436316700),(1918,15436824666),(1919,26297162157928486757777430),(1922,9150666047630171045977),(1923,9150593984536695742522),(1925,968376736571383955),(1926,277330306866190676790396420130),(1928,8486322015906839584791),(1930,16107372568),(1933,8892267494516890919078),(1939,1884224),(1942,123155906379809),(1943,1008885488482263073),(1944,9150296712868308394014),(1947,8523238035801190350995),(1952,1966127),(1955,1044962120432017454),(1957,9298280541963484373200),(1958,968376734893449369),(1959,842269349062525062),(1965,132506722214096),(1967,1040451924875935949),(1972,15200680102428179562528),(1973,1040432681274703918),(1974,96722588789153246367678496),(1976,1040451924875460755),(1978,1121528813870252205),(1984,10671497262),(1987,1012672734756945604285275889698),(1989,12013920402),(1991,1121528813870391469),(1992,3210102802479893921814),(1993,284752505349182113926925770781),(1994,284752505349182113926925770778),(1995,15827824379233628250182),(1998,132503030800430),(1999,11437499272096353927190),(2000,1044962122311065646),(2004,9335174030110903435433),(2007,1884319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2532761 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf60be868b0079 0x156424180350cd1 0x5ec176826a806b 0x2fc23e8edf006a) (w 0xafc0c9805104aa 0x1a5c4d38d9711c6 0x54c0a78254806b 0x365c01e8047006a)) (q (w 0x188c7034035857e 0x13e41d5403d832a 0xf42a885f90b0a 0x161201ac193006a) (w 0x3aca01ec551011e 0x152c22b849d19ea 0x64c2c28b130b12 0x100c67a883a808f))) (q (q (w 0x13bc1df866d038e 0xf451b82bf008e 0x64c0c880ef0202 0x6ac17b87d4807b) (w 0x5740a58ab30eb6 0x64c51b82bf007a 0x6bc03b8dd0807b 0x1d6c0fa81f303e2)) (q (w 0xafc0ae814b1566 0x642023c193146e 0xafc3ad81ab01f2 0x33d2028c193146e) (w 0x64c02889cf00d2 0x6a403487a680a3 0x1fbc41d89cf0faa 0x64c51b82bf00a2)))) (q (q (q (w 0x2c5c20e861880a3 0x11c02889cf0aa2 0xf60c9803d08e2 0x443e280f91bc9) (w 0x211c41d81bb0372 0xf40c98a37057e 0x1bc2023c005006a 0x11c0ae814b036e)) (q (w 0x64c01a8a37007a 0x133c3524035857e 0x284c34889fe807b 0x1dc75380ef0366) (w 0x11e15f81930c2e 0x15ba028c1a10fa9 0x17406740698326 0x20ea02ec4f9028e))) (q (q (w 0x13e4394805d1bb2 0x64c2b18cff0b06 0x684394405d857e 0x64c2c4808f89f2) (w 0x33c02e8068819f 0x2a546f1817480bb 0x6d43ea80f909f2 0x20ec00881f503e2)) (q (w 0x1f40c98cff057e 0x10bc264406980ba 0x6440268169016e 0x1a4047805101de) (w 0x11c01a819300ba 0x64c27c8e0a808f 0x11e03b804680a3 0x1d6202ec4f90b11))))) (q (q (q (q (w 0x68c3da40698102 0x180c213408f9046 0xa205bc6a51d22 0x2dc4cd40298cb2) (w 0x113c0e986a51d22 0x11c47189a7088a 0xeac0598e06816f 0x2de05b8047089a)) (q (w 0x64c1d5805d134d 0x33e05b876e80bb 0x182c0a3c0790125 0x33c74880b700ba) (w 0x38f474840cf808e 0x1e402380cf09f2 0x33e02380b700ba 0xe620a5c6071e59))) (q (q (w 0x1e401d81f903ee 0x158c030806d02d6 0x33c170403b8766 0x17605b804700ba) (w 0xfb2067c14b1d21 0x17449481090832 0x54e27e8ae68297 0x52c0308c3b02f1)) (q (w 0x3a40c981530212 0x52e05f805d1252 0x52c4d384f90399 0x3a402382bf0326) (w 0x52e02380e908a6 0x24a02ec6a500b9 0x52c15241538546 0x11c02e84f9057e)))) (q (q (q (w 0xefc0fd803a8297 0x6541d5804500ba 0x11c05b814b11c6 0x5da01ac193006a) (w 0xa3a01dc0cb071e 0x64c02f839107e6 0x365c4718035057e 0x2c1524045934e)) (q (w 0x8cc2b44047857e 0x5e400780331d9a 0x53407480bf0076 0xafc0c9804704aa) (w 0x269c6cb88e3006a 0xb1c1d3403b808a 0x2b9c0198109001e 0x19a40a680e9017e))) (q (q (w 0x164030825503a6 0x365c4d380450076 0xd415f819311c6 0x6542fc83aa8067) (w 0x1dba01dc033021e 0xcc01d87d509f2 0x381a022c033089a 0x1f5427c80450cc6)) (q (w 0xce01981930076 0xee33281a31d2d 0x300c03b8dd901f1 0xcc64e807d1076) (w 0x11615f8193006a 0x33e43ad805107d5 0xafc03e883b008a 0x64c01a8033193a)))))) (q (q (q (q (q (w 0x65c0cd8190808b 0x64c08e81b101de 0x11401a8033057e 0x4fc0dc8116808f) (w 0x11c7a687c51d4e 0x64c01a8033008a 0x3cb403b8f2e8067 0x1162b88035918a)) (q (w 0x15e2023c0e903d1 0x77413484b907ae 0x254423440518a86 0x11f41e6877880b3) (w 0x17600284c70996 0x1b6c33b84351681 0x275c385877b0af2 0xc046d686f71406))) (q (q (w 0x11430889350cde 0x2d0c36d405f918a 0x19bc022870b0ef6 0x8942d485c0816f) (w 0x1d8c34688ad195a 0xf7c207893b016a 0x19dc32385790c8a 0x280c4b289d70cea)) (q (w 0x245c385870f0e22 0x2d646280450c22 0x9dc065cd4d0125 0x2da077c285040a) (w 0x1bdc50189d71772 0x62c04940b7808a 0x32b4102827701f3 0x184449a80b7050a)))) (q (q (q (w 0x7f418088c5008a 0x43c34688ac821f 0x3a743498278821f 0x2d436d810f022f) (w 0x43e022866f0602 0x2d46d9801f022d 0x11430889350cde 0x43e0878301118a)) (q (w 0x24c0c58045022d 0x18a474182311b72 0x19bc18086db050a 0x22b208bc1f7008a) (w 0x1aac34680ef195a 0x25e432186451276 0x2dc0878117086a 0x1b6c30889350a5e))) (q (q (w 0x29dc1b7866f0602 0x2d64628045016a 0x2de2d283b715a9 0x22ec481849511e9) (w 0x91c04940ef8fea 0x45e72b8092821f 0x38fa08ec86f1201 0x25b4437413f9b3a)) (q (w 0x57630a8d268297 0x19140218c0f1509 0x1dac50a853508ca 0x12da0b4cd270e9a) (w 0x259437a8a0f044e 0x228c72f88b482eb 0x119429a874082ef 0xcbc59a8dac82f3))))) (q (q (q (q (w 0x2f1445d88891146 0x376c049417d81ae 0x1061cd80408317 0x148463941979b5a) (w 0x4d428041a18526 0x283c0ba811c8353 0x31ca08eca0f109a 0x1c4c37c86bd032e)) (q (w 0x19dc4c08cac832f 0x38c7cf41ab8b7e 0x6d604887588367 0x20a474b86111049) (w 0x38c59041b79026 0x3c440718c648373 0xa7401241bb9a32 0x23144cb88ac804b))) (q (q (w 0x22d20e3c8fb1126 0x736481889b132a 0x1fd448083310d01 0x34c58141e59112) (w 0xdd47b68aa70e16 0x63a0f8c7f71216 0x26520c7c0e30662 0x24ea0acc53502b2)) (q (w 0x2ae20fcc9410c02 0x286423441fb8782 0x89e2e6855e844b 0x22644a383771595) (w 0x34c55342319196 0x91e15683970467 0x30bc1ae83270f71 0x9564af86cf0dfa)))) (q (q (q (w 0x50a072c37701c9 0x8446d48df31b6e 0xddc11982548287 0xa8c27042338282) (w 0x18404b816a84ab 0x31347638caf00da 0x25c5ac416b889e 0x112c65083cb1d8e)) (q (w 0xf601e830884c7 0x13bc1318caf08b5 0x19da135c44b0f42 0x12443bd8143064e) (w 0x29c54287ed142a 0x295c2df83091e0e 0x270c6508c450782 0x229471f82111b3a))) (q (q (w 0x29e1e188b3115a 0x10d41b7816b1495 0x60c4d18b4d0a8a 0x1a9426783cb0282) (w 0x23144d182830126 0x36740498a891c7e 0x5ae0a084ad0796 0x189c06980af0179)) (q (w 0xf0452b842f1f22 0x9cc1088d9d054e 0x283c5b2426d8786 0x2d3436883f9086a) (w 0x11940a089a31ab2 0x38fc49c84d704ef 0xc24232826d1512 0xf0c053814102d6))))))) (q (q (q (q (q (q (w 0x16c45f587de814f 0xc240a183270242 0xa9c6508a570782 0xf0c13982111b3a) (w 0x112c1c984cf04c2 0x10dc1418ea88287 0xc240a0831b0fb2 0x38fc13188ad1272)) (q (w 0x27cc1e181430126 0x372a053c183014e 0x74c3e44143886e 0x2ae476380d50886) (w 0x1a941e58721099e 0xe8a0b5c8811166 0x1c3c21a85bf15a6 0x3c1c0ba811906a2))) (q (q (w 0xc2407188b3114a 0x1b440a187c88233 0xe4c267817502fa 0x119407181190896) (w 0x22043f3816b0612 0xf0c053889d1166 0x74c06a87de8233 0x50e267890f16d6)) (q (w 0x1f4c3e58c950221 0x50c04f84cf03a6 0x10d422584430ea6 0x42c76385c70572) (w 0xf0c3528721193e 0xae40718318813f 0x232c44c8939132e 0x50e2328141121e)))) (q (q (q (w 0x135c15c83310db1 0x9dc445416b9446 0x5040c1816b0372 0x22f426b81b882d7) (w 0x50e0a1816b1106 0xe4c26781b90215 0x27c18481430896 0x1a5405381190282)) (q (w 0x29e1198092813f 0x231449d81199ce6 0x50416b82308287 0x5f61858bc882d7) (w 0x224c48484d716d9 0x27c34442319272 0x21403f883684c7 0x27c45689c51c7e))) (q (q (w 0x351416781e684db 0xe8c06982851442 0x79e108871316c6 0xa0e4528f071a4d) (w 0x112c126c24d1e35 0x299c29383411b9a 0x34740f387570506 0x84404282c5064e)) (q (w 0x9b471f88b50306 0x27c131889d115a 0x367403f81e884db 0x40c5d4428f810a) (w 0x27d41d983b907f2 0x2a1a081c3cb189a 0x11cc5aa80d316d6 0x5040818435093e))))) (q (q (q (q (w 0xc82081c6a5099e 0x22475e8add019a 0x3a2412880970552 0x13e422a8ec70b2e) (w 0xf2c352844b04d6 0x24c08185fb138a 0x60c1e589c5051e 0x3032066c26d013e)) (q (w 0x10ec259818503d6 0x15d45d385310a66 0x3c448886750cee 0x2ba081c927128e) (w 0x93443080af81a6 0x1e14081844b14ce 0x8cc0f387bd0eae 0xb1417483271a3a))) (q (q (w 0x9cc03c8211010a 0x40e184860d0b4a 0x3340818e3f0285 0x33604f826304da) (w 0x127c27a841b0c49 0x13cc0e982850b7e 0x25943e483a30cee 0x1d5c3a880130e26)) (q (w 0x229c2678d270826 0x106c5f54013906a 0x2294225838b1402 0x22d444087e70026) (w 0x4e267889d1166 0x3a404c8e7d1749 0x11843678b551476 0xfe40428d591346)))) (q (q (q (w 0x31344fa838d0802 0x30bc48840998d4a 0x340c5aa80d316d6 0x110c24f81d308e6) (w 0x1a942678099086a 0x340c14641038282 0x40c22584f91d8e 0x312a081c1410d4a)) (q (w 0x14d423084351932 0x133c45e855b0132 0x26646681410d4a 0x340c5d18bbd1519) (w 0x112c27c8a010226 0x220c46580990ae2 0x17ec26780130206 0x98c04f86a50796))) (q (q (w 0x8a43594099819a 0xe1c1d187551d1a 0x193c38986f912ca 0x1d5c3a88c430276) (w 0xa0c29a811f1526 0x229c18488a51e0e 0x2faa081c8b3106a 0x2f2456a841b099e)) (q (w 0x44e225817d1402 0x47e15681070e39 0x47c21b86990f91 0x40c22581130782) (w 0x22d444087e701c6 0x98c04f889d1166 0x226a081c0cd0612 0x249c0788911031e)))))) (q (q (q (q (q (w 0x3a945ab895881e3 0x28ec5d2825701e2 0x10cc1fc89a30d9e 0x3c44a3413b8282) (w 0x95c05c899481e3 0x1d3a0bec1411132 0x222c29a8d2703de 0x30ba0c2c1411446)) (q (w 0x5f40c2833101c6 0xf0411880f106ee 0x22f209dc1410276 0x220c46688cb02b2) (w 0x10dc3f0413b8276 0xcc407186b9023e 0x251c0e6889b12a2 0x14f45618746823f))) (q (q (w 0xddc44981150fd6 0x7bc0598d8a82b3 0x30bc55b833110f6 0x5644ca80e30d9e) (w 0x47e0a0811f06ee 0x15c1dc83c11791 0x10dc24487cb0a26 0x289c50785df0fde)) (q (w 0x1b3c36886fd1476 0x233446588c5132a 0x4ec690811f1106 0x40c066830904c6) (w 0x224a0acc09f0132 0x38944ac417d830a 0xddc0be80e3185e 0x2daa078c14101e2)))) (q (q (q (w 0x232c45e80e309ae 0x10d422580f11106 0xc24081814102b2 0x334131809f0132) (w 0x2d5445480468133 0xfe47028d5908c2 0x31344fa8597071a 0x11e1e586a50306)) (q (w 0x36c6178e251179 0x11cc6818b5501a6 0x113c221849f03a6 0x1a940498047086a) (w 0x25c4548088808f 0x115476385970c76 0x4c023844b04d6 0x27c35283cb0bf6))) (q (q (w 0x3340c1809904c6 0x10d40788e5c8027 0x47c72740478276 0xc2408180470896) (w 0x27c04c80930026 0x23ea009c0cd04c6 0x11e1e583c3027e 0xc9c16185dd0499)) (q (w 0x211414e8651001e 0x3674217807f1e36 0x84404283c316de 0x4c45d811b008e) (w 0x259c33840478d12 0x188414285bf18e6 0x19c2044c6450c4e 0x1c4c4b28c731682))))) (q (q (q (q (w 0x17a434e87950f22 0x22632283770112 0x2661e589c5051d 0x1cb406e846f0031) (w 0x14fc07d81890e32 0x2e9c6e284390876 0x240447b88f5148e 0x10dc31c824c813f)) (q (w 0x264184809f0896 0x1d5c3858951048e 0xc9c0f3839f0e72 0x84416280850f5a) (w 0x240c1bb85a500f2 0x23ec71f86951146 0x11e00988bb008e 0x327c26782050355))) (q (q (w 0xaaa04fc6a51942 0x291c7468ba707be 0x2404198884311ea 0x10dc35c87d0819b) (w 0xe8c1b980cd0896 0x275c385877b14ee 0x7943aa86f71406 0x16941e1809f0612)) (q (w 0x22ec48083310c1a 0x228c02388890572 0x1892066c6890026 0x31344fa841b04fe) (w 0x38fc2bc8aa9086a 0x19dc47d88f50b7e 0x1a941e584cf0226 0x36c2d5830881b7)))) (q (q (q (w 0x1c3c388896513ae 0x33448183771d6a 0x240402388890662 0x4e00988a31176) (w 0x2c52023c0791511 0x11a066c44f039e 0xcc05180cd034e 0x11e00981830326)) (q (w 0x11406dc0791c7d 0x28c0668047117a 0x60c00981930066 0x133c3528f068027) (w 0x3361e180f4808f 0x389a078c0131351 0x33454040fb8282 0x135c35283088207))) (q (q (w 0x47e308811b899e 0x33630280cd0125 0x8da081c0130205 0x40c00988951d5a) (w 0x1f9c30888a48277 0x1dca09fc0471166 0x56615c86df130a 0xdc40ac832d1c4d)) (q (w 0x169414c81e106e6 0x329c09d41598282 0xc24511827682fb 0xcc44ac810b0d4a) (w 0xf43084185827e 0x1e8c3d781ff007b 0x63c14c8e26831f 0x1e409f8141030a)))))))) (q (q (q (q (q (q (q (w 0x4ec302809302fa 0xcc401e413f8206 0x23f447a888903fe 0x40c009813f1202) (w 0x248c3008158807b 0x4fe44c88b310b6 0x340c0bec86716d1 0x1a5c09f87bb0402)) (q (w 0x22640b581410572 0xcc44e9413f9166 0x5f209fc13f02d7 0x1a9408584f90572) (w 0x1fac14c83ce82fb 0xc247ca81150f46 0x48c0a0813f02fa 0x40c009813b01e2))) (q (q (w 0xf60098e2f007a 0x69c4858183062d 0x4ee01e80130207 0x1c039806d0eb1) (w 0x4c0c180cd07ea 0x1a2066c03d0276 0x1a61fa807300da 0x2bf2036c1230f49)) (q (w 0xec0868dad1542 0xcc65181930756 0x24c03c80950572 0x38c034806d0c0a) (w 0x4c0c180cd012a 0xf401981a31946 0xee0098eb30276 0x7e201ec6550d49)))) (q (q (q (w 0x4c4d481190d12 0x1b60098e2f0076 0x3942039c6b704d1 0x2142dd40cd83fe) (w 0x547a0810d8126 0x3c40a0803b0026 0x180403c86be802b 0x5ac3028e270126)) (q (w 0x3c400a8ca70282 0x4c717806d0026 0xd8a00ac0131d66 0xee0cf8183033a) (w 0x18045408079011d 0x5400981030076 0x4e0098eb30306 0x1bec0c481c306b5))) (q (q (w 0x561cf870b12a2 0xb4c2bb89750ce5 0x25e4272838300ea 0x1b60f681888077) (w 0xca438086b10d76 0x23e14a82910082 0x226a01bc03703b9 0x3c626b89cb1886)) (q (w 0x2444081c0e312ed 0x48e07181748233 0x1fac55e8103100d 0x27044b487ee8207) (w 0x4ee2b885190aa2 0x64c0c18b810145 0x5ae6ce8092827f 0x2a9c0b780d3169d))))) (q (q (q (q (w 0x5f61bb81330a8e 0xde48b884f006d 0x1465084d903c5 0xcc404f4185895a) (w 0x1d20c7c6a50216 0x1e1421d871318d2 0x19c45d58a051526 0x22d43288645064e)) (q (w 0x84434587a50b7e 0x20dc71f80791386 0x22cc45288ad008e 0x12b400288a7106a) (w 0x9c2b940758786 0x20140a784830a5a 0x10c41e3894702fa 0x38fc6ce82110d16))) (q (q (w 0x216c48789390ed2 0x1d425680051246 0x9e1e181850612 0x8440bec6511cd5) (w 0x624070824e833b 0x16320d5cb51030e 0x19c41ef81cb0ec6 0x135c3ab8785174e)) (q (w 0x1b540d58c728387 0x19144e581c30e26 0x38fc345893b06ee 0xcf419c819d0126) (w 0x135c2568005064e 0x6ae1e181850612 0x34c0a784830ae5 0x1e1436a8b63059a)))) (q (q (q (w 0xf1c2df89ef01fa 0x270c108868b0862 0x61425680051b3a 0x24ea07ec3c30306) (w 0x14ac07e8e3f0d16 0xc2426b80750356 0x3f601383c3030a 0x249c0d5c3270a55)) (q (w 0x245c71f868b033a 0x6740d5885e8387 0x3f44278e3f0d16 0x12b400284d70386) (w 0xf0c0c2830900ea 0x176c00a40fd804e 0xc9c1bb8645154a 0x1a2c0ce85bf1222))) (q (q (w 0x3f44848a891386 0x6141848075004e 0x561e184ad000a 0x251a013c0f51501) (w 0x3a43458d0312ee 0xf440f18f7101a6 0x1d644c80051942 0x1ca07ac5210741)) (q (w 0x15dc35084110bde 0x1eea039c7950eae 0x15d207ec29100f2 0x283c3a6805100e6) (w 0x62436889510daa 0x216c49180fd0d6e 0x251c1bb80e31272 0x3d444c8329065a)))))) (q (q (q (q (q (w 0x25dc4a383771132 0xc24071868b128e 0x24e444c8e3f00ea 0x541e188b3121e) (w 0x22c455c40758026 0x3d7c35283cb03a6 0x37547c3805081fb 0xe8c07e830901c6)) (q (w 0x120438986f913ae 0xdec3c28783086a 0x1914502867512f2 0x22043f3868b116a) (w 0x229c41a88a5008e 0x1d400980150786 0x6ae3458012808f 0x224c26b80e300bd))) (q (q (w 0xae466a405f9212 0x1d441ed812e8387 0x10d45d38b3d1756 0x135c322860d0112) (w 0xe41508ec4825f 0x4a40e480890892 0x2fc09780d30256 0x42c00285a51066)) (q (w 0x19243f5837701e2 0x38fc04284d71136 0x21ec4ac83311126 0x11c0c78309064e) (w 0xf0c03a8013002a 0x70c44d40f18356 0x222a094c4d70a56 0x6ac07881290232)))) (q (q (q (w 0x1d4023818f0612 0x11e00980150786 0xcc402f86010369 0x2a04184808508ee) (w 0x11c4e9864d1352 0x4c00283c3002a 0x269c06d8f2c802b 0x17e06d89a6808f)) (q (w 0x5600a8183008d 0x1d64628609054d 0x27c7b887051a05 0x27e44188cb000a) (w 0x37141be832b04b5 0xf5c37e874d1596 0x2db45b586cf12a2 0x135c0998f931d56))) (q (q (w 0x1643a640db81c6 0x14b4216862680b3 0x19c23c829d04de 0x5ec1ea81c90212) (w 0x392c29781dd02fe 0x141b7837f0656 0x1fbc05f814f09ae 0x19e41c88bf01b6)) (q (w 0xae447286cf08d1 0xf046cf40bf8c8a 0xffc2ac84f50a5a 0x19c68140f18772) (w 0x36c3f7814f01e2 0x220c41c88bf1196 0x233432280bf0e96 0x27c18484d70d16))))) (q (q (q (q (w 0xae471f80851076 0x141e180751106 0x2314465889d0026 0x60c02f8015117a) (w 0x23147268015118a 0x1a3c0094015802a 0x348428e4015802a 0x2bc126405f827e)) (q (w 0x674193812106a6 0x2dbc25680050422 0x14742c38ad50786 0x112c00981ab1a42) (w 0x1c542894067802a 0x24ea03ac0050772 0x209c45689390aa6 0x24c03a84230c12))) (q (q (w 0xf0c0c284ad00ce 0x2b54267844b0b0e 0x4c0d58d210a3a 0x9c1f880150306) (w 0x17c01340678786 0x541e180670d16 0x9e009868f0026 0xc2409186d108d1)) (q (w 0xf0c45987e701fa 0x2b5408584cf0896 0x4c0d58d210a3a 0x2822033c027002a) (w 0x2db203acd0310ce 0x10cc08183c10266 0x108c27c83ff0612 0x133c225810700ea)))) (q (q (q (w 0x2b5408580670572 0x4c0d58d210a3a 0x1f8203ac027002a 0x25dc501894706ce) (w 0x10dc6818867061a 0x42c03382b900ea 0x348428e8ad5099e 0x6ac00a80130896)) (q (w 0x9c4e94067804e 0x19c4d4407580ce 0x3ab41988ca6815f 0x2fc4bb81f8817f) (w 0xc2403a80e3015e 0x9c1e180670c9a 0x4cc6fc40678356 0x1d6083871d1352))) (q (q (w 0x19e00980670d1d 0x133c68181fb12e1 0x38c1e18ad5086e 0x4ec4b487ef1c9a) (w 0x20ec04f830901c6 0x23343048093010a 0x541e182b90356 0x232c44e8013000a)) (q (w 0x9c0338883118a 0x1452033c0130d1e 0x19141bb8a270e16 0x36b40fc86f31406) (w 0x2fc0348ca71352 0xcc65180e30306 0x1a2c02f8027012a 0x3acc009801500ce))))))) (q (q (q (q (q (q (w 0x54009868b00be 0x26c41d5401580ce 0x1a3a013c1930166 0x3be4009c013002a) (w 0x17e00982d4802b 0x17c029cb8b00a5 0x4c0068b910026 0x1aec142811080cf)) (q (w 0x50419889a31c4e 0x3bf46dc80930572 0x54033801300be 0x19e0098ee10d16) (w 0xf8406f88e5006d 0x2a74386813d0272 0x394018852b12ee 0x2e4415c83311d6a))) (q (q (w 0xddc02f864500a6 0x340098ef900ce 0x32c45a940318026 0x14e3458efc806f) (w 0x112c60b86c90282 0x2bec1db8ad5099e 0x59c28184230612 0x3be41db844b15aa)) (q (w 0x3b8402f80310026 0x19e00987170026 0x222034c5e91535 0x16b477d40899bae) (w 0xa1456283e90aa2 0x1e5438986d518e6 0x2242978b470e06 0xddc6dc844b0126)))) (q (q (q (w 0xc4009805f1df2 0x4c38b80670d2e 0x1a72018c0131e4e 0x1a2202fc59b0b32) (w 0x19e0098ee10062 0x31ca04fc16f030d 0xd741af805f08c6 0x27437e8a270e16)) (q (w 0x254419e83310672 0x268c7528df70d9e 0x3bf40a0807f010a 0x24c1bb803105aa) (w 0x4c00a806718da 0x3c9c018868f0306 0x60c06740158026 0x24b2018c0150026))) (q (q (w 0x6640d18b531296 0x113412a4067833e 0x1fe0c983ab0fb6 0x2160c181cf0145) (w 0x182c049807f0e2e 0x60c01880670c06 0xc600a819f0026 0x28a033c4370e2d)) (q (w 0x230c4cf860b028e 0x60c00980150062 0xc62e7862a802b 0x1fe32d834b0d05) (w 0x270a04ec65d0211 0x19ec2ca40af8786 0x7c405e8df31a9a 0x371c45285c90422))))) (q (q (q (q (w 0xd0c65c40db8b96 0x3f6027862681cb 0x212c3fe8a79013d 0x1ff204fc1831226) (w 0x88a04fc09f0a8e 0xd1c21f410389f6 0x190c0348d228223 0x2e840ea8377064e)) (q (w 0x1a6085889b1cf2 0x213a08cc6430da5 0x19645d741238c02 0x127c10385168253) (w 0x1a9453f8b550932 0x177c03c87b4825f 0x9cc0c18df9007e 0x289c51d86fd1c5e))) (q (q (w 0x38fc0228a88807f 0x18c4247846a808b 0x135c0b440798c6a 0x133c35289568273) (w 0x15c3ec413b9a76 0x17345a3413f9272 0x112c53485a70b02 0x5a60f48d0a82cf)) (q (w 0x24a0bdc2090125 0x9cc12541838426 0x67e13982a88333 0x24a0d1c2490125) (w 0xa0404941ab8422 0x70e1398a98836b 0x24a0e4c2731951 0x12a404941cb9a2a)))) (q (q (q (w 0x73e1398dbe839b 0x24a0eecdab0125 0x9cc70d41e59b06 0x7ae121809283cf) (w 0x24a0f6c2731ce9 0x3c6c04941f1980a 0x7fe697809283f7 0x24a100c3d10125)) (q (w 0x83c04942079732 0x83e71680928413 0x24a108c2730431 0x23404942138536) (w 0x8664b58092811b 0x24a114c2c90125 0x167c04942319b52 0x8de7c580928467))) (q (q (w 0x24a121c5d30125 0x9cc4c6408b8116 0x92614f8092848f 0x22e2125cf370125) (w 0x694049424d84e6 0x82e1058092834b 0x24a128c2c50125 0x9cc3ee42558ece)) (q (w 0x96e7a7809284af 0x24a131c5dd0125 0x754049406580ca 0x9a65cf809283ab) (w 0x24a012c0250125 0x9ec049426b94ae 0x1ee03d809284db 0x24a137c3810125)))))) (q (q (q (q (q (w 0x2bc04940bd817a 0x1161398044815f 0x24a088c1110125 0x1bbc049419d833a) (w 0x26604c809284e7 0x24a034c0690125 0xfc04940db81b6 0x24e0198ca2807f)) (q (w 0x1a1213bc7850ce9 0x19e204ec5c9013a 0x39c45d3427b97e6 0x1b840d8427f89ae) (w 0x64c40183628503 0xeac5f181948507 0xa0e141850b080a 0xa360c984bd004d))) (q (q (w 0x5e445d428f86c6 0x27ac1ae4179917a 0x38c0bc4293932a 0x1e2c07641799026) (w 0x1c0437d89d70e16 0x1214645873481db 0x1c214ac017099e 0x25da038c1d1044e)) (q (w 0xe7a113c32f01b2 0x38c4b4429b8d5e 0xa7e21b87c0853b 0x20a440d84d7036d) (w 0x11741038ee4836f 0x81e019819305ea 0xc3a150c56d0ef5 0x27434342a3941a)))) (q (q (q (w 0x13fc352409d890a 0xa9e0c68580854b 0x2baa154c3ad1035 0x14d464642ab88ca) (w 0x17ac1a584c2855b 0xd1215fc4851cf2 0x11f46fb428d851a 0x1f6428487fe8587)) (q (w 0xb2600a8aae858b 0x1c5c009821b14a9 0x29545d68f148027 0xb361e186ff0436) (w 0x38bc0ac81470f69 0x295433786970d16 0x1c5c75989a90026 0x566300884f122e))) (q (q (w 0x221c0dc83330581 0x29540ac868b1c5e 0x26a415c82cd002e 0xb0618087171d66) (w 0x52e19780d90295 0x432160c21b0581 0x86c16081590102 0x1ec1408ea68103)) (q (w 0x378203dcf810326 0x295400a81a70506 0x20675980810436 0x1d5c07a805104bd) (w 0x24240cb81a10e72 0xca40918601122e 0x3d615c83770536 0x48e002809104e5))))) (q (q (q (q (w 0x3d40acc0b30fb1 0x37e471781230c02 0x5c101829d0526 0xc0452a82cd0a46) (w 0xae404081f90e2e 0x20610d8eb31352 0x1804485821b084d 0xa3400a40f5806a)) (q (w 0x86c0cbc0f514aa 0x1a24040cf410102 0x69e30080348343 0x47e653811f1ca1) (w 0x46c347815d1c5d 0x47c4a0890b127e 0x2041808eb3017e 0x3d438b81a11352))) (q (q (w 0x6840fc40bf9e82 0x3546178e2e823f 0x1f643478823065e 0x3da212fc2a50436) (w 0x71c74e89510c1e 0x1a3c30083770602 0x180412f80170342 0x2fc7598717023e)) (q (w 0x71e18080811352 0x18040e3821b1045 0x265429a80b8838f 0x5c0918e2f110e) (w 0x1c5c05f8301054a 0x3acc4d4811f06ee 0x123205cc1c7126a 0x3acc05c87db0246)))) (q (q (q (w 0x209205cc1c7023e 0x37840e380b90436 0x3d0407a40b99e82 0x9ec33b40b98172) (w 0x5c77787d9027e 0x14742ff40bf8602 0xc9c3678129007e 0x2cc6fc8075169e)) (q (w 0x1c5c00e81f90a16 0x30bc3478e2e807f 0x7e430087d9065e 0x1f6c347848c80eb) (w 0x80c01f81f900ea 0xc0438b86cb002e 0x3acc0d0801314aa 0x86c04089a90172))) (q (q (w 0x1ffa01fc1971e82 0xfa03ac7b5035e 0x29201fcf410436 0x23143048081802a) (w 0x5410d8810814b 0xf5c1b982d28173 0x15e41ad83a30cee 0x1bf4385877b08b2)) (q (w 0x280c2f1873713ae 0x4dc16c86f70de6 0x9241028ce1025a 0xfc00f860d01f2) (w 0x181c4048e970572 0x63c00b811b1046 0x2e441480a50786 0x346434588190602))))))))) (q (q (q (q (q (q (q (q (w 0x17cc5e440f9802a 0x15e413f83c1086a 0x1c4450a89d708b2 0x3e414283a30e16) (w 0x5c0a389a70d16 0x20a468c818f0236 0x54180881b1d2e 0x2e41e1803f014a)) (q (w 0x29141b340f98436 0x17cc21187c11916 0x63c1c984cf17d6 0xfc0528d190896) (w 0x3a5c07c80b90786 0x47e00a88290602 0xfc08f819313e5 0x3e6344821b01f2))) (q (q (w 0x47e07c801519a5 0x5c021868b11f5 0xc041e180b5031e 0x24e455b8689109e) (w 0x4b634788fa8253 0x22b449c811b0251 0x36e4304860b150e 0x3e402280f9014a)) (q (w 0x17cc1c580be8253 0x302c5018a1512ca 0xb14267870b0e1e 0x3440e082610726) (w 0x182445689f30896 0x3e405283311b72 0x37ec01f8129023e 0x111c28840f981f2)))) (q (q (q (w 0x17cc7d4822f013a 0x16dc12381cf049a 0xc9c6ff409d8b86 0x130c102865f195a) (w 0x7c1e181ff0b6e 0x13fc3ec411f8b86 0x36b43aa80d5002e 0x14a06ac2b90602)) (q (w 0x35437b86bb134a 0x1a244248ef91e4e 0xfc07c80550c0e 0x35610d86a880a7) (w 0x3e46dc801f00a6 0x6e406a4053807e 0x13fc00b868b11f6 0x1a24029832f0fb2))) (q (q (w 0x3be43038849099e 0x3c9c6dc8055001a 0x3e401f801f0602 0x3641518d2c80a7) (w 0x1f4206ac8a50f92 0x47c4bd86f71f2e 0x17cc223801701aa 0xd2c34584171a52)) (q (w 0x37fc26783e7064e 0xf04261865f1742 0x2742da8229040a 0x7c18083c30b6e) (w 0x35601f80f90b86 0x1f62029c0530d12 0x142c77e80170296 0x2dc2678a6909ee))))) (q (q (q (q (w 0x3c9c02a8ef90c0e 0x14c07c803f0602 0xafc10b40b78d12 0x2dc2e18451080a) (w 0xfc00f830100a6 0x181c02a401f81f2 0x14e00f80f9006a 0xfc02983b70141)) (q (w 0x14e00f819301f2 0x7c0c989f301a9 0x7e344803f00a6 0x54029c21b1a31) (w 0x30b205bcdb900ab 0x4c400282c30906 0x3bec77e81031c22 0xf941ae80171596))) (q (q (w 0x34c68c81bb0df6 0x31bc4bb821b0e16 0xddc6dc803f0602 0xae4793801f1dc2) (w 0x17206ac0b71df2 0xaf400b80d3099e 0x1b477e81b30622 0x4f40a089511406)) (q (w 0xc0463981e10e16 0x213c48b82b906ee 0x1c0409e8e2080bb 0xf22020c041011e) (w 0x31cc02e870b060e 0x245c42787b50082 0x46400b40419b72 0x1aec3c584690d3a)))) (q (q (q (w 0x178c1ad87010df6 0x17615c83010bae 0x1e402880730971 0x1db4507874d198a) (w 0x254436a80010036 0x6240ed86cf0da2 0x1ac435b86e30e5a 0x8fc14882de8003)) (q (w 0xc1c000401b86ee 0x93c59540018572 0x2cd4188405181be 0x6c358800100a2) (w 0x244c3eb87b300ba 0x36e402086071096 0xca419382b906ee 0x354029832d065e))) (q (q (w 0x36e477c80b7028e 0x7c770800d1e4e 0x21c7c08ea08003 0xd4022800d0c0e) (w 0x14bc42a40018002 0x1c2c3c584f7170e 0xd7414986fb002e 0x3bf4029801b8602)) (q (w 0x7c77080b702ce 0x3be415c8db91e4e 0x601f80010896 0x410d80a31a31) (w 0x601f8db9028e 0x23201ac05b0bed 0x10a2020c18b01fa 0x1382028c49f1662)))))) (q (q (q (q (q (w 0x1a3a029c45d02a6 0x3184046405d8002 0xd7c11e8245050a 0x3bf474e80ed0282) (w 0x3b841bb860d00ba 0x2dc7938ef9003e 0x1b601f8db90602 0xd74637830512bd)) (q (w 0x7bc076870d0d9e 0x17477e897d0a6a 0x3b841bb806d0c0e 0x2dc7938ef9003e) (w 0x16c25385f680bb 0x142c6d9806d8b02 0x1ce0c587d90136 0x26c285806d1ba5))) (q (q (w 0xacc03986070fae 0x3bf40a0801b15da 0x3422581670316 0x3b841bb8db900ba) (w 0xfc7938ef9003e 0x3462000c001016e 0xa3a000c0011f5e 0x4043800d0436)) (q (w 0x66dc80b7028e 0x204200dc4371c0d 0x17600a88ad024e 0x16da036c21b1055) (w 0xd6c102824104ce 0x280c37d8965195a 0x4637870b0e1e 0xddc15c83c3002a)))) (q (q (q (w 0x1cc10d8e9680e7 0x7c03680150602 0x1ce02e80a5002a 0x24e455b811b0a55) (w 0x1cc3048a871276 0x400f80a500ba 0x1e60a389a680bb 0x114023c07b008d)) (q (w 0x1b202ec05d00f7 0x2062036c015003e 0x206c08d815d0d1e 0x41808e971052) (w 0x2e4036805d002a 0x4b2036c21b0102 0x24e455b811b02ba 0x2a1c46288ad1276))) (q (q (w 0x17400f806d0c12 0xa7a02ec07b0002 0x177c00b87e300ae 0x1cfc51383c10796) (w 0x206408986fb142a 0x31bc347870b0e1a 0x20a440988231056 0x400f83011d2e)) (q (w 0x1cc02e8015007e 0x22202bc21b0172 0x469081250a3a 0x24ec45688c5007e) (w 0xf2c089406d803e 0x109460540738d1e 0x383430e84cf0846 0x1b403980bf038a))))) (q (q (q (q (w 0x18645018a1512ca 0x2adc225870b0e1e 0x231413c88231272 0x5418080570c12) (w 0x7c000805d1a42 0x10dc1a24057807e 0xfc10d8813040e 0x15c02e80150002)) (q (w 0x3b942be807480db 0x208c22588970c32 0xcc0368609118a 0x17469080570326) (w 0xfc000801f002a 0x176215852c80af 0x3bfc0788461179a 0xf042fe87ef029e))) (q (q (w 0x3b6c002820503c6 0x32ec13485b508ce 0x170c1e182b902f2 0x204c07188bd119a) (w 0x1b618086c7002e 0x389421a8e590061 0x1ce36380170a6a 0x1b4039868f1175)) (q (w 0x233440988bd01c6 0x1b1c00b801f113a 0x401f80570602 0x17623c805c80db) (w 0x20dc0788429179a 0x5c28c800513ca 0x170c2da83010d8e 0x7c1e184670bfa)))) (q (q (q (w 0x1ce000803f00ae 0x119469b85e117d9 0x5dc45184cf0a6a 0x229440880e300e6) (w 0x5c00f88ad116a 0x32ec10283010d8e 0x170c1e185b50782 0x1ce01f800100ae)) (q (w 0x348c6748e9b1b4d 0x2e840ea88f10956 0x2e3c25c8131099e 0x6cc37b86bb0e6e) (w 0xf0465d820501c6 0x1d62e183c30b6a 0x2cea02ec05d093d 0x53c02e40818e86))) (q (q (w 0xab440c80050e12 0x1cc03a881b1056 0x1b40b286c7002e 0x119c2fe85c30b6a) (w 0x15c1e18cbb0102 0xc0401f801f0002 0x1fb42a3879680e7 0x401f88b5114a)) (q (w 0x1d600f810700ae 0x20ac40380e30161 0x121473c40879222 0xa7414d87bf064e) (w 0x1f8c2a38c8c811b 0x21c113808d1036 0x1cc08380750572 0xf0c65d80810886))))))) (q (q (q (q (q (q (w 0x15c3638017003e 0x1b41808001007e 0x3a04282890c80e7 0x32ea043c435093e) (w 0x355a046c1e903c6 0x62c5e684c300fe 0x1fe2e18f750062 0x10341a781f715bd)) (q (w 0x7c01f83010092 0x1260eb80570002 0x1a3c0438ecb1035 0x1c2c388895113ae) (w 0x1240838075073e 0x12946ff8ae1064e 0x243432c84a10a0a 0x1cc03f8443093e))) (q (q (w 0x1b1c0a3801700da 0xfc02b801f0602 0x126023821b0002 0x24ec15683c30259) (w 0x1140f688c5115a 0xc040248609150e 0x401f8057003e 0x1c4c5b6886a808b)) (q (w 0x37fc39c8131064e 0x196c03584b9149e 0x390c2618ae103d2 0x3e3c0c582550436) (w 0xa146bb86c7002e 0x142c2678b7d0326 0x3d2c2c380970b02 0x2e8c50083c11bd6)))) (q (q (q (w 0x20465d83c30b86 0xc0400f80450896 0x12602b8001007e 0xddc19786431535) (w 0x231445687d91bfe 0x12430481c31c52 0x17a40c9850b012e 0x2eec7a585870b02)) (q (w 0x7c7c7844b1bd6 0xfc00080570b86 0x5452a4001808a 0xfe00089d2803f) (w 0x27bc423843d0021 0x390c0a3810d108a 0x32c2ca8df88023 0x36c05e8537039a))) (q (q (w 0x44417481410c7a 0x2bc0d58df30cf6 0x119412e89a914aa 0x328412980c10612) (w 0x6ac00983c308ce 0x271a022c717007e 0xddc35f87d901ae 0x1a5409181f90c02)) (q (w 0x29544d4819d0692 0x328418481471c86 0x6ac17480450786 0x4c38b803f0a52) (w 0x31bc0fc40458436 0x34c0c489510e16 0xb3c118872f064e 0x26a40a382a90022))))) (q (q (q (q (w 0x1a2434782e90a52 0x1c5c01f8013008a 0xa9a008c0470436 0x4e27b8925055e) (w 0x1160c489a30c71 0x19fc24481d10b11 0x390c217819d0692 0xf0c0b58fa1028e)) (q (w 0x7c00e803f1c22 0x8c2023c7170022 0xa6416780fb064e 0x250448187bd13de) (w 0x98c4e3404985d2 0x21143d682cf0532 0x124053837711fa 0x51c7218a5505d2))) (q (q (w 0x11c34786891352 0x1c5c008801f0d96 0x65c10d803f1c22 0x45c840118436) (w 0x42c4248068803f 0xfc00a8c7e807f 0x444088830022 0x29c4084401f803e)) (q (w 0x4aa01fc103088e 0x1bac335823b0186 0x121464b8b2301ce 0x5468c40478692) (w 0x1d342bc800c8093 0x11468c405792a2 0x1214184843500ae 0x133c34585a10a92)))) (q (q (q (w 0x12400880091df2 0x17b433f817c808b 0x18c22180578c42 0x384472180450be6) (w 0x1240088009003e 0x391c2f98056808b 0x112c009854909b6 0x243458bf7008a)) (q (w 0x7c02480111c22 0x147088df68027 0x31a022c0130d2a 0x15e1da814f0906) (w 0x181c0ef891702dd 0x4cc2a385ad1c46 0x3c9c0068efb013e 0x15c77c8d191dc2))) (q (q (w 0x14214804703ae 0xd4072800e808f 0x11c1dc844300a2 0x4447088147008a) (w 0x4402480130d2a 0x4c34a8167003e 0x4e10d80110092 0x3a014c47b0051)) (q (w 0xa424f80350316 0x37dc34786cd059e 0x4c02485291c86 0x4e10d801f0022) (w 0x133c2978ad51801 0x20ac1bb852b153a 0xddc193802c8053 0x1441582c9033a)))))) (q (q (q (q (q (w 0x16fc70882e90d16 0x4c00f83c31f42 0xb600a88111052 0x2fac0c68b231a75) (w 0x7ec13580650396 0x311465082e90022 0x10bc00a88290356 0x116009801f02d6)) (q (w 0xc9c02282c90051 0xba4008819d0e12 0x4c00f83c31c22 0xb400a88111052) (w 0x32ea014ce430436 0x44014802d8786 0xa600f80130356 0x12e440d83c10225))) (q (q (w 0x34c67589831a4e 0xba438482cf0e5e 0x20644148251064e 0x275c72186891056) (w 0x31bc3858711142a 0xc9c17488111056 0x2641848e1104a2 0xa400a86890d1e)) (q (w 0x86c009801f0022 0x3d1c2178f74808b 0x1142e18cbb1b5e 0x4c0d5802904a2) (w 0x161a009c011003e 0x10bc03c801f8056 0xf0c0b58c450436 0x64c00a80550356)))) (q (q (q (w 0xa60008013012a 0xa410d828d019d 0x6ac01640458026 0x2540088029008a) (w 0x7a014c0010026 0x64c03c844b1a42 0x15401480150d12 0x4610d80110026)) (q (w 0x86c00fc28d00f1 0x36e4008c0130022 0x5466980108027 0x1c6450a8018802b) (w 0x224c30480108033 0x3d0400840298002 0x11672e8010805b 0xcfc3ff895b0fb1))) (q (q (w 0x24ec07b852b0c92 0x11430488ad0ef2 0xef4008811b0d16 0x1401480150026) (w 0x2faa023c0111bf6 0x186c39e861f064e 0x327c2668315025e 0xd9a024c3cb0202)) (q (w 0x10d415b843b0032 0x359c3da87d91632 0x1f457281451c6e 0x119429b85310ffe) (w 0x4402483090086 0x541de83c30b4a 0xa4022802d0236 0x23ec42789170026))))) (q (q (q (q (w 0x37ec0088609008e 0x660088a870022 0x9d416d40478d1e 0x5743ab82870512) (w 0x24ec2ba837710ee 0x245c45688fb1d3a 0x4408d8e5d0002 0x4c00886890c12)) (q (w 0x2a1c6fd80470032 0x20c51840198022 0x11e080867d00fa 0x38a2024ca610021) (w 0x4434584f10112 0x12402280130896 0x44a028c019005a 0x1561e58729067e))) (q (q (w 0x23ec3ec86571509 0xee45e483c10c12 0x2fdc02a83090a26 0x1a540688393099e) (w 0xb4225804500a2 0x4c00c80150022 0x276c2d98ad0808b 0x1ed4572828b13fa)) (q (w 0xfe4500807700fa 0x1c8c3ff893b0e8e 0x298472e860911f6 0x1a3c69080830c32) (w 0x114344802d0896 0x5400980110052 0x660088dfb0032 0x185c6ae807d15c9)))) (q (q (q (w 0x27f2022c1930106 0x147457285930d2a 0x2edc03e8259082e 0x27344f98d210b0e) (w 0x20c022802d0896 0x5400c8193012a 0x7b200ac0010026 0x6608583c31092)) (q (w 0x3dd472485a30d55 0x2e6c022c59d0bea 0x2fdc20b83c31976 0x170c0048c770d16) (w 0x130c0358a4e8013 0x53c02e8f751aee 0x24ec64685470ffe 0x1243048a87118a))) (q (q (w 0x119c2da81e30bfa 0x141e18cbb1736 0x4c00485c30a52 0x54014802d0022) (w 0x18240a188fa80a3 0x2402880498092 0x4401480150026 0x1a240244051805a)) (q (w 0x4402880290d1e 0x1260088cd30026 0x29a42d388490445 0x25c0cf40518896) (w 0x2d1c1e18ecf0142 0x170c7c78b3b0012 0x5400880290026 0x2601680490896)))))))) (q (q (q (q (q (w 0x130c5b786370455 0x240098f8f1366 0xb402480150052 0x18403581808013) (w 0x105c15f84c305fa 0x3dd461c8e791bfe 0x113c73080cf0b86 0x238c6cb89a70692)) (q (w 0x64c00a802d0052 0x54004828f0012 0x1260808b548013 0x1241e18d090e79) (w 0x105c0224047808e 0x170c65d8b9b18ee 0x1a2c5fb83c30026 0xa401688490d12))) (q (q (w 0x3dd40cf4045802a 0x17f402e80770b8a 0x13142338d3f03c6 0x140098cbb1736) (w 0x14a400883c30d2a 0x54004802d0052 0x1f40464005808a 0x4c01480090a52)) (q (w 0x1fba024c015005a 0x231446688bb151e 0x514083839f113a 0x1d5c05d87130d7a) (w 0x21c23d890d094a 0xd1c2ce8f75093e 0x24844fe82cf064e 0x1b1c184804901ee)))) (q (q (q (w 0x1434786cd0026 0x240168011008a 0x4454380150052 0x67c7ad8be6800b) (w 0x41e180191736 0x3e3c2e180090022 0x4c002844b1676 0x32ea00cc02d002a)) (q (w 0x67c6ff822d0c6e 0xc420b8be70386 0x170c7c78b3b0032 0x4c00e802d0896) (w 0x2400a8011000a 0x1f403b81be800b 0x64c04186171aba 0x141c7a58d308023))) (q (q (w 0x27cc2a689cd0142 0x20c008802d0896 0x140c98033012a 0x600080150012) (w 0x16110802b0155 0x2004c3550001 0xe3c0004011858e 0x560b080008027)) (q (w 0x200cc15f0001 0x544000401d82b6 0xae0a480008053 0x2016c36b0001) (w 0x534000403182ae 0x1263468000808b 0x202bc36d0001 0x2174000405d8d26))))) (q (q (q (q (w 0x18e087800080c3 0x2032c1a30001 0xe4400040698596 0x1ce4c4800080db) (w 0x203aca7d0001 0x2c6c000407f94be 0x2260048cf6810f 0x2046ccdf0001)) (q (w 0x343c000408f98f2 0x25e25a8000812b 0x204ccd930001 0x774000409b97ba) (w 0x2967478000813f 0x2053c1e70001 0x7c400040ab9e16 0x2c671c8000815f))) (q (q (w 0x205bcd950001 0x37a400040b98426 0x2f61fb80008177 0x205fc3230001) (w 0x8cc00040c182e6 0xe00480028187 0x2004c2150001 0x8d400040c78496)) (q (w 0x33e0d280008197 0x2068c20b0001 0x95c00040d58336 0x36e12d800081af) (w 0x2012c0250001 0x5ec05f40019dea 0xcc471340df868e 0xa140e58ce310c6)))) (q (q (w 0x2421040e79f3a 0x1f64303813a81db 0x36c23a849e81e3 0x13c4a284c7005e) (w 0xb5477086451bbe 0x941078ce881f3 0x17a421a802e81f7 0x289c4eb869b0aee)) (q (w 0xa141d1870d0e22 0x13a407880f901f6 0x2a4c1bd8dfd099e 0x191429a8f270662) (w 0x390c16a8efd1dc2 0x2e4402e80490e2e 0xf180c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,100617327558790),(1,16322417255883433553510406),(2,1013396787845799966),(3,131956496031856),(4,1499271),(6,15436873824),(7,98967590600851),(8,12148170899),(9,12685058205),(10,14698111115),(11,14362787926),(12,14698111123),(13,8892344040315849670689),(14,10671579275),(15,136899801235489),(18,1085493966248714286),(19,1013430873041903649),(20,10537361547),(21,10671595675),(22,1400987),(23,596758433233301089616807788576),(24,10671579283),(25,1761313),(26,9187564032779745599534),(27,8892366595147557994520),(29,6277843550040196747335671491891840759009088443953099540021280),(30,1117024664487215319),(31,623997044324401698825640763507),(32,75264524637596469849096238),(33,19109802627395240610011181250072821792),(34,10537361555),(35,9187518998431061500051),(36,253),(37,111611974123661),(39,1941675),(40,9187564042676491477107),(41,1085491215993020462),(42,40047679166777946349540525981454311456),(43,103366039781530),(44,1589818500908843039),(45,132503030833198),(46,219),(47,208915598712892),(48,114),(49,11611234350),(50,11476754478),(51,126458937974937),(52,12282388627),(53,136904768463029),(54,12684992669),(56,338961285010717125807891950385433435898000),(57,87971601784979),(58,101167351931027),(60,123155905888289),(61,1835041),(63,5839151168),(64,9187564043225106137255),(66,1085491215522340895),(67,123705729687699),(68,1008893738108371040),(69,1040455770146414638),(70,6936795525814429106327),(71,100616455241875),(72,131956093378672),(73,704545),(74,15571148966),(75,100617327837352),(76,824258249020907674),(77,227),(78,76473745654668521614262319),(79,986385086827159598),(80,1121528813467697312),(81,1085454381278830623),(82,851272699154243614),(83,1035946124077326383),(85,118209849516179),(87,792719856482959406),(88,136905372786857),(89,15100780697),(90,299616250035522591037837475895),(91,824253850974396563),(92,851277097871843374),(93,851280396406726710),(94,1080950232634671216),(95,136901547188390),(96,136901480046743),(97,8892154900677513232430),(99,1040432129304059950),(101,815239504021577872),(102,67704310519439662506237984),(103,16643981358),(104,136350851334190),(106,85221144535073),(107,7969961814377792356399),(109,94018043166766),(111,136901479964718),(114,1121514516997644435),(115,40046685217280370731890789016095948826),(118,136354878718135),(119,76170591758937146599866416),(120,74961887327287293824581664),(121,139103053217825),(122,131956428095521),(125,76171219002293147676262446),(126,132505111232683),(127,87420973400170),(133,14564114486),(138,123707273224246),(139,1121523314097201198),(142,8539508527291191690521321964757014),(151,74962293187205210490405014),(156,2535600816706494325583344669311008),(163,1187886),(169,132503030603822),(170,950359589014364275),(172,123705595084824),(180,9150666051473898553478),(184,75264635128894884081246356),(186,1042382087327481035551121268758),(193,127004801294382),(194,1040455773435125943),(197,1121528812326428718),(202,86871888822305),(204,94569476735023),(207,797231703320035375),(211,15033311265),(212,27808651527870649867673622),(213,127005875298350),(214,554663030772336848386302378015),(216,123155772473377),(218,11476983854),(219,614090803299686581121765867550),(223,8264798949741574537249),(228,8523413693779313475631),(230,810744701494034478),(233,119311441690777),(234,9187564043225642967086),(242,74962256293718160435380270),(245,1085468126920122414),(246,76171514199764864320585775),(249,95117554827398),(250,99515601338502),(252,16913399932),(255,1121523315976249390),(256,1040455773166034990),(257,1080963976730959895),(260,64986515114352048893673518),(264,1035928531555762223),(268,1085494515199189038),(269,1302574),(270,80273610948721),(273,9298280541962477576307),(274,3209985700643714891807),(280,1040432681274720302),(283,12013682734),(284,9150666051479267647654),(289,1085466478256726062),(306,297135835857889432578000748568),(308,127008760717358),(310,76171514199764864320495662),(311,711654507393957921),(312,104576695600647841765367834),(315,1945621567262883896),(318,8264952087524081336353),(326,1121520012876955681),(327,136904298446881),(330,338957297103581165182014012205631164604448),(331,5571313074861752188959),(333,215421214094086426220741001247),(336,113948932862178003679641687),(338,136904701567129),(341,34759975013193658090651679),(346,66196068168295132548989075),(349,792357796619683900137452863518),(360,11806208971389616201745),(366,1121528813467205789),(369,435601975798364899486815421310841001345046),(370,1013428126947156118),(371,114859759342597481028821024),(372,127005874454574),(378,711652313672458273),(380,1085491220019650705),(393,136351858450599),(394,8523377664980147126387),(411,72846304000421596683501674),(418,86871887953953),(436,9798271006),(444,26296165943667166837727254),(469,86871620321313),(471,36573585103551081893584918),(477,9150670554528602521798),(481,1859699),(489,131951194357894),(500,9150670556178675351720),(509,12765628834200420605963),(514,136904298930380),(527,14832738439),(539,132506251927705),(547,136903762043084),(563,136904701657289),(564,1288077325875019807),(571,16644964472),(579,981901281160478835),(580,1013428677374443677),(586,4612122915974116933661),(591,16174973137),(607,126458401448087),(609,9187564043223227007144),(610,1121528813870399686),(623,98967590625448),(640,27808651527870649867649046),(658,121510196109427),(660,16711606407),(686,131953476337832),(693,41875225666782005104206695762565955729),(694,124829265238709666251997271),(703,136904298438801),(718,98967590600871),(725,36573216069578322816008223),(738,1121528813870399664),(746,9150666051479267508390),(758,11879637038),(777,36574286205931623916429337),(791,8486511197880870289497),(798,3394610782210772688922),(806,9150666051479267893363),(817,123709554950301),(819,1135043461982355571),(850,15503917271),(861,3514655),(867,136905372786903),(869,136904701649111),(874,3547423),(882,118761685672083),(883,1121528813870391472),(885,9298280537012527595635),(895,8855477611153750958195),(899,9150404784419448447030),(905,3547457),(907,1966310),(912,1040455773166420145),(914,14497276039),(919,1040432131183132718),(922,284755528881373903497283764246),(927,3383643),(938,11437373169657520209951),(949,3383667),(950,3416435),(955,11879669806),(956,80273610948714),(972,309520072913274905323253260317),(993,684627416971264024),(1075,1013393482733314071),(1087,9297978754048064987190),(1120,846826250805483333048840445974),(1137,123155906756641),(1139,1008892086827352125),(1170,1121516168412733555),(1192,3383583),(1201,2398328957551801262102),(1217,9150296712869919252510),(1235,123155906691105),(1245,1288082823433150489),(1251,2398346971950310744086),(1257,16107618358),(1258,436899197002965021),(1259,3514721),(1263,19647110851797799735123990),(1265,309521584070549411513952895005),(1270,37783211917454912755327005),(1281,3383607),(1294,7896026205551691227270),(1297,9150593984536427307062),(1299,3416445),(1309,3416411),(1311,41875225666765077449196669880588877850),(1312,12765664863547799822362),(1313,7932816104309470052406),(1315,9150593986729276547159),(1322,16107421726),(1339,11806461178467179749408),(1345,1121520016703488160),(1347,15033172015),(1349,1135030266030686301),(1353,36574286124867380379582496),(1359,309520072027714081350872203293),(1367,9298275992726473170974),(1371,136346555850807),(1372,571996609764109550677930729494),(1386,132506252443864),(1387,12214255663),(1390,136351858401432),(1406,7505115550092362133623752429551632),(1412,309521584070549423609117614102),(1413,113643639274792352479641625),(1418,74961702832842558600904856),(1423,11806479223652350337056),(1433,1121520016703504534),(1435,2066283061724913590294),(1443,1135039612819579088),(1450,127008023134358),(1457,238046415151126),(1463,1085494518957400233),(1473,1035945575999684808),(1475,1121520017039089872),(1479,10551929453568162258970),(1480,15436529718),(1489,1135039612819472587),(1503,86441553801710807428620317),(1506,34759975017706602023346201),(1507,72846267147485091458515120),(1513,123617277192009961460531234),(1534,1544770410074472480),(1548,1035947225669828810),(1554,1558357077675171922),(1561,111838699131638170830815282),(1565,127008022683795),(1584,1135044011469701289),(1592,98416425255046),(1615,127558852821207),(1616,127008761372838),(1633,1049465171377447046),(1635,136905372827849),(1641,10603585566),(1649,98967590600768),(1652,1135039612819210412),(1665,136351656902713),(1666,7932924197847889428614),(1676,15436333086),(1680,1135039612752502985),(1683,12987070831177367224352),(1688,69521389070624137638641798),(1696,1008889886528970839),(1706,103916131229846),(1709,127008761323686),(1718,1121523862846480534),(1725,8043492070650799120522),(1726,616559126079233723450562674832),(1739,123155906789409),(1740,10403110942),(1752,810742502202212376),(1753,98967590600810),(1756,1884207),(1769,1035926881885814886),(1770,11437373169657520111647),(1787,126453636219014),(1788,16107405340),(1790,15436791894),(1791,1121530463808970936),(1795,86871888756769),(1800,1105966),(1807,194065950040086),(1811,2398328957551801262106),(1815,16107913306),(1817,792727003308638254),(1818,96768433111086),(1821,11806208971389213605905),(1825,1138734),(1826,14020088509750865256508),(1834,1589820698388586525),(1839,309519770017737215563647942678),(1841,7505105637502890508614596360028190),(1845,828762946549137542),(1852,1121528813870317752),(1867,1116992773749678110),(1870,1135026959979126877),(1875,123155504037921),(1881,1966144),(1891,8892371094903124000944),(1895,1040455771018895529),(1899,1008923974476578905),(1900,80273610948655),(1904,16913318012),(1911,963853891262038105),(1917,15436316700),(1918,15436824666),(1922,9150666047630171045977),(1926,277330306866190676790396420130),(1939,1884224),(1944,9150296712868308394014),(1952,1966127),(1965,132506722214096),(1973,1040432681274703918),(1991,1121528813870391469),(1998,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2532761 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x37f207cc04500ad 0x2d8c23480d30996 0x15dc21787570daa 0x14d45c88041086a) (w 0x992081cefd1dc2 0x41e5c8866f1376 0x12bc2328c251705 0x17a42088cc7020e)) (q (w 0x3914350805f0c96 0xf7421a853500c2 0x37dc37280f880bf 0xacc02b40f98e4a) (w 0x5c5c787550262 0xdbc1c48efb01f2 0x275c2bb877700be 0x2544501873f144e))) (q (q (w 0xe8c385870d0e22 0x2e447218103050a 0x3bf477085351e4e 0x2e477d4107899e) (w 0x198406482ff13aa 0x37dc0088435093e 0x318470881cd0082 0x32677e8e43004a)) (q (w 0x1ddc07c8059002d 0xe841b783891df6 0x2e4472187570e26 0x289c02f4059850a) (w 0x1c2c38689510e7e 0xbbc121405f8742 0x1064098805702fe 0x1194203804b0a02)))) (q (q (q (w 0x3e400b8b8301c6 0xe243438efb0b9a 0x10d43bb805f06de 0x32414280590aee) (w 0x390c2678107064e 0x3c9c5c88061028e 0x3bf47708535004a 0x32433f81028097)) (q (w 0xa5202fc02519d2 0x32c3e140c9888e 0x13fc70881d71b62 0x324221856d1bfa) (w 0x12541978efb00b2 0x17c1428f9d0746 0x349c3ab874d0e26 0x3b8479385350096))) (q (q (w 0x18468c8b911dfa 0x940a38e4301e2 0x3402e80490e2e 0x3b4025c147134e) (w 0xa402281f480b3 0xee4221803480bf 0x39401f8db3006b 0x37da064c04901be)) (q (w 0x14a406480cb9c86 0x137c1a180be8193 0x3b606f8063036a 0x3b405b80991b65) (w 0x1de409881351df6 0x23ac2328e430c7a 0x208c47d8e9d0192 0x1c5c024852901be))))) (q (q (q (q (w 0x174025805900f2 0x32629480ca816f 0x39401f80351ba5 0x12406f86070192) (w 0x178431a40358e2e 0xb9c1fd851b0006 0x1dac51380dd01c2 0x1d3c70f87130e7e)) (q (w 0xe23287570e9a 0xd2472180751cd5 0x212c0018d270c5e 0x3c9c3038dfd0a6a) (w 0xd468c8efd1dc2 0x1242948301016e 0x174025805900f2 0x3610d8061001a))) (q (q (w 0x3f201ac0d50111 0x3438b844b0eee 0x3c9c4338962807f 0x306427c8d031a32) (w 0x2d1c5d18ad50216 0xa147ce844b07d2 0xfc38b804901f6 0xe8201fc05d001a)) (q (w 0x4543f5889b0712 0x19c1d5404b9106 0x3401f81471c0e 0x2cc2bd8b14807f) (w 0xcc0c980270cc6 0x14c00d83aa804f 0xbcc095401b8326 0x1b9400780ad00ae)))) (q (q (q (w 0xce263849b090e 0x1ddc01980e91bed 0x35ec59940339c86 0xe402080330a4a) (w 0x2a0c70880710912 0x17427b8925170e 0x62c0a38e43004a 0x1c5c01f800d0896)) (q (w 0x2e0c20f8406804b 0x112c1118ad51a62 0x23041978bfc8067 0x38c77e8f27006e) (w 0x5b468c850b002e 0x306420c80a103a2 0xcc085850b080a 0x12402e8041050a))) (q (q (w 0x112c01f81471c86 0x1840128717001a 0x86c006803f051a 0x2e403682b0804b) (w 0x40da8208806f 0xfe012800900ca 0xfc66187770c51 0x112c1dd80250012)) (q (w 0x12fc192403f801a 0x25c7ad8ad50bda 0x7ac1f4862900b6 0x9402e83bb007e) (w 0x35f201fc00d0896 0x390c54184890002 0x112c00484f7124a 0x1840068051028e)))))) (q (q (q (q (q (w 0x19fc05f4001804a 0x30645e38ba30bda 0x12422580330a0e 0x94030800d00a2) (w 0x1c5c01f80011c86 0x2657e87aa8003 0x3aca000c21b0001 0x5c4e98477019a)) (q (w 0x69c1e180010c9a 0x1240fc400d8122 0x242c78287350a6a 0x80c7178eb3019a) (w 0x193400b89d308ee 0x400680f50786 0x2efc53b8900801b 0x22ea012c9d31d66))) (q (q (w 0x240a019c883177e 0xcc1c4889b177e 0x966fc82bb004a 0x27b458481591bf1) (w 0x119402481f90c8a 0x38bc75986010662 0x274c23b8a550406 0x4326801700ba)) (q (w 0x3600680070786 0xce02e80270689 0x1840068e1101b5 0x280c6ea8a54801b) (w 0x29dc19880170e16 0x175410280d1007a 0x4c2ce403d8116 0x3acc01e826f00da)))) (q (q (q (w 0xdbc04589d30baa 0x400680570136 0x413480da801b 0xaac4e9403d8786) (w 0x2d8c13b403f9c5e 0x33419886451e0a 0x11dc1018eb303f2 0x193400b81b713a6)) (q (w 0x1d7c61940418786 0xa6c5b18bd30ee6 0xcc4322884f122e 0x80c75981f90c02) (w 0x1c4e9847714aa 0x137c10f80490082 0x193401e80170022 0x18c15980010b4a))) (q (q (w 0x1e201ec3c3001a 0xf6030803d0066 0x80c0fc8e5f1c5d 0xa644f1404189ae) (w 0x220c44d88890f46 0x4721816880a3 0x242c066888a80a7 0xa641714059917a)) (q (w 0x940048eb30166 0x280c35d876d0e16 0x38c18886f70de6 0x5c52a804100b2) (w 0x1faa004c3c30c9a 0x1c004811500a2 0x199c0a3804100b2 0x81418980530022))))) (q (q (q (q (w 0x12402e808b0baa 0x3844068864d002e 0xf400682b30002 0xcc07a40078786) (w 0x3282003c061000e 0x6d46ad4009836a 0xf0c02787770c4e 0x960008007001b)) (q (w 0x74c0698d031571 0x42c2258443025e 0x1a943908ec7099e 0x41e180d10796) (w 0xa144e38ce28067 0x2e4052801301c6 0xf61b780bb00da 0x22ec03f853d0351))) (q (q (w 0x10602e88cd0fde 0x1e62027c0e30b56 0x226c44487eb0e0e 0x13e02e804f1106) (w 0x20ac5578a9f0fc5 0x1464098e971032 0xf4028804f01a1 0x1741b78033002e)) (q (w 0x1c10c804900ae 0x4ba019c0250002 0x3b1c721844b18e2 0xf0c00082010e42) (w 0x14e003803300ba 0x22f403f80e3075d 0xcc411240599106 0x349c29a800280cb)))) (q (q (q (w 0x2224001ca231116 0x19441888931136 0x89202cc01700b2 0x16421b81151a06) (w 0x5c1218e35040a 0xc00b405981a2 0x4411b40039062 0x3c3401d405980b2)) (q (w 0x38ec339881b070e 0x10dc58f8a770746 0x1dac3e087130ef6 0x1e7473186130ee6) (w 0x3a5c40c882b155e 0x202440e880f1026 0x183400085a500b2 0x51c06880170566))) (q (q (w 0x220c07180408077 0x38c1988b368083 0x166027804110fe 0x20ac3f1838900a1) (w 0xec02c80519026 0x14c00b82b301a2 0x1c024803300ba 0x6c03c4025804a)) (q (w 0x1e0308007004a 0x38bc012ca3b04e1 0xce5c786cf03f2 0xee6fc8a5513a6) (w 0x290452340538092 0x1b3c368811d1476 0x220a032cb8f01c6 0x224c44d88890006))))))) (q (q (q (q (q (q (w 0xe00b8a8b00ca 0xf4a032c02d000d 0x6400a80679c22 0xa40334071800e) (w 0x193400b8053008a 0xf0c00381310002 0xa40b4405380e2 0x39a033c001008a)) (q (w 0x5404f81f503e6 0x5670881310032 0x226c44480250fd5 0x660c382250d9e) (w 0xe6c198870b0095 0xc027804112a2 0x5c06881870032 0x81461d80510033))) (q (q (w 0x4c471a8e33015e 0x12400a80011c22 0x1c032805301a2 0x2abc74b8a92804b) (w 0x5c0018a8b1036 0xc0c085812a8007 0x6471383271a06 0x5c06880590082)) (q (w 0x1f8c4f188128033 0x2a400c88191056 0x348401c804d02c6 0x1c8450e805f0006) (w 0x94142805b01ce 0x3440a380150092 0x86400381311c22 0xf0c000806500a6)))) (q (q (q (w 0x384403383448007 0x269a00ac003000e 0x11471940198036 0x6c00c8d9702a6) (w 0x1940038003002a 0x3b3c7b5400380c2 0x26c0d581e50472 0x34003c0010006)) (q (w 0x186c017400d8002 0x258c2db8aaf0c3e 0x6406983270136 0xa140a9872f0462) (w 0x3471a80c3019e 0x1c02481ab05d2 0xe03080010006 0x16f41e0803f14a9))) (q (q (w 0x1740048017036a 0xca003c0010786 0x38bc6fc8a55026a 0x9a4000400993a6) (w 0x19840b8400d8786 0x31400982b50ad6 0x119c6cb88e3134e 0x40018049051a)) (q (w 0x36c00381930022 0xf0c0ff84df001a 0xb403180010006 0xc5437f8104800f) (w 0x157472181f2801b 0x4003809b0116 0x5472181f4802b 0x2340aa8b54802b))))) (q (q (q (q (w 0x45c007806d00ae 0x80c1bc400f8796 0x6671a820513a6 0x17b42de83c1007d) (w 0x15c1598a550032 0x5c1e1808b007a 0x1c0008003001e 0x37e2007c01500ba)) (q (w 0x662ba8e2f1caa 0x6448888e70359 0xa9454584cf14aa 0xc02486cb0d4a) (w 0x2400b401b8002 0x3c024801b0013 0x640d6400f80ba 0x1b2c1528a8b14aa))) (q (q (w 0x2400080030092 0xbcc17d8685099e 0x4402b836f0026 0xc0248015001e) (w 0x2f2003c05d000e 0x1c0228029043a 0x3661d800c8013 0x24006803b002d)) (q (w 0x402483c300ba 0xa003c0070262 0x1847088007003e 0x130c02d85c4800f) (w 0x403083c30162 0xbc41758dfe8013 0x5c51f80ee801b 0x17c36380810896)))) (q (q (q (w 0x133c00680570262 0x1ac674828503aa 0xf040c1800903fa 0x174262809504da) (w 0x1c03085c30786 0x1e00080030092 0x2606382370649 0x3600380010356)) (q (w 0x2942bf827d138d 0x15c1b7806d006e 0xba400680d30182 0x37c71a82850692) (w 0x6ac05f834301da 0x3600380010006 0x29544b180d30011 0xc9c174800d032a))) (q (q (w 0x3b471a82850692 0x40d58003017e 0x389c1b44009800e 0x238c2bf82f4801b) (w 0xc9c1748045001a 0x3b471a82850692 0xc05f80090262 0x3600080070356)) (q (w 0x3664063805d02c5 0x13400681951c4e 0xc9c17480090262 0x3b471a82850692) (w 0x1c0d58003017e 0x16c26140098002 0xd0c0768e350012 0x1c0d580df017e)))))) (q (q (q (q (q (w 0x610d80010006 0x3d0400040039b72 0x328401181c8800f 0x277c07180170013) (w 0x27430488c5156e 0xf0c0018001000e 0x456b800119a6 0x231455b89de801b)) (q (w 0x3400381ed0c12 0xf0c004801701c6 0x466980010006 0x2fa001c00115ae) (w 0x2f12006c347041a 0x130c3ec8f8f1dae 0x23ac00683430692 0xa5c6b6400d8d8e))) (q (q (w 0x3473c86eb099e 0x1b1c47584650b86 0x1824003805d11f6 0x36e400180490002) (w 0xb9402a400d8002 0x62469380d3150e 0x1e143c186d513ae 0x23ec2df84cf0ce2)) (q (w 0x327c1e586a50c8a 0x24e4462893b030a 0xc02483c31b72 0x1c0008609001a) (w 0x1f647778bc48007 0x27b454387ff086e 0x17447d84650272 0x23ac024893b0c8a)))) (q (q (q (w 0xc49c884f118a 0x40068609000e 0x1ec001c00119a6 0x6542a88026801b) (w 0x34042828f0b0e 0xc0c980a3089e 0x4652a800f800e 0x160ca80051c0d)) (q (w 0x20a43e08f311615 0x14bc079882b0542 0xeac4c1845d05f2 0x17416e84371032) (w 0x204c0068011000a 0x3c00180930326 0x341402380a68007 0x16294800100fa))) (q (q (w 0x36000809d03d9 0x36e2007cd5500ad 0x4600083c30392 0x23ea009c1bd00e5) (w 0x135c05a804300ba 0x213c0068ab71272 0xf0c6dc8a871126 0x182c0038011002e)) (q (w 0x262006c0010c12 0x2b741a981d90332 0x2ac053820d0242 0x1dc52180d7011e) (w 0x14080807d0322 0x3502002c3010002 0x10c09c84cf066e 0x23ec0248e9d1276))))) (q (q (q (w 0x2a1c02e884f11d6 0xc00680051b72 0x4304860b000e 0x1de2002c0030106) (w 0x20c0018031003a 0xc0008609000a 0x3a9c00981be800b 0x64401080770362)) (q (w 0xd2003c19300fa 0x1c01581b100de 0x36e2002c003000a 0x1e1e180010012) (w 0x24e43878eef02e9 0x224c0f680d905a2 0x36e446287d90f6a 0x5c02486091e82))) (q (q (w 0x1dc1e18001000e 0x2dbc0cf40078006 0x3d046dc86e71f1e 0x1403b83c30002) (w 0x66400740098006 0x8441068add06a6 0x1a407b808f063e 0x182407f400b8016)) (q (w 0x1c004800b001b 0xc04180030002 0x644075800c800f 0x40038087038a) (w 0x3b62002c0050006 0xc400e80010106 0x308003000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  intro h55 h59 h61 h71 h95 h96 h97 h103 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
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
  have good : Claims4 f s2532761 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3957,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z914 82),(R u103 Z1882 103),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u71 Z343 71),Z4034,(R u71 Z343 71),(R u71 Z343 71)⟩,(R u71 Z1167 71),(R Z2111 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z557,Z4131,Z557,Z557⟩,Z1341,Z2261,Z3595⟩,⟨Z723,Z1510,(R (R Z2482 u111 111) u128 128),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u18 Z971 18),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,(R u98 Z2154 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,(R Z1391 u123 123),(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨Z784,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3900⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3996,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1038,(R u103 Z2039 103),(R Z2962 u123 123)⟩,⟨⟨Z488,(R Z4072 u96 96),Z488,Z488⟩,Z1262,Z2211,Z3412⟩,⟨⟨Z634,Z4164,Z634,Z634⟩,Z1423,Z2342,Z3735⟩,⟨Z807,Z1746,Z2670,Z3919⟩⟩,⟨⟨⟨Z288,Z4016,Z288,Z288⟩,(R u82 Z1108 82),Z2064,Z3007⟩,⟨⟨Z530,Z4114,Z530,Z530⟩,(R u18 Z1297 18),Z2235,Z3496⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2369,Z3794⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R u55 Z2712 55),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u34 Z1906 34),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u71 Z347 71),Z4040,(R u71 Z347 71),(R u71 Z347 71)⟩,Z1187,(R Z2116 u97 97),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z562,(R Z4136 u117 117),Z562,Z562⟩,(R Z1362 u31 31),Z2267,Z3613⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1516,(R (R Z2486 u111 111) u128 128),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4058,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1229 u96 96),(R u98 Z2161 98),Z3220⟩,⟨⟨Z614,Z4152,Z614,Z614⟩,Z1395,(R u125 Z2319 125),Z3690⟩,⟨Z788,(R u34 (R u1 Z1668 1) 34),(R u55 Z2601 55),Z3904⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4004,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,(R u103 Z2043 103),Z2969⟩,⟨⟨Z495,(R Z4076 u96 96),Z495,Z495⟩,Z1271,(R Z2220 u123 123),Z3451⟩,⟨Z647,Z1430,Z2355,Z3745⟩,⟨Z814,Z1780,Z2681,Z3924⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4020,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u82 Z1115 82),Z2080,Z3015⟩,⟨⟨Z542,Z4118,Z542,Z542⟩,(R u18 Z1306 18),Z2242,Z3536⟩,⟨Z669,(R u125 Z1491 125),Z2375,Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),Z2753,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3965,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,(R u34 Z1917 34),(R u55 Z2865 55)⟩,⟨⟨(R u71 Z384 71),Z4044,(R u71 Z384 71),(R u71 Z384 71)⟩,Z1196,(R u34 Z2126 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z588,Z4140,Z588,Z588⟩,(R (R Z1367 u31 31) u59 59),Z2271,Z3618⟩,⟨(R (R Z773 u95 95) u111 111),Z1534,(R Z2538 u97 97),Z3876⟩⟩,⟨⟨⟨Z175,Z3983,Z175,Z175⟩,(R u82 Z1000 82),(R u103 (R u71 Z1997 71) 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4062,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1234 u96 96),Z2174,Z3323⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,Z1401,Z2330,Z3716⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),Z2623,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4008 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u18 Z1082 18),Z2051,Z2989⟩,⟨⟨(R Z510 u66 66),Z4083,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1283,Z2224,Z3463⟩,⟨Z652,(R Z1442 u96 96),Z2359,Z3760⟩,⟨(R Z824 u96 96),Z1792,Z2696,Z3930⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4026,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1126,Z2091,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u82 Z1323 82),Z2252,Z3572⟩,⟨Z695,Z1501,Z2435,Z3840⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),Z2776,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3971,(R u1 Z103 1),(R u1 Z103 1)⟩,Z966,(R u98 Z1936 98),Z2897⟩,⟨⟨Z399,Z4048,Z399,Z399⟩,Z1202,(R u98 Z2145 98),Z3196⟩,⟨⟨Z598,(R Z4144 u117 117),Z598,Z598⟩,Z1381,Z2276,Z3633⟩,⟨Z780,(R Z1548 u96 96),(R u34 (R u18 Z2560 18) 34),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3987 u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1011 82),Z2026,Z2946⟩,⟨⟨(R u65 Z452 65),(R Z4068 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,(R (R Z2195 u47 47) u59 59),Z3333⟩,⟨⟨Z630,(R Z4160 u117 117),Z630,Z630⟩,Z1407,Z2336,Z3724⟩,⟨Z796,(R u98 Z1739 98),(R Z2643 u119 119),Z3915⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,(R u18 Z1089 18),Z2055,Z2994⟩,⟨⟨Z522,Z4095,Z522,Z522⟩,Z1288,Z2230,Z3489⟩,⟨Z657,Z1464,Z2364,Z3765⟩,⟨(R Z829 u96 96),(R u34 Z1801 34),(R u55 Z2703 55),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),Z4030,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,(R (R Z1150 u7 7) u31 31),Z2097,Z3111⟩,⟨⟨Z551,Z4127,Z551,Z551⟩,(R u82 Z1331 82),Z2256,Z3579⟩,⟨Z719,Z1506,(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨(R u82 Z907 82),Z1852,Z2799,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3958,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),Z1887,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u103 (R u71 Z344 71) 103),(R Z4035 u96 96),(R u103 (R u71 Z344 71) 103),(R u103 (R u71 Z344 71) 103)⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,Z1343,Z2262,Z3596⟩,⟨Z724,Z1513,(R Z2483 u111 111),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3976 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u18 Z972 18),(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4055,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,(R u98 Z2157 98),(R u125 Z3208 125)⟩,⟨⟨Z611,Z4149,Z611,Z611⟩,(R (R Z1392 u95 95) u123 123),(R u125 Z2308 125),Z3642⟩,⟨Z785,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3997,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1043,(R u103 Z2040 103),Z2965⟩,⟨⟨Z489,(R Z4073 u96 96),Z489,Z489⟩,Z1264,(R (R Z2217 u111 111) u123 123),Z3417⟩,⟨⟨Z638,Z4165,Z638,Z638⟩,Z1424,Z2343,Z3737⟩,⟨Z808,(R Z1769 u39 39),Z2678,Z3921⟩⟩,⟨⟨⟨Z293,Z4017,Z293,Z293⟩,(R u82 Z1109 82),Z2070,Z3010⟩,⟨⟨Z531,Z4115,Z531,Z531⟩,(R u18 Z1299 18),Z2236,Z3498⟩,⟨Z666,(R u125 Z1480 125),Z2370,Z3799⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),(R u55 Z2713 55),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3962,(R u65 Z28 65),(R u65 Z28 65)⟩,Z950,(R u34 Z1910 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1190,Z2117,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z563,Z4137,Z563,Z563⟩,(R (R Z1363 u31 31) u59 59),Z2268,Z3614⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1525,Z2488,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u103 Z1985 103),Z2912⟩,⟨⟨(R u65 Z440 65),Z4059,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1230 u96 96),(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨⟨Z615,(R Z4153 u117 117),Z615,Z615⟩,Z1398,(R u125 Z2322 125),Z3691⟩,⟨Z789,(R u34 (R u1 Z1669 1) 34),(R u55 Z2606 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4005,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1072 u117 117),(R u103 Z2045 103),Z2971⟩,⟨⟨Z497,(R Z4077 u96 96),Z497,Z497⟩,Z1273,(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨Z648,Z1436,Z2356,Z3756⟩,⟨Z816,(R u103 Z1789 103),Z2682,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4023,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u82 Z1119 82),Z2086,Z3016⟩,⟨⟨Z543,(R Z4119 u117 117),Z543,Z543⟩,(R u82 Z1316 82),Z2247,Z3547⟩,⟨Z670,(R u125 Z1493 125),Z2376,Z3833⟩,⟨(R u18 Z891 18),(R u98 Z1836 98),Z2755,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3966 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z962,(R u34 Z1918 34),(R u55 Z2866 55)⟩,⟨⟨(R u71 Z385 71),(R Z4045 u117 117),(R u71 Z385 71),(R u71 Z385 71)⟩,Z1197,(R u34 Z2131 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,Z1369,Z2273,Z3619⟩,⟨Z777,Z1545,(R (R Z2539 u97 97) u117 117),Z3878⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,(R u82 Z1007 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4063,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,(R (R Z2191 u47 47) u59 59),Z3324⟩,⟨⟨Z621,Z4157,Z621,Z621⟩,Z1403,Z2331,Z3718⟩,⟨Z793,(R u98 Z1735 98),Z2630,Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),Z2052,Z2990⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1285,Z2227,Z3465⟩,⟨Z653,(R Z1446 u96 96),Z2361,Z3762⟩,⟨Z825,(R Z1796 u97 97),Z2697,Z3931⟩⟩,⟨⟨⟨(R u103 (R u71 Z333 71) 103),Z4027,(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,Z1129,Z2093,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,(R u82 Z1325 82),Z2253,Z3574⟩,⟨Z702,Z1502,(R (R Z2456 u47 47) u64 64),Z3841⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),Z2793,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3972,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,(R u98 Z1937 98),Z2898⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,Z1205,(R u98 Z2148 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z606,Z4145,Z606,Z606⟩,(R Z1388 u95 95),(R (R Z2297 u47 47) u61 61),Z3635⟩,⟨Z781,Z1617,(R u34 (R u18 Z2561 18) 34),Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3988 u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),Z2029,(R u125 Z2955 125)⟩,⟨⟨Z455,(R Z4069 u96 96),Z455,Z455⟩,Z1256,(R (R Z2196 u47 47) u59 59),Z3337⟩,⟨⟨Z631,(R Z4161 u117 117),Z631,Z631⟩,Z1411,Z2338,Z3726⟩,⟨Z797,(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3916⟩⟩,⟨⟨⟨Z281,Z4013,Z281,Z281⟩,(R u18 Z1094 18),Z2056,Z2995⟩,⟨⟨Z524,Z4097,Z524,Z524⟩,(R u18 Z1290 18),Z2231,Z3491⟩,⟨Z658,(R (R Z1469 u31 31) u61 61),Z2365,Z3771⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R u55 Z2704 55),Z3936⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4031,(R u71 Z340 71),(R u71 Z340 71)⟩,Z1156,Z2100,Z3112⟩,⟨⟨Z554,(R Z4128 u117 117),Z554,Z554⟩,(R u82 Z1332 82),Z2257,Z3589⟩,⟨Z720,Z1507,Z2472,Z3858⟩,⟨(R u82 Z909 82),Z1872,(R Z2801 u117 117),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3959,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R u103 Z1893 103),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z4036,(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,Z1182,(R Z2114 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z559,Z4134,Z559,Z559⟩,Z1344,Z2265,Z3601⟩,⟨(R (R Z747 u31 31) u47 47),Z1514,(R (R Z2484 u111 111) u128 128),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3977,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u18 Z974 18),(R u98 Z1948 98),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z426 1),Z4056,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1224,(R u98 Z2158 98),(R u125 Z3211 125)⟩,⟨⟨Z612,Z4150,Z612,Z612⟩,(R (R Z1393 u95 95) u123 123),Z2309,Z3651⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),Z2594,Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3998,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1046,(R u103 Z2041 103),Z2966⟩,⟨⟨Z491,(R (R Z4074 u96 96) u117 117),Z491,Z491⟩,Z1265,(R Z2218 u111 111),Z3432⟩,⟨⟨Z645,Z4166,Z645,Z645⟩,Z1428,Z2344,Z3739⟩,⟨Z810,(R u103 Z1777 103),Z2679,Z3922⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4018,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1113 82),Z2076,Z3012⟩,⟨⟨Z539,Z4116,Z539,Z539⟩,(R u18 Z1302 18),Z2240,Z3521⟩,⟨Z667,(R u125 Z1482 125),Z2371,Z3816⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),(R u55 Z2716 55),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3963,(R u65 Z29 65),(R u65 Z29 65)⟩,Z952,(R u34 Z1911 34),Z2859⟩,⟨⟨(R u71 Z380 71),Z4042,(R u71 Z380 71),(R u71 Z380 71)⟩,Z1191,(R u34 Z2119 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z564,Z4138,Z564,Z564⟩,(R (R Z1364 u31 31) u59 59),Z2269,Z3615⟩,⟨(R u71 Z755 71),Z1526,Z2511,Z3874⟩⟩,⟨⟨⟨Z159,Z3981,Z159,Z159⟩,(R u82 Z997 82),(R u103 (R u71 Z1988 71) 103),Z2922⟩,⟨⟨(R u65 Z441 65),(R Z4060 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1232 u96 96),Z2166,Z3317⟩,⟨⟨Z616,Z4154,Z616,Z616⟩,Z1399,(R Z2324 u111 111),Z3697⟩,⟨Z790,(R u34 Z1714 34),(R u55 Z2607 55),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4006,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1074 u117 117),(R u103 Z2046 103),Z2977⟩,⟨⟨Z498,(R Z4078 u96 96),Z498,Z498⟩,Z1274,(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨Z650,Z1440,Z2357,Z3758⟩,⟨Z818,(R u103 Z1790 103),Z2690,Z3926⟩⟩,⟨⟨⟨(R u103 (R u71 Z330 71) 103),Z4024,(R u103 (R u71 Z330 71) 103),(R u103 (R u71 Z330 71) 103)⟩,(R u82 Z1120 82),Z2088,Z3017⟩,⟨⟨Z544,Z4120,Z544,Z544⟩,(R u82 Z1319 82),Z2249,Z3553⟩,⟨Z671,(R Z1494 u95 95),Z2377,Z3835⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z2761,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,Z963,(R u34 Z1924 34),(R u55 Z2869 55)⟩,⟨⟨(R u71 Z386 71),Z4046,(R u71 Z386 71),(R u71 Z386 71)⟩,Z1199,(R u34 Z2132 34),(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,Z1370,Z2274,Z3620⟩,⟨Z778,Z1546,(R u34 (R u18 Z2551 18) 34),Z3879⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R u82 Z1009 82),Z2011,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4064,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,(R Z2192 u47 47),Z3327⟩,⟨⟨Z622,(R Z4158 u117 117),Z622,Z622⟩,Z1404,Z2332,Z3719⟩,⟨Z794,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),Z2053,Z2991⟩,⟨⟨Z518,Z4091,Z518,Z518⟩,Z1286,Z2228,Z3467⟩,⟨Z654,Z1447,Z2362,Z3763⟩,⟨(R Z827 u96 96),Z1799,Z2699,Z3933⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4028,(R u71 Z334 71),(R u71 Z334 71)⟩,(R u55 Z1133 55),Z2094,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,(R u82 Z1328 82),Z2254,Z3575⟩,⟨Z704,Z1503,(R (R Z2458 u47 47) u64 64),Z3848⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),Z2794,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R u98 Z1938 98),Z2901⟩,⟨⟨Z406,(R Z4050 u96 96),Z406,Z406⟩,Z1212,(R u98 Z2151 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z607,Z4146,Z607,Z607⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3637⟩,⟨Z782,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3897⟩⟩,⟨⟨⟨Z194,Z3989,Z194,Z194⟩,Z1023,Z2031,(R u125 Z2956 125)⟩,⟨⟨(R Z484 u2 2),(R Z4070 u96 96),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1259,Z2200,Z3339⟩,⟨⟨Z632,Z4162,Z632,Z632⟩,Z1412,Z2339,Z3730⟩,⟨Z804,(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3917⟩⟩,⟨⟨⟨Z282,Z4014,Z282,Z282⟩,(R u18 Z1095 18),Z2057,Z3003⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,(R u18 Z1293 18),Z2232,Z3493⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),Z2367,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),Z2706,Z3937⟩⟩,⟨⟨⟨(R u103 (R u71 Z341 71) 103),Z4032,(R u103 (R u71 Z341 71) 103),(R u103 (R u71 Z341 71) 103)⟩,(R u71 Z1158 71),Z2103,Z3113⟩,⟨⟨Z555,Z4129,Z555,Z555⟩,(R u82 Z1334 82),Z2258,Z3591⟩,⟨Z721,Z1508,Z2474,Z3859⟩,⟨(R u82 Z910 82),(R Z1875 u39 39),(R Z2802 u117 117),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,(R (R Z1903 u97 97) u117 117),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z4039,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,Z1184,(R Z2115 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z560,Z4135,Z560,Z560⟩,Z1349,Z2266,Z3602⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1515,(R (R Z2485 u111 111) u128 128),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,(R u98 Z2160 98),(R u125 Z3212 125)⟩,⟨⟨Z613,Z4151,Z613,Z613⟩,Z1394,Z2311,Z3670⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),(R u55 Z2595 55),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4000,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1051,(R u103 Z2042 103),Z2968⟩,⟨⟨Z492,(R Z4075 u96 96),Z492,Z492⟩,Z1267,(R (R Z2219 u111 111) u123 123),Z3434⟩,⟨⟨Z646,Z4167,Z646,Z646⟩,Z1429,Z2345,Z3741⟩,⟨Z812,(R u103 Z1778 103),Z2680,Z3923⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4019 u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z2077,Z3013⟩,⟨⟨Z541,Z4117,Z541,Z541⟩,(R u18 Z1303 18),Z2241,Z3525⟩,⟨Z668,(R u125 Z1483 125),Z2374,Z3817⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z2719,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,(R u34 Z1916 34),(R u55 Z2863 55)⟩,⟨⟨(R u71 Z383 71),Z4043,(R u71 Z383 71),(R u71 Z383 71)⟩,Z1192,(R u34 Z2125 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z565,Z4139,Z565,Z565⟩,(R (R Z1366 u31 31) u59 59),Z2270,Z3616⟩,⟨(R u71 Z761 71),Z1532,(R (R Z2537 u97 97) u117 117),Z3875⟩⟩,⟨⟨⟨Z172,Z3982,Z172,Z172⟩,(R u82 Z998 82),(R u103 (R u71 Z1991 71) 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4061,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1233 u96 96),Z2170,Z3318⟩,⟨⟨Z617,Z4155,Z617,Z617⟩,Z1400,Z2329,Z3706⟩,⟨Z791,(R u34 Z1719 34),(R u55 Z2613 55),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4007 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u18 Z1077 18),(R u103 Z2047 103),Z2978⟩,⟨⟨(R Z509 u66 66),Z4081,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1277,Z2223,Z3462⟩,⟨Z651,(R Z1441 u96 96),Z2358,Z3759⟩,⟨Z821,(R u103 Z1791 103),Z2691,Z3929⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4025,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u82 Z1121 82),Z2089,Z3071⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,(R u82 Z1322 82),Z2250,Z3559⟩,⟨Z694,Z1500,Z2380,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2762,(R Z3946 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3970,(R u1 Z102 1),(R u1 Z102 1)⟩,Z964,(R u98 Z1932 98),Z2872⟩,⟨⟨(R u71 Z387 71),Z4047,(R u71 Z387 71),(R u71 Z387 71)⟩,Z1200,(R u34 Z2137 34),Z3177⟩,⟨⟨Z596,(R Z4143 u117 117),Z596,Z596⟩,Z1375,Z2275,Z3632⟩,⟨Z779,(R Z1547 u96 96),(R u34 (R u18 Z2557 18) 34),Z3881⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3986,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1010 82),Z2025,(R u125 Z2943 125)⟩,⟨⟨(R u65 Z450 65),(R Z4065 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1242,(R (R Z2193 u47 47) u59 59),Z3328⟩,⟨⟨Z628,(R Z4159 u117 117),Z628,Z628⟩,Z1406,Z2333,Z3722⟩,⟨Z795,(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z3914⟩⟩,⟨⟨⟨Z262,Z4011,Z262,Z262⟩,(R u18 Z1088 18),Z2054,Z2992⟩,⟨⟨Z519,(R Z4093 u117 117),Z519,Z519⟩,Z1287,Z2229,Z3488⟩,⟨Z656,Z1453,Z2363,Z3764⟩,⟨(R Z828 u96 96),(R u34 Z1800 34),(R u55 Z2701 55),Z3934⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),(R Z4029 u117 117),(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,(R u55 Z1136 55),Z2096,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z550,Z4125,Z550,Z550⟩,(R u82 Z1329 82),Z2255,Z3578⟩,⟨Z718,Z1504,(R (R Z2459 u47 47) u64 64),Z3849⟩,⟨(R u82 Z906 82),Z1850,Z2795,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R u98 Z1942 98),Z2904⟩,⟨⟨(R u1 Z414 1),Z4051,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1214,(R u98 Z2152 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z608,Z4147,Z608,Z608⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3639⟩,⟨Z783,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3899⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3995,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1032,(R Z2034 u39 39),Z2958⟩,⟨⟨Z486,(R Z4071 u96 96),Z486,Z486⟩,Z1260,Z2205,Z3341⟩,⟨⟨Z633,Z4163,Z633,Z633⟩,Z1413,Z2341,Z3733⟩,⟨Z805,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3918⟩⟩,⟨⟨⟨Z287,Z4015,Z287,Z287⟩,(R u82 Z1107 82),Z2063,Z3004⟩,⟨⟨Z529,Z4101,Z529,Z529⟩,(R u18 Z1296 18),Z2233,Z3495⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),Z2368,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2710,Z3938⟩⟩,⟨⟨⟨(R u103 (R u71 Z342 71) 103),Z4033,(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,(R u71 Z1161 71),Z2106,Z3117⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,Z1337,Z2259,Z3593⟩,⟨Z722,Z1509,Z2479,Z3860⟩,⟨(R u82 Z912 82),(R u103 Z1880 103),(R Z2804 u117 117),(R Z3956 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
