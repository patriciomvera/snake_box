import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123154966773776) (lf 90119) (lf 90119)) (lf 18144022470681) (lf 1532079) (lf 136904835915977)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 8486285992611741450374) (lf 129206509478091) (lf 16712114419)) (node (node (lf 14161191059) (lf 16643981376) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 14564368595) (lf 3244315)) (node (lf 101715631349909) (lf 1396146124410372118) (lf 53332555817045) (lf 3473751))) (node (node (node (lf 2617319431) (lf 10201284632) (lf 2617319431) (lf 2617319431)) (lf 53328528744465) (lf 696393) (lf 130307900334283)) (node (node (lf 43433863667727) (lf 102266258800686) (lf 43433863667727) (lf 43433863667727)) (lf 11879653513) (lf 15906480269) (lf 136905641238713)) (node (node (lf 954862087519273109) (lf 128656685744206) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849709) (lf 1540278906820018198) (lf 3162411)) (node (lf 32437673615379) (lf 66524279136281) (lf 53332555800657) (lf 3309923))) (node (node (node (lf 9740205152083120300038) (lf 126454307012636) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 417827) (lf 113812943986823) (lf 16175177933)) (node (node (lf 7600842271574581174410) (lf 113261912113206) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 6862972516324592599178) (lf 62127843434573) (lf 16443613373)) (node (node (lf 84023517546404981246148614) (lf 16107044954) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213615283) (lf 66526963769429) (lf 3506487)) (node (lf 85837127537679366701088780) (lf 1116994424628641944) (lf 128658297348258) (lf 3441009))) (node (node (node (lf 2885902347) (lf 10604027934) (lf 2885902347) (lf 2885902347)) (lf 30239724216359) (lf 7047094345) (lf 7852679267)) (node (node (lf 720655664502898824) (lf 12483076154) (lf 720655664502898824) (lf 720655664502898824)) (lf 11879686285) (lf 133605092925651) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 133056342933606) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7852171285) (lf 123709622395033) (lf 3162439)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 127558852821158) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 133050571571216) (lf 548883) (lf 548883)) (lf 18144022437905) (lf 1433759) (lf 136905372803241)) (node (node (lf 1171471) (lf 15033172003) (lf 1171471) (lf 1171471)) (lf 3288670247) (lf 128656552321162) (lf 16443662517)) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 14832836821) (lf 3440927)) (node (lf 6789122479188201341064) (lf 12416639143) (lf 53332555767837) (lf 3391835))) (node (node (node (lf 2617434119) (lf 131951596797976) (lf 2617434119) (lf 2617434119)) (lf 88521357598865) (lf 1745097) (lf 129758144512202)) (node (node (lf 113809185431691) (lf 117659421818926) (lf 113809185431691) (lf 113809185431691)) (lf 15637749897) (lf 44535523106831) (lf 136905574121656)) (node (node (lf 17044108140551) (lf 14362034262) (lf 17044108140551) (lf 17044108140551)) (lf 132503030833297) (lf 118211661586583) (lf 3359023)) (node (lf 50031738740763) (lf 66524816023593) (lf 1585320401323098144) (lf 3457383))) (node (node (node (lf 92919001325703) (lf 136349911810076) (lf 92919001325703) (lf 92919001325703)) (lf 1466531) (lf 127008023109831) (lf 62129454063665)) (node (node (lf 44532435656719) (lf 12214640694) (lf 44532435656719) (lf 44532435656719)) (lf 3288703019) (lf 62128917192783) (lf 16376496316)) (node (node (lf 87421443301511) (lf 126458870415456) (lf 87421443301511) (lf 87421443301511)) (lf 133603213598867) (lf 136903762043093) (lf 3350935)) (node (lf 86322065875085) (lf 4094124075) (lf 860261) (lf 3539313))) (node (node (node (lf 11476770955) (lf 133051511095326) (lf 11476770955) (lf 11476770955)) (lf 56628003266567) (lf 14564270279) (lf 134706483716307)) (node (node (lf 792721505079361672) (lf 133053390143546) (lf 792721505079361672) (lf 792721505079361672)) (lf 8707709976289488486540) (lf 117661972979858) (lf 3547567)) (node (node (lf 31338296188951) (lf 136355146301546) (lf 31338296188951) (lf 31338296188951)) (lf 16443154611) (lf 8265118743802991411352) (lf 3162443)) (node (lf 18144022421519) (lf 35738221912093) (lf 66528037642343) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 53328528793617) (lf 1441187618913452080) (lf 1080992019110232232)) (node (node (lf 43432789811215) (lf 15704809578) (lf 43432789811215) (lf 43432789811215)) (lf 7046832169) (lf 7315529805) (lf 2039929)) (node (node (lf 29139004497941) (lf 16107044931) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 14832803989) (lf 3178789)) (node (lf 7969822190145161576584) (lf 828762948696850582) (lf 123709890928797) (lf 3375457))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (lf 123705863938201) (lf 56630687899719) (lf 129207784521898)) (node (node (lf 113810124972175) (lf 126455514972206) (lf 113810124972175) (lf 113810124972175)) (lf 90068884532266470469812234) (lf 1504245711217672206) (lf 942187)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 1080961229026328720) (lf 118211594469526) (lf 3522863)) (node (lf 102814874558603) (lf 101717107875993) (lf 15101296856) (lf 3228009))) (node (node (node (lf 110512261177481) (lf 100066161770526) (lf 110512261177481) (lf 110512261177481)) (lf 1384611) (lf 963883583378350214) (lf 1657386792259289136)) (node (node (lf 79724190736521) (lf 133053121708086) (lf 79724190736521) (lf 79724190736521)) (lf 3288702989) (lf 62128917192777) (lf 3162371)) (node (node (lf 118207768879239) (lf 136354475212896) (lf 118207768879239) (lf 118207768879239)) (lf 3825639475) (lf 123709622509721) (lf 3473729)) (node (lf 121506840682637) (lf 3959775259) (lf 57731273252903) (lf 3342709))) (node (node (node (lf 13624270987) (lf 12214255651) (lf 13624270987) (lf 13624270987)) (lf 100616656707719) (lf 14564270217) (lf 134156727894226)) (node (node (lf 5570207763) (lf 14362001472) (lf 5570207763) (lf 5570207763)) (lf 1360113478899417126) (lf 7852433491) (lf 3457297)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 6241869899) (lf 3440975)) (node (lf 1288047087694561294) (lf 12685107381) (lf 66528037642313) (lf 95667175669776)))) (node (node (node (node (lf 89070240874630) (lf 10201071640) (lf 89070240874630) (lf 89070240874630)) (lf 35736342732817) (lf 581699) (lf 7315742819)) (node (node (lf 43433863536651) (lf 16241680498) (lf 43433863536651) (lf 43433863536651)) (lf 12416524455) (lf 15906480331) (lf 1693419988130136120)) (node (node (lf 99516339658901) (lf 13825163342) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 48934106587159) (lf 3309861)) (node (lf 17044376608779) (lf 35737953558569) (lf 14832803997) (lf 3514795))) (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (lf 1008894837821505688) (lf 98531217785703672605851654) (lf 132507057873101)) (node (node (lf 113810124955783) (lf 136351119769646) (lf 113810124955783) (lf 113810124955783)) (lf 129204227498123) (lf 13893189774) (lf 876603)) (node (node (lf 30238650327047) (lf 15033172058) (lf 30238650327047) (lf 30238650327047)) (lf 63225610002451) (lf 66526963769431) (lf 3326259)) (node (lf 837755303000948874) (lf 136901614182553) (lf 15101264032) (lf 3309933))) (node (node (node (lf 2885787659) (lf 113260301500446) (lf 2885787659) (lf 2885787659)) (lf 1482921) (lf 5436416071) (lf 16175169712)) (node (node (lf 97316511015049) (lf 113262180548666) (lf 97316511015049) (lf 97316511015049)) (lf 11879686315) (lf 50033618231379) (lf 3260675)) (node (node (lf 118208171532423) (lf 16241279077) (lf 118208171532423) (lf 118208171532423)) (lf 4094107701) (lf 136904298930389) (lf 3178821)) (node (lf 121508719730829) (lf 103916399648923) (lf 1612345298024710182) (lf 3449251))) (node (node (node (lf 7453250302387237781643) (lf 524323) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005338427527) (lf 50033081294923) (lf 133605831098546)) (node (node (lf 5570453523) (lf 15435874368) (lf 5570453523) (lf 5570453523)) (lf 11879702699) (lf 5973385237) (lf 3375385)) (node (lf 119307280507029) (lf 31339772698647) (lf 6107586587) (lf 3244369)) (node (lf 10805829775) (lf 12685058205) (lf 108807751488355205353373736) (lf 9664225296))))) (node (node (node (node (node (lf 155655) (lf 126453501706256) (lf 155655) (lf 155655)) (lf 18144022470673) (lf 1532063) (lf 136904835915945)) (node (node (lf 918820095555379338) (lf 14362632278) (lf 918820095555379338) (lf 918820095555379338)) (lf 8486322021408760414342) (lf 129206375243915) (lf 136905641320661)) (node (node (lf 10403111059) (lf 13825065027) (lf 10403111059) (lf 10403111059)) (lf 11745452175) (lf 14832804051) (lf 3391773)) (node (lf 119307817394325) (lf 12416639155) (lf 53332555817037) (lf 3490135))) (node (node (node (lf 1543626759) (lf 123155503644696) (lf 1543626759) (lf 1543626759)) (lf 53330676293657) (lf 696397) (lf 130307900334251)) (node (node (lf 81605370651179753903570950) (lf 11677466670) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15637815465) (lf 1062970472097464460) (lf 136905641107641)) (node (node (lf 1237015) (lf 131955220676686) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 119311441748167) (lf 3195179)) (node (lf 50029859659795) (lf 35737953542169) (lf 53332555800609) (lf 3342691))) (node (node (node (lf 9740205152083657170950) (lf 128653330300956) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 811043) (lf 127008023060679) (lf 16175177901)) (node (node (lf 7600842271574581174406) (lf 117659958689846) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8633859947400709554314) (lf 53331750412361) (lf 16443482301)) (node (node (lf 87421443301523) (lf 16241279066) (lf 87421443301523) (lf 87421443301523)) (lf 133602810945683) (lf 66526963769417) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 1116994424494424216) (lf 133056343859362) (lf 3457393))) (node (node (node (lf 5033517067) (lf 126454441230366) (lf 5033517067) (lf 5033517067)) (lf 56628540153895) (lf 5436416009) (lf 7852679219)) (node (node (lf 792713258540826760) (lf 126456320278586) (lf 792713258540826760) (lf 792713258540826760)) (lf 15906250925) (lf 118211795902611) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 136354877866086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416622771) (lf 136904298930329) (lf 3211591)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 127558852591782) (lf 3219847)))) (node (node (node (node (lf 9518817198302440800262) (lf 136349106503696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749209) (lf 102266796621982) (lf 132506789159081)) (node (node (lf 25839664226315) (lf 15033720928) (lf 25839664226315) (lf 25839664226315)) (lf 3825541159) (lf 1679437) (lf 16712114389)) (node (node (lf 14161240211) (lf 827459) (lf 14161240211) (lf 14161240211)) (lf 35737416622125) (lf 16443449557) (lf 3473695)) (node (lf 7969714099905612644488) (lf 12282388647) (lf 53332555702301) (lf 3539291))) (node (node (node (lf 4765048839) (lf 133051108442136) (lf 4765048839) (lf 4765048839)) (lf 123705863954585) (lf 1745101) (lf 129758144512170)) (node (node (lf 87420906365063) (lf 11677679662) (lf 87420906365063) (lf 87420906365063)) (lf 8560118009301034123400) (lf 1504246261309063238) (lf 136905573990584)) (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 118761685926086) (lf 3440943)) (node (lf 85232590957988797898440714) (lf 66524816023577) (lf 1585320401323032608) (lf 3506535))) (node (node (node (lf 110511187370119) (lf 10603487262) (lf 110511187370119) (lf 110511187370119)) (lf 1859747) (lf 118211393151111) (lf 1657386792527921232)) (node (node (lf 82208726765350394861289480) (lf 126456051843126) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4094009387) (lf 53331750412305) (lf 16376365244)) (node (node (lf 100615985504407) (lf 128657893703776) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 119311441764505) (lf 3375425)) (node (lf 121506572230805) (lf 4094124059) (lf 893029) (lf 3178869))) (node (node (node (lf 13624254603) (lf 136350046027806) (lf 13624254603) (lf 13624254603)) (lf 88858040197222780681601030) (lf 15638012103) (lf 134706483716275)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 133055135768722) (lf 3178761)) (node (node (lf 48930482233367) (lf 133057014022256) (lf 48930482233367) (lf 48930482233367)) (lf 12685090997) (lf 9150562459341049888920) (lf 3244363)) (node (lf 10551681742394114621454) (lf 11658630518499585720364) (lf 62129454243913) (lf 83572547584016)))) (node (node (node (node (lf 1204363) (lf 95667712540696) (lf 1204363) (lf 1204363)) (lf 53330676293663) (lf 1441187618913452064) (lf 1117020816129196200)) (node (node (lf 43433863553039) (lf 16107044899) (lf 43433863553039) (lf 43433863553039)) (lf 3825541129) (lf 5436448781) (lf 66527500640313)) (node (node (lf 10182981059645284720658) (lf 16241279043) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416622097) (lf 16443416725) (lf 3195173)) (node (lf 7969822190145161560200) (lf 1515577) (lf 15101305037) (lf 3440993))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 123705863938193) (lf 56630687948871) (lf 1941613)) (node (node (lf 113811198713999) (lf 128654538260526) (lf 113811198713999) (lf 113811198713999)) (lf 129204361732267) (lf 113813078204559) (lf 942171)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 1080961229026295952) (lf 1777753) (lf 3162419)) (node (lf 711654513434574986) (lf 136901614297257) (lf 123709823844512) (lf 3342697))) (node (node (node (lf 900812294652502150) (lf 102265185058846) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417379) (lf 1035941177416278150) (lf 132507057856689)) (node (node (lf 88520417992845) (lf 136351656640566) (lf 88520417992845) (lf 88520417992845)) (lf 7315267629) (lf 62128917192721) (lf 3187075)) (node (node (lf 118209782161559) (lf 15435874405) (lf 118209782161559) (lf 118209782161559)) (lf 4094074931) (lf 136903762043081) (lf 3506497)) (node (lf 121508719763613) (lf 12685107379) (lf 1612345848116297798) (lf 3252619))) (node (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (lf 127005875314855) (lf 15638012041) (lf 134156727894194)) (node (node (lf 1812127763) (lf 737344) (lf 1812127763) (lf 1812127763)) (lf 1360113478899417102) (lf 5704933397) (lf 3490065)) (node (lf 84628054252200188107210760) (lf 16443154581) (lf 51133398212635) (lf 3457359)) (node (lf 1288046537603203086) (lf 103916399599773) (lf 66528037642281) (lf 100065222246416)))) (node (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 53328528777233) (lf 614467) (lf 7315742795)) (node (node (lf 25840603750407) (lf 16643981347) (lf 25840603750407) (lf 25840603750407)) (lf 11342766217) (lf 13758980237) (lf 1693419987324829752)) (node (node (lf 117108525703317) (lf 123159127523406) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 1540279456911474758) (lf 3326245)) (node (lf 32437673631771) (lf 35737953558553) (lf 14832738461) (lf 3539297))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 1008894837821505680) (lf 98531217821732469624815622) (lf 132507057873069)) (node (node (lf 113811198697607) (lf 102266795671606) (lf 113811198697607) (lf 113811198697607)) (lf 129205167055019) (lf 13893157006) (lf 745531)) (node (node (lf 47830836371463) (lf 827482) (lf 47830836371463) (lf 47830836371463)) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3359031)) (node (lf 837756402512576650) (lf 833265998702641304) (lf 1859683) (lf 3342701))) (node (node (node (lf 1812062219) (lf 117658348077086) (lf 1812062219) (lf 1812062219)) (lf 1482925) (lf 5973286983) (lf 16175136944)) (node (node (lf 97317584773263) (lf 117660227125306) (lf 97317584773263) (lf 97317584773263)) (lf 12684992683) (lf 63228026216531) (lf 3285391)) (node (node (lf 118209782210711) (lf 16643981413) (lf 118209782210711) (lf 118209782210711)) (lf 3825639445) (lf 123709622493337) (lf 3227973)) (node (lf 6936696433977169445004) (lf 12550824107) (lf 128108608643271) (lf 3473785))) (node (node (node (lf 15944059559947) (lf 1335360) (lf 15944059559947) (lf 15944059559947)) (lf 127005875298439) (lf 58829979639883) (lf 2007157)) (node (node (lf 10134659219) (lf 15704342592) (lf 10134659219) (lf 10134659219)) (lf 97318524510351) (lf 7852499029) (lf 3424537)) (node (lf 101715631349911) (lf 1396146674501828646) (lf 6107521051) (lf 3342675)) (node (lf 10671546511) (lf 12684992669) (lf 136905372803303) (lf 113259361976336))))) (node (node (node (node (node (lf 155659) (lf 128652524994576) (lf 155659) (lf 155659)) (lf 35736342749213) (lf 1499311) (lf 128108608430249)) (node (node (lf 918828891648401546) (lf 737315) (lf 918828891648401546) (lf 918828891648401546)) (lf 8486322024707295297670) (lf 129206509461643) (lf 136905641320629)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 11745419407) (lf 16443416787) (lf 3359007)) (node (lf 119307280490633) (lf 101717107957927) (lf 53332555816989) (lf 3539287))) (node (node (node (lf 2617368583) (lf 126454038577176) (lf 2617368583) (lf 2617368583)) (lf 53330676293649) (lf 11953940565911115726914) (lf 130307900137643)) (node (node (lf 87420906365067) (lf 11677491246) (lf 87420906365067) (lf 87420906365067)) (lf 12416524425) (lf 1695823) (lf 136904835801273)) (node (node (lf 17044108140563) (lf 133054732320846) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849705) (lf 119311441748119) (lf 3244331)) (node (lf 32437673615371) (lf 66524816023605) (lf 53332287299617) (lf 3359079))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (lf 1368227) (lf 118210990497927) (lf 1080994218401956012)) (node (node (lf 7600842271574514024582) (lf 12214550582) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8633913990596238000266) (lf 62127843434569) (lf 15906611389)) (node (node (lf 100615582834835) (lf 16643981402) (lf 100615582834835) (lf 100615582834835)) (lf 133603213631667) (lf 66526963769369) (lf 3244349)) (node (lf 85837127663781805736280076) (lf 1531963) (lf 133056612294818) (lf 3482023))) (node (node (node (lf 9597722763) (lf 128653464518686) (lf 9597722763) (lf 9597722763)) (lf 30239724199943) (lf 7047159881) (lf 7718330419)) (node (node (lf 792721505079378060) (lf 128655343566906) (lf 792721505079378060) (lf 792721505079378060)) (lf 15906349229) (lf 133604958691475) (lf 3482023)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 136903761928345) (lf 3293511)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 127008761233574) (lf 3342715)))) (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 53328528793625) (lf 35738222010417) (lf 136904835670185)) (node (node (lf 25839664226311) (lf 15436374118) (lf 25839664226311) (lf 25839664226311)) (lf 2751782921) (lf 7315497035) (lf 16712114357)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 62125695688749) (lf 14564368533) (lf 3490079)) (node (lf 7969822190145161576596) (lf 12282388631) (lf 12839352759550854397980) (lf 3244381))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (lf 123705863954577) (lf 14228750536) (lf 129758144315562)) (node (node (lf 96216999387271) (lf 123156980039726) (lf 96216999387271) (lf 96216999387271)) (lf 1400875) (lf 1504246261309063182) (lf 136904768684216)) (node (node (lf 47830836387863) (lf 14362124374) (lf 47830836387863) (lf 47830836387863)) (lf 797232803100295312) (lf 118761685926038) (lf 3457327)) (node (lf 87421711769739) (lf 101717107974297) (lf 1585320401054597152) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 10940039198) (lf 92919001391241) (lf 92919001391241)) (lf 434221) (lf 127007486173319) (lf 1657386792527921200)) (node (node (lf 82209907429036952849072140) (lf 128655075131446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315234859) (lf 62127843434513) (lf 15839494332)) (node (node (lf 118208171548823) (lf 131956428636256) (lf 118208171548823) (lf 118208171548823)) (lf 8929043885775664726162) (lf 123709622509769) (lf 3408193)) (node (lf 121506572230797) (lf 3959840811) (lf 958565) (lf 3277173))) (node (node (node (lf 10403045515) (lf 11677319203) (lf 10403045515) (lf 10403045515)) (lf 88859811084653856798556166) (lf 13490512009) (lf 134706483585203)) (node (node (lf 1812111379) (lf 548928) (lf 1812111379) (lf 1812111379)) (lf 26941189316623) (lf 1744981) (lf 3293449)) (node (node (lf 48932092846103) (lf 136355548954736) (lf 48932092846103) (lf 48932092846103)) (lf 12416622741) (lf 9150593986187708924056) (lf 3342667)) (node (lf 1288047087694594070) (lf 11658617006051033448476) (lf 62129454243881) (lf 85771570872336)))) (node (node (node (node (lf 1335435) (lf 100065759117336) (lf 1335435) (lf 1335435)) (lf 35736342732825) (lf 1441187618913386528) (lf 1117024664621220008)) (node (node (lf 25840603750411) (lf 16107462768) (lf 25840603750411) (lf 25840603750411)) (lf 7046897705) (lf 7315628109) (lf 1693419988130267224)) (node (node (lf 10182981059645553156114) (lf 16643981379) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446959) (lf 9003002018649834406036) (lf 3227941)) (node (lf 1269787) (lf 35737953558581) (lf 123709890863261) (lf 3473761))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 123705863905425) (lf 56630151012359) (lf 13429720636300764741676)) (node (node (lf 113810124955787) (lf 131953073193006) (lf 113810124955787) (lf 113810124955787)) (lf 102815948431499) (lf 13893189830) (lf 942139)) (node (node (lf 47830836371475) (lf 133055269191766) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 53332287348821) (lf 3277107)) (node (lf 837756402579759250) (lf 136901614297241) (lf 123709823844512) (lf 3178861))) (node (node (node (lf 1138699) (lf 10603724830) (lf 1138699) (lf 1138699)) (lf 1482915) (lf 1035945575462789254) (lf 16175169768)) (node (node (lf 97316511015053) (lf 12482773050) (lf 97316511015053) (lf 97316511015053)) (lf 4094009357) (lf 101553310987325458780586000) (lf 3195139)) (node (node (lf 118208171532435) (lf 15704342629) (lf 118208171532435) (lf 118208171532435)) (lf 3557187605) (lf 119311441666201) (lf 3522881)) (node (lf 121506572181645) (lf 12685107371) (lf 1612345848116297766) (lf 3375481))) (node (node (node (lf 13624369291) (lf 12482723875) (lf 13624369291) (lf 13624369291)) (lf 127004935774343) (lf 1044953874296258696) (lf 134156727763122)) (node (node (lf 3422740499) (lf 15033172032) (lf 3422740499) (lf 3422740499)) (lf 1360113478899384334) (lf 6241853525) (lf 3293461)) (node (lf 88520954929301) (lf 9002857885867424759956) (lf 6241869851) (lf 3490127)) (node (lf 88521357582479) (lf 12685107373) (lf 108807456308923179341512744) (lf 102264245534736)))) (node (node (node (node (lf 1006706695) (lf 113259898847256) (lf 1006706695) (lf 1006706695)) (lf 53330676293661) (lf 680003) (lf 7315742763)) (node (node (lf 43432789794823) (lf 16644333688) (lf 43432789794823) (lf 43432789794823)) (lf 15637749927) (lf 15906611405) (lf 13872496542763149099064)) (node (node (lf 954862087250813074) (lf 13825253454) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446953) (lf 1540279456911474710) (lf 3211559)) (node (lf 50029859676187) (lf 66524816023607) (lf 1008927826794610844) (lf 3162467))) (node (node (node (lf 13356032135) (lf 10469720092) (lf 13356032135) (lf 13356032135)) (lf 319523) (lf 118211393167559) (lf 15906726093)) (node (node (lf 113811198828687) (lf 12214337590) (lf 113811198828687) (lf 113811198828687)) (lf 129204361715851) (lf 113813011087502) (lf 1702423338423107642)) (node (node (lf 47832447049751) (lf 15435874394) (lf 47832447049751) (lf 47832447049751)) (lf 133602945179827) (lf 66526426882121) (lf 3424567)) (node (lf 1286173) (lf 1116994424628740264) (lf 106994141370980030466244642) (lf 3285391))) (node (node (node (lf 2885804043) (lf 10603937822) (lf 2885804043) (lf 2885804043)) (lf 98967590600866) (lf 7047028807) (lf 132506990739632)) (node (node (lf 97316510998665) (lf 12482986042) (lf 97316510998665) (lf 97316510998665)) (lf 15906218155) (lf 50033618214931) (lf 3293443)) (node (node (lf 118209782145159) (lf 128658296356966) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 136903762026649) (lf 3293509)) (node (lf 8117288054694580748428) (lf 846779546229620890) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 86321394720907) (lf 548899) (lf 86321394720907) (lf 86321394720907)) (lf 6715398561535624495238) (lf 50033081278475) (lf 66528306159701)) (node (node (lf 10403094675) (lf 16107044928) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 6241820693) (lf 3490073)) (node (lf 119307817394327) (lf 1396146674501828630) (lf 12765561280206010400794) (lf 3359063)) (node (lf 720663361889681550) (lf 851282596235411612) (lf 132506789404873) (lf 117657408552976))))) (node (node (node (node (node (lf 548875) (lf 131951059927056) (lf 548875) (lf 548875)) (lf 53328528793629) (lf 1499295) (lf 136905372803273)) (node (node (lf 918828892453707914) (lf 1335386) (lf 918828892453707914) (lf 918828892453707914)) (lf 1384489) (lf 113263389532298) (lf 16443662549)) (node (node (lf 14161207443) (lf 737347) (lf 14161207443) (lf 14161207443)) (lf 792729753094504590) (lf 14295916693) (lf 3408159)) (node (lf 119309428072601) (lf 101717107957911) (lf 51133398229021) (lf 3359067))) (node (node (node (lf 4764852231) (lf 128653061865496) (lf 4764852231) (lf 4764852231)) (lf 88521357631633) (lf 1679561) (lf 129207851638955)) (node (node (lf 96216999387275) (lf 113261375242286) (lf 96216999387275) (lf 96216999387275)) (lf 15637881001) (lf 44535523139655) (lf 136905574121688)) (node (node (lf 30238247673875) (lf 136353267253326) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849681) (lf 119311441649815) (lf 3309867)) (node (lf 50029859659787) (lf 35737953443865) (lf 1585320401323098192) (lf 3424615))) (node (node (node (lf 110510650499207) (lf 133051376877596) (lf 110510650499207) (lf 110510650499207)) (lf 1400995) (lf 127007083520135) (lf 1974385)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 44535523123217) (lf 16376496348)) (node (node (lf 118207768879251) (lf 15033213024) (lf 118207768879251) (lf 118207768879251)) (lf 133602945163411) (lf 123709622509781) (lf 3277117)) (node (lf 121506840682651) (lf 4094124083) (lf 827491) (lf 3506545))) (node (node (node (lf 10403029131) (lf 131951999451166) (lf 10403029131) (lf 10403029131)) (lf 56628540203047) (lf 5973286921) (lf 7718199347)) (node (node (lf 792721505079378056) (lf 131953878499386) (lf 792721505079378056) (lf 792721505079378056)) (lf 15906218125) (lf 133605092909203) (lf 3514795)) (node (node (lf 48929945346069) (lf 133056611369066) (lf 48929945346069) (lf 48929945346069)) (lf 12148170901) (lf 9150593986187843240136) (lf 3342663)) (node (lf 1302559) (lf 35738221977629) (lf 1908841) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (lf 35736342749201) (lf 35737953509409) (lf 1117024664621465768)) (node (node (lf 25840603766799) (lf 15704342563) (lf 25840603766799) (lf 25840603766799)) (lf 3825606697) (lf 6241787981) (lf 1117027414004367540)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 16443482325) (lf 3522847)) (node (lf 7969822186296669536392) (lf 12282290327) (lf 15101305045) (lf 3318163))) (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 88521223381137) (lf 1630279) (lf 1062978719843958954)) (node (node (lf 113809185431687) (lf 11677769774) (lf 113809185431687) (lf 113809185431687)) (lf 32438747504683) (lf 1504246261309030414) (lf 1121530463204868280)) (node (node (lf 47830433718279) (lf 126458199326806) (lf 47830433718279) (lf 47830433718279)) (lf 1080961229026328744) (lf 118761685827734) (lf 3506479)) (node (lf 102814874558611) (lf 136901614297269) (lf 123709890961569) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 95668115193886) (lf 110511187435657) (lf 110511187435657)) (lf 10773348927599370633250) (lf 127008023044231) (lf 1657386792527724592)) (node (node (lf 82209907429036952849072136) (lf 131953610063926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094042157) (lf 62128917192781) (lf 134156258083004)) (node (node (lf 100615582834823) (lf 133055940280416) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 136904298930391) (lf 3440961)) (node (lf 103914654638221) (lf 3959840795) (lf 1892455) (lf 3309941))) (node (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (lf 127005338443943) (lf 15638143177) (lf 133605898215603)) (node (node (lf 3422724115) (lf 13825065024) (lf 3422724115) (lf 3422724115)) (lf 25841409253391) (lf 5973385299) (lf 3211535)) (node (node (lf 84626873552489231146975240) (lf 136355683172466) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16443187381) (lf 6241869907) (lf 3359055)) (node (lf 1288047087694594062) (lf 103916399665309) (lf 66527500755017) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 53328528777241) (lf 1441187618644951072) (lf 1925227)) (node (node (lf 43432789794827) (lf 16241279011) (lf 43432789794827) (lf 43432789794827)) (lf 11879653543) (lf 14832738507) (lf 1693419988130267192)) (node (node (lf 86321931657363) (lf 117661569302606) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688721) (lf 1761367) (lf 3260709)) (node (lf 17044376608787) (lf 66524279136309) (lf 15101304989) (lf 3490145))) (node (node (node (lf 13355835527) (lf 10469507100) (lf 13355835527) (lf 13355835527)) (lf 725166411895472272) (lf 98530627489893313900199942) (lf 16175177963)) (node (node (lf 113811198697611) (lf 133052584837166) (lf 113811198697611) (lf 113811198697611)) (lf 129205167038635) (lf 113813011087502) (lf 876635)) (node (node (lf 47832446984211) (lf 136353804124246) (lf 47832446984211) (lf 47832446984211)) (lf 32439284424723) (lf 66526426882133) (lf 3309875)) (node (lf 837756402579759242) (lf 136901614280857) (lf 15101296800) (lf 3244397))) (node (node (node (lf 1812045835) (lf 10603749406) (lf 1812045835) (lf 1812045835)) (lf 1417385) (lf 1646665) (lf 132506990739632)) (node (node (lf 88520417992841) (lf 12482797626) (lf 88520417992841) (lf 88520417992841)) (lf 7315365933) (lf 1728595) (lf 3227907)) (node (node (lf 118209782145171) (lf 16107044965) (lf 118209782145171) (lf 118209782145171)) (lf 7852171315) (lf 136903762043033) (lf 3547567)) (node (lf 121508719730837) (lf 103916399648939) (lf 1612345848116068390) (lf 3424633))) (node (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (lf 127005875364007) (lf 1663051) (lf 1099011914909499570)) (node (node (lf 3422773267) (lf 827456) (lf 3422773267) (lf 3422773267)) (lf 1360112928808026126) (lf 7852466261) (lf 3211543)) (node (lf 101715094462613) (lf 1499191) (lf 6107586635) (lf 3539279)) (node (lf 10805829783) (lf 12685107357) (lf 108807751456828358694338600) (lf 9664200720)))) (node (node (node (node (lf 1543577607) (lf 117657945423896) (lf 1543577607) (lf 1543577607)) (lf 35736342700049) (lf 811075) (lf 7181262891)) (node (node (lf 43433863536647) (lf 100067235512366) (lf 43433863536647) (lf 43433863536647)) (lf 12416589993) (lf 14832738445) (lf 136905641238745)) (node (node (lf 954862087519248530) (lf 126457662455886) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446929) (lf 1540279456911376406) (lf 3326247)) (node (lf 50031738724379) (lf 66524279136297) (lf 1843297) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 352291) (lf 127007486189767) (lf 15906726061)) (node (node (lf 6420178585566483398790) (lf 12214362166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129205167022219) (lf 53331750412365) (lf 16443613405)) (node (node (lf 47832446984199) (lf 15704342618) (lf 47832446984199) (lf 47832446984199)) (lf 102816485367955) (lf 66526426882073) (lf 3473719)) (node (lf 51131384569877) (lf 1116994424628740248) (lf 133606435250403) (lf 3375473))) (node (node (node (lf 5033287691) (lf 123155906297886) (lf 5033287691) (lf 5033287691)) (lf 1368103) (lf 5973352521) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 123157785346106) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685025453) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 6715326495144419672198) (lf 131956831289446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7852236853) (lf 136904298930377) (lf 3342661)) (node (lf 8117414157133615939732) (lf 1548349) (lf 127558852821190) (lf 3539321))) (node (node (node (lf 95118293082253) (lf 13825761358) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707362447522) (lf 99740291233316286277107722) (lf 13724904574675183108148)) (node (node (lf 12013707411) (lf 16241279040) (lf 12013707411) (lf 12013707411)) (lf 11879702671) (lf 7852433429) (lf 3522841)) (node (lf 101715094462601) (lf 1396146674501730326) (lf 1810525) (lf 3424599)) (node (lf 1318945) (lf 1532087) (lf 132506789404841) (lf 9664413712))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228a4b8c5cb0c69 0x1fda4b9c317063e 0x25ce4b987f1062a 0x19424bac4c90955) (w 0x23c179497792e6 0x25ee3f487a492f3 0x1d2c4bec7e90e09 0x105c4c0c1ed12ff)) (q (w 0x26163ec872a9307 0x17a44a849878f4e 0x151441249899292 0x1d2a4c6c5e91317) (w 0x1514414498f8fd2 0x7b24c8c96d129a 0x1bc05f49938352 0x265e05984b8932b))) (q (q (w 0x1ea434b86e50fb5 0x1d5637487549333 0x1f64384499b882e 0x262c4a4499d8f4e) (w 0x1b9c3a9498b92c6 0x1f5a4cfc70d082e 0x268e3a789a18fb2 0x269e20b89a58d2e)) (q (w 0x26a63eb87d90f81 0x10b24d5c5bf0bbd 0x1fa439449ad8aaa 0x7c44be87d4935f) (w 0x1f5c3ec87929363 0x16b24dac5ad1367 0x17a434a49b78426 0x26ee4be87909373)))) (q (q (q (w 0x1aec47549bd83e2 0x1aec42949bf928a 0x1f524e1c85d1383 0x1f5c34c49c58fd2) (w 0x25ec3ea49c78dc6 0x17a44dc85d31393 0x250435d88e69397 0x24f435d88e2939b)) (q (w 0x1d743c78718939f 0x274e21289d1849e 0x275634c89a3082d 0x1ca24ebc6e50f51) (w 0x271439d4729931e 0x26664cc85d4938b 0x12ea4ecc29d0c29 0x1fa43df49db8066))) (q (q (w 0x277e374870e93bb 0x1c544f0c7d30f6d 0x1d6a4f1c24f0c6a 0x2786212863513c2) (w 0xbc2379c7990de5 0x19a431449e584ce 0x27a618a841693cf 0x27ae4a085851089)) (q (w 0x1c2a4f6c6bb1289 0x237a4f7c72d0f8a 0x1aec4a049f18d76 0x27d635d893893e7) (w 0x14ba4fbc57503dd 0x1ae446e49f982a2 0x6a40f749fb8d6e 0x25de2f4897693fb))))) (q (q (q (q (w 0x27fe109820f1001 0x105c2d686930ca1 0x1a4e3a587910f7e 0x280612483490031) (w 0x280e49484491279 0xdea399c7e10e65 0x17cc3264a05873a 0x27743d243118622)) (q (w 0x1932503c64b0be7 0x27bc0f74a099352 0x83409581f09417 0x283e1b1834a941b) (w 0x284616d82dd0d91 0x18b2509c6370ca9 0x1f4c3ad4a158c6e 0x28662ab86ac942f))) (q (q (w 0x7c250dc6810ce9 0x16e250ec41512fe 0xfdc46a4a1f8ac2 0x288e30386a69443) (w 0x622512c8830031 0x1e643cb4a278762 0x1dca515c7531453 0x1e643ba4a2d8f8a)) (q (w 0x1cf2517c72f0eeb 0x26ec2d54a318dc6 0x1e1a0f5c1eb1467 0x221c00c47878fd2) (w 0x23740d781b1110f 0x21ee43d8018946b 0x62445c88b0031 0x112425a487790ee)))) (q (q (q (w 0x10b42c985b6946f 0x28e62dc85610ab6 0x28ee2c9858f0859 0x1cb24d6c54b1359) (w 0x1d4417a872d8dca 0x6dc00981b4947b 0x6de3f4873a836b 0x1a6239dc9c506fd)) (q (w 0x6dc3a54a3f9346 0x1d02521c37f1483 0x2916386837f0dce 0x1c243bfc7d90efd) (w 0x1df2524c51f148f 0x29363ea8a4b8fd2 0x1c22382c9dd0e09 0x1ba43e44a4f9462))) (q (q (w 0x1cac17a4a518ca2 0x21ce439801894a7 0x24da374c6e90e61 0x295647888c3073a) (w 0x231c461853911a5 0x2966525879094af 0x1df252dc6e70e19 0xe744a8498f931e)) (q (w 0x16aa52ec8c711ea 0x1cba52fc6e70f2e 0x1b9e38682f50dce 0x1c5c19d86db0e69) (w 0x220e441825c8db7 0x1c6a530c7590849 0x2742370c24f0dc2 0x1aaa1adc42506b6)))))) (q (q (q (q (q (w 0x26bc3c8471b8d02 0x28ac20a49d185ea 0x299615d862c94c7 0x18aa533c6810ce5) (w 0x28f420a4a698b7e 0x29b63f4876e94d7 0x1f9c3c44a6f8f22 0x29c621e84ba8f13)) (q (w 0x1a9a539c7a70bad 0x28b43854a758d02 0x1b8e3718a7294ef 0x1e02539c6410cb1) (w 0x261439e4a7993ae 0x12d403880be8e7b 0x29240f849858976 0x239435d893e94f7))) (q (q (w 0x1f643b84a7d93f6 0x2a062f485d694ff 0x62541c99f03e1 0x21fc00c4a8590de) (w 0xbd44f781f090ff 0x152c271852c950f 0xa0612282809513 0x2a2e14b829d0cb5)) (q (w 0x1f0a546c46f0cb5 0x18b42e24a8f8dca 0x14e445c4a9180ea 0xb943164a939152) (w 0x26a434d4a9585b6 0x113425d4a978c96 0xf0412c83be9533 0xf061898416877f)))) (q (q (q (w 0xef254dc44b0975 0x9fa54ec25704b6 0x99c49e427f8532 0x11d2550c8c5153f) (w 0x1cf417b4aa3854e 0x2a963f086d08e7b 0x2a9e127800b0e22 0x1a62554c5e70d2d)) (q (w 0x2c43fa467d8cfa 0x1a62555c8d910a6 0x1ca420a4aad8a8a 0x1b440054aaf85e6) (w 0xec25d46d18da6 0xdfc4e2869a8da7 0xe6c1ce882c9563 0x227c1ce88a29567))) (q (q (w 0x2ade1d08698956b 0x1762556c3a11559 0x92c2e14ab984ce 0x2aee372873e8b87) (w 0x2af603780710c61 0x2afe20b8a411409 0x1a6a560c39d082d 0x18dc3154ac38bd2)) (q (w 0x27764ee876e958b 0x1b1a372c6e50ea1 0x1b943e14ac78cf6 0x1b2a564c4170dcb) (w 0x1b1a565c67b07be 0xe7442a4acd8c6e 0x2b46520837c959f 0x18cc5634ad38826))))) (q (q (q (q (w 0x1b341b886c6958f 0x1ea655d87a895ab 0x195255dc67b0d91 0x143c3664ad78bfa) (w 0x2b6e33d869895b3 0x1da256ec5e70ba5 0x2f454247698fc2 0x11ac1554adf8172)) (q (w 0xc4c4034ae188da 0xbac18a8ae3916a 0x2b8e4b98ae295cb 0x2402573ca4b0f7d) (w 0x10fc25d4ae98742 0x10f42a3842c95d7 0x114a576c5310a5a 0x14c42968aef88d2))) (q (q (w 0x2bce21e852e95e3 0x140c2d84af58a9a 0x2bb457bc42d0a02 0x1f643d34af995ea) (w 0x2bf622484bc95f7 0x14c239dc73b0d2d 0x10b257fc039007a 0x2f425c4b018a12)) (q (w 0x2c0e21e84b4817b 0x195432c82a30c25 0x151c2a6842c8c27 0x2c1e16f83fc960b) (w 0x10b2584c44b0a61 0x11a42164b0b8abe 0xf0e12b83c2961b 0x10b2587c62d11f5)))) (q (q (q (w 0x14fc34c4b118a06 0xccc12b83309627 0xcce0db87be8663 0x2c562eb87a906fd) (w 0x184258bc3630775 0x2c6635386ab054e 0x62398ca510e61 0x28c41be48119022)) (q (w 0x2c6e3e0865094a3 0x10940058aa50eb1 0x9461288018954b 0x16e258ec5bb0ce5) (w 0x2c7e213842b0ad6 0x204a590c50b0d8d 0x10b2591c89f0736 0x298c2d4405180a2))) (q (q (w 0x2c9e26985ac964b 0x27e2594c7990f8d 0x143c33849f9935a 0x18342a986a69657) (w 0x140c21684e9165b 0x1a9c15386aa965f 0x14c4234852c9663 0x2cd604787f29667)) (q (w 0x2cde2bf867b0d95 0x198c36dc6db049d 0x127c0714b3986ae 0x2cf61ea86c89677) (w 0x2cfe0f68a470a39 0x7b45a0c9bb0b51 0x2d1609681ec9687 0x2d1e23c847d1549))))))) (q (q (q (q (q (q (w 0x7c25a4c5bf0ce1 0x9725a5c37d149e 0x2cc4363836b05ca 0x28fc2094b4d8d56) (w 0x179c33d8694947f 0x196a5a7c5df0ce2 0x29642d64b518bf6 0x285c3bc4b538a3e)) (q (w 0x2a9226ac4d5084a 0x10b23bcc4dd09b2 0x196a50bc5610ab6 0x105c34d83090bce) (w 0x15645854b558756 0x26ee4dd85ac9617 0x2442658b5783de 0x2d6e0cd81ec96b3))) (q (q (w 0x17a42a289b50d35 0x3940168052936b 0x1124298405381d2 0x12ec01a898496bb) (w 0x120431e862896bf 0x2ca6594879696c3 0x228a5b1c6bb1141 0x29bc2554b658426)) (q (w 0x15e42904b678b5a 0x1f14385878103e6 0x293c1be4b698ee6 0x228a5b6c1ed16d7) (w 0x18ec12e4b6f843a 0x2cc458c836316e3 0x18dc45a4b738d56 0x7b42bc851c96eb)))) (q (q (q (w 0x1fa4387877d16ef 0x1c3e3cd87910eae 0x2de628e8a4703e1 0x192a5bdc9bb03d9) (w 0x29240f64b7d8992 0x20c25bfc13d1493 0x17a45ba4b8196de 0x17825c1c7ab0ba6)) (q (w 0x16b25c2c2730bfe 0xd145b14b878986 0x2e2e14b82809713 0x2e363d085bd0ba5) (w 0x18845c7c6870ce1 0x2e4e1fb88309723 0x2e5e3658b958b0a 0x2e5a5ccc2231145))) (q (q (w 0x2d944274b978afe 0x1d7e3af842496cb 0x5a40ff818d1025 0x2e6e022818882d3) (w 0x2d8c1a286870ce9 0x2e7e1ff8b62973b 0x204a5d0c3ab1145 0x2dc458c4ba382a6)) (q (w 0x21bc5b8c3411662 0x2dc450786aa974b 0x152433a852d020a 0x2ad434b4b718d06) (w 0x174c4e4869a974f 0x2ea645888b50bd2 0xe84298842f0c6e 0x2eb605a84bc9757))))) (q (q (q (q (w 0x414293801902be 0x14cc2a588131756 0x16ec33a889f10de 0x2ea2293c6870ce2) (w 0x10bc5d5c637156a 0x2240f84baf8a56 0x1efc32585a50972 0x1e643d2870d0fd2)) (q (w 0x22d42f48b830ba6 0x213c31b88b10c66 0x2ebc2a28813029a 0x14ac296842f0246) (w 0x1a1c33885bb0a4e 0x2e7c4378b711172 0x2ad45a545279156 0x16e425c81ff0112))) (q (q (w 0x1c36091889f109e 0x12e2503ca070ba5 0x41400c870d016a 0x149c4568b0515da) (w 0x22e43438675066a 0x10ac4378b9f16e2 0x100c5b145279156 0x149c22a84b48e1b)) (q (w 0x17a42648a968a4f 0x227c1d08b75152f 0x22e45c488130c66 0x152c2a488ad0cea) (w 0x14ac2998b050a16 0x2c625b8c8b10856 0x88c5a94b838a66 0x2e945b14b9f8262)))) (q (q (q (w 0x10cc5cf88130aba 0x1a0c44f88b50992 0x1a0c4518b831162 0x2dca5c1cb890c6e) (w 0x19d45c188ad0ab2 0x281a5b9c86f0d06 0x1e0a503c5e90992 0x281c5ba47838f32)) (q (w 0x2e9631984331707 0x1a1c33885bb1705 0x28025c1c6330866 0x2e0c4544baf857e) (w 0x16ec5d54b839172 0x229c21986870ce2 0x2dcc45c8b9d1162 0x229c2298b711152))) (q (q (w 0x16ca5cec8ab0a4e 0x13343f882350b1e 0x1e943f487bf0c96 0x2dd429985e90ba6) (w 0x204c34386710b76 0x10cc3198b9d0a7e 0x2dcc5c188ad1172 0x229c2298b711152)) (q (w 0x2e4445888ab0a4e 0x26e44d4864a8a4f 0x2dc645888b50bd2 0x1d0a5b9cab50d35) (w 0xec29647438eae 0x10bc25a4b758a56 0x12e401b84b49707 0x112c01984bc973b)))))) (q (q (q (q (q (w 0x5742984b099612 0x281c1d0842f113e 0x22b440988b9152e 0x2c142a58549114e) (w 0x10ac5ba8b090a66 0x228c5cf8812952f 0x22e431b8b190aba 0x229c2198ba50992)) (q (w 0x22d4458889f173a 0x19d45c488ad0c6e 0x19c42dd8a971152 0x149c31b88b50d0e) (w 0x2d8a5c4c6331162 0x28ec3658b9f87a6 0x14cc58c8a92974b 0x19d45d288ad1712))) (q (q (w 0x1a1c33885bb152e 0x18cc2938637116a 0x149e5c888ab1162 0x2a5e45a84c916e1) (w 0x2e263258b290b4d 0x2e3a5c8c7430701 0x149e2938bab8b7e 0x2ec65ba84530a55)) (q (w 0x2ece3f880b1109d 0x2ed625a8b9d08a9 0x16a25dbc4c90c9d 0x18f42164bb98a66) (w 0xb02293c5271777 0x16c25dec06f175e 0x141458c4bbf8a9e 0x18f42168bc18a02)))) (q (q (q (w 0x2b9c28d4bc38a4e 0x2f1626484330c96 0x16b41c9812302d1 0x1e043ca869b0a3a) (w 0x192c3e187c50fb6 0x2f145da88a682d3 0x10b427088a91526 0x2f0c45c85e90c7a)) (q (w 0x149c26b8633116a 0x1f6e31b88ad1162 0x19fa5e0cbc10a4d 0x16f44e58ba906ba) (w 0x12ec3d087cf085e 0x1fc43ae80af0f1e 0x134426984cf084a 0x22c4457886d114a))) (q (q (w 0x121400c8169116a 0x2a4c2f48bc5114e 0x21bc45a8bc11172 0x135c31986170cbe) (w 0x140428384e509da 0x126421684e11152 0x1f6c31b88b10a4e 0x4f40f64169915a)) (q (w 0x1f545d0869a8fb7 0x1e743f087589783 0x18f457b4759884a 0x1f3a0b4c52702d2) (w 0x109433f875d0f1e 0x2f0e2f485d295ef 0x180c2f082990d59 0x2f261c18672978f))))) (q (q (q (q (w 0x2f2e30182730bc1 0x2f36342833d0ce5 0x14042818b4d0d95 0x149c31e8681085a) (w 0x1d6c2124b4d90de 0x9cc5d7834a8eb7 0x642428450979f 0x18c42ef85e1007a)) (q (w 0x2f4612b82dd0c2a 0x178419e844d04f9 0x2f4e30a825d0bbe 0x177c2f0844d179d) (w 0x11425e7c2590b7e 0x2f562ef85e1007a 0x6413a844d0bc9 0x2ef425c4bd7890a))) (q (q (w 0x2f3c14e85e5089a 0x2f4c5eb85bf0c62 0x1e0428d4bbd8b7e 0x17943e1842f0f8a) (w 0x179c30a829d0c96 0x2ef445384c917aa 0x22a4549867317a2 0x2eec27284e10a0a)) (q (w 0x149c26b863310de 0x2d3445a81690b7e 0x177c4ec85e48f87 0x14145d2867293b3) (w 0x1f0c45685271776 0x5a645581690b7e 0x5a2293c5fb0d4d 0x1a0436341698c6e)))) (q (q (q (w 0x18b415f8b628f87 0x2e9654a83fc969b 0x1a043648b9f0ce9 0x2ed25dec8ab02d2) (w 0x2f462168bcf8902 0x1b742f5878f1719 0x1374011800b0ef2 0x12bc28d851f08fa)) (q (w 0x1eac3b7877d12ea 0x1e5c3c887990fd2 0x2e3626484330b4e 0x204a5e9c29d0c21) (w 0x169a5ebc51f025a 0x10925ecc51f14b2 0x19ec5d344258eba 0x2d8c5d7867507fe))) (q (q (w 0x1d763d287e90faa 0x16ec3ae8b830ba5 0x1204584862d0c52 0x1d7645c842d02d2) (w 0x1dc42d3857112e9 0x1e9c3f487d90f22 0x2c6a3d2c4c90f4a 0x18d43ec8b0985a6)) (q (w 0x1a5454b87b50fae 0x19c43ce867b0fc2 0x21b445285bb0b7a 0x17a430b865f115e) (w 0x18d645a84c91162 0x22c42f487a50ba5 0x26dc45147b5916a 0x120c5a64a978f22)))))))) (q (q (q (q (q (q (q (w 0x14c40a881470032 0x15b431a87b5085e 0x1d744538bb10a66 0x122c0b4886f115a) (w 0x2ef445c85e9085a 0xb023aec8b1116a 0x128c25c83d500ca 0x2c6e240862d152a)) (q (w 0x228c1d582150825 0x1aec45083f71062 0x204c3eb87d90e9e 0x2ec429985510d2a) (w 0x1b3433d83df1636 0x21bc3ae8a3b0d8e 0x22e42f4842d02d2 0x1d7645888b5177a))) (q (q (w 0x229c21986350f69 0x122c4588a93179e 0x18d645488ab1172 0x16ec33c83d70c55) (w 0x14cc2d847b59396 0x1aec45087b50faf 0x1b1c36684330cf6 0x22b45e88a3b114e)) (q (w 0x22ac3ae88a90c6a 0x22e421688b102d2 0x278231ac8b5177a 0x150c2a0875d85a6) (w 0x1efc54b864b0ca2 0x1ed62f488af114a 0x278610982251765 0x151429681471025)))) (q (q (q (w 0x182412e4a978a66 0x125c1b28a950caa 0x1a043e186750d92 0x1b341ea8b629637) (w 0x21bc58d8612969b 0x18d631a842d02d2 0x6a40ce8b931141 0x2e4e2b884ac9637)) (q (w 0x13645a34ba78b56 0x146c2f7802909ba 0x1df42e985d90956 0x1e643f487ab0ede) (w 0x169c5ec87970f22 0x1c2c0f7476f8866 0x12bc3b9c7730f8a 0xffc44f477d8122))) (q (q (w 0x2e7c36447979142 0x2d1e201884e8fd3 0x18d25cfc13d06f9 0x5a43f446358d0e) (w 0x18d645586350cea 0x18ac3148077090d 0x22c45e188b48fd3 0x2ad41d58ba29767)) (q (w 0x268c2094ba39146 0x29fc3d34bbd8d36 0x22d45d989750f4f 0x2f462c786c694ff) (w 0x14242dc4bdb8d0e 0x179c32b4bdd8b6e 0x2f8651d86c697bf 0xb025f1c43312e9))))) (q (q (q (q (w 0x1b325f2c3d705b6 0x14aa5f3c42d092e 0x2eac31a4be98892 0x18a403b8be517ce) (w 0x18d453485bf0cf2 0x195231ac86f02d2 0x293428d486f8bf6 0x2f9e04881ee9757)) (q (w 0x105a5f5c42f095d 0x92c2e04bed8736 0x9f6122827c8b83 0x1712142c2450509) (w 0x9241a645c58496 0xb0612382c0869b 0xb0a162c2470589 0x91414142c3848e))) (q (q (w 0xd2e124834a8507 0x2b7a507c249141d 0x91413f4adf816a 0x2f961248be484ff) (w 0x19fa2fac5c90be9 0x106421d467f8b9a 0x11fe20d847e8877 0x17da158c23f0561)) (q (w 0x17242fc45f78b92 0xcee120833a8bf3 0x137a135c23d04d5 0x8f413644df883a) (w 0x10e620c843884db 0x16f221bc419086d 0x51c54445bd8486 0x2cde1ef8b369513)))) (q (q (q (w 0x2a4259cc5cd1671 0x10743bc4a918496 0x1dbe29c876e8ef3 0x2a36ec6dd0015) (w 0x1b5400546df8dbe 0x1b5e36b800a8dab 0x93a005c6d90015 0x1c4c12746d98e22)) (q (w 0x1c4e38a824e8e23 0x93a38ac717049d 0x1f9435e424f8e32 0x1c0e3f387028d7b) (w 0x1bc237dc7d90df5 0x1e6437e46f18f8a 0x1bfe3ab86fe8dfb 0x1d8238bc7e10f39))) (q (q (w 0x1f8439047198fc2 0x1c8e3f187228e43 0x1c4236ac7e30da9 0x1f4c3cf47118fc6) (w 0x1d863e987b08eaf 0x1c4a36bc7d30dad 0x1f4c3ad47138fa6 0x2e3de800a8eb7)) (q (w 0x1bb238ac7bd0e29 0x1e3c37a46ed8f1e 0x1d963c787648deb 0x109236ec78f0db9) (w 0x1d2438f44258f1e 0x1ce63a487388e3f 0x6236fc7490dbd 0x95400c4245848a)))))) (q (q (q (q (q (w 0x92e125801884ab 0x62123c2470031 0x94c00c42498492 0x1d26426801884a7) (w 0x623c7c88d0031 0x225400c47999132 0x1e7e44e80188f3b 0x97200cc8910031)) (q (w 0x5412e40118022 0x5e00b825c802b 0x9762e3841f0b79 0x2a422dec2411671) (w 0x8445ac407380e6 0x10b42828be08f63 0x2f823dec63502d2 0xf5436647c582d2))) (q (q (w 0x18ac24b8b4c8fa7 0x5a43e286690c52 0x10923dec6350f7a 0x22aa3e2c53d0a6e) (w 0x1bc54247bd8f7a 0x2eac4dc47d98972 0x96c13d834a8fc3 0x13a422782c10bca)) (q (w 0x1f8e086824907b6 0x1f9645986b71155 0x4412447bd8f7a 0x127432c47e7802a) (w 0x22363aa8414909b 0x12ea448c407109d 0x1b7439b489595be 0x1a64526851c9133)))) (q (q (q (w 0x2a4635c88a0913b 0x184a59cc19d0fb5 0x140c5954b4d8c82 0x19cc28286789657) (w 0x2eae3b984b096b3 0x12225f7c1ef109d 0x12ec25a8bf180e2 0x2fd635b88b297e7)) (q (w 0x2fde36582e50c89 0x10bc4ec4bd197a2 0x2fee547864e97f3 0x16da5fec10d09d1) (w 0xb0a5ffc5950466 0x268c34d4c0180de 0x179c601c4171347 0x301632c86550612))) (q (q (w 0x5400b80111509 0xcd426b8674980f 0x1dce3b984ac9813 0x1dca605c00f0371) (w 0x2c723b9c091099a 0x113c5424b1d866a 0x303e1ef8a3e981b 0x2272608c12d167d)) (q (w 0x1acc455489d8262 0x30563de8c13916e 0x1c400684550975 0x30664bf8412982f) (w 0x277632589dd0955 0x1b2a60dc1ed109d 0x18cc3664c1d87ee 0x3086319864a983f))))) (q (q (q (q (w 0x1fa244ec3a11139 0x2b2c34c4c238c6e 0x309e3ea8c258826 0x30a63c28a4b0eaa) (w 0x17d638887af0be9 0x2d123d7c0711509 0x2fdc3634c2b8412 0x1942616c68b17ef)) (q (w 0x1b32617c4170dca 0xdc43474c3186e2 0x30d601b85309867 0x30ce3638c330d99) (w 0x184a61bc4970c51 0x2c9261cc1690b7e 0xc244518c3b843a 0x166c1ef86591062))) (q (q (w 0x30f632086c70d92 0x1b3261fc2df180d 0x2762620c57f172a 0x29a42df82bf181a) (w 0x303631a84e702d2 0x2b342ff8689180d 0x125c15b86130caa 0x5a43f486290c56)) (q (w 0x3116013843a9887 0x14b25b9c5e716e5 0x166c2164c47829a 0x312e3668c498b32) (w 0x2c6e0ce8b1b1062 0x16a2590c5091641 0x2c846194c4d9732 0x31461118412989f)))) (q (q (q (w 0x14bc295810709d5 0x110c2fe85de98a7 0x315e22185de98ab 0x315262cc4270fd1) (w 0x11ac32a4c5b8b7e 0x317e0a6852e98bb 0x31162568c450955 0x18a2630c309082d)) (q (w 0x2fe44ba4c638b7e 0x18a43f48477084e 0x19fa4bac4a50b7e 0x19c25fcc69b06ba) (w 0x1a52632c68709c2 0x1a243394bf997f2 0x1d6c3c6858c98cf 0x12ac02f847e8b1b))) (q (q (w 0x126c070475b895e 0x48c0a68c1a8f1b 0x194424a875c9837 0x228a24ac5e90c96) (w 0x1d7618483df164a 0x2ad23d9c6e10f65 0x28ac2d448919122 0x14aa635c41318d3)) (q (w 0x18d422189ab08de 0x31be23b84ac98db 0x26aa638cb991025 0x192c2178c738bce) (w 0x1e545258a8f0a36 0x135c5a74c758f22 0x147c28e89a1085e 0x26dc614813d0f26))))))) (q (q (q (q (q (q (w 0x228c55a884f0426 0x16fc1ff889f0806 0x179423585e0936f 0x1a243058c3e969f) (w 0x2b3450986cd0cb2 0x30fe26488b50c6e 0x31de16e80770585 0x2b3263cc3e51875)) (q (w 0x2a924f3c63713ce 0x1dbc4584c7b812e 0x30fc3f489b70b76 0x229445786371882) (w 0x109c45584a510da 0x169c4d98bf88edf 0x30fe359856f09b2 0x1e4c3678b950b4d))) (q (q (w 0x2f143bf867b0c66 0x1f2c61f851b0fc2 0x1e942e9825d0e2e 0x26dc45884330bd2) (w 0x18d43b788b50992 0x1acc45b86bb1142 0x1e9645586b71166 0x1dbc3f0cc391885)) (q (w 0x2a4c45488b9094a 0x1acc45b86bb1142 0x1dbe45586b71166 0x1e4c25585710b4d) (w 0x146c3c0877f145a 0x1aec4db88a0972b 0x1adc45986b3116e 0x22e43b788b50992)))) (q (q (q (w 0x26de4548a931156 0x2e544db84331161 0x135c3b788b50992 0x2a4c45488b90f4a) (w 0x3164621476f9156 0x1e9631b8acd0cd2 0x2ad442782131809 0x18dc1ff84031146)) (q (w 0x25d435f8670936f 0x11e45f149758b7e 0x29b44ba88b1171a 0x22d426485a70f22) (w 0x21b445288af136e 0x228454988a91172 0x22cc35988b70d76 0x1dbc2bf88ab0d6e))) (q (q (w 0x318c24b87e892eb 0x1f545b949b78b7e 0x10cc28d8a4b1426 0x18dc1ff89b71162) (w 0x22dc35d88a1094a 0x22ac35b88b30d66 0x26dc3198c7496e7 0x169c5ca84331162)) (q (w 0x135c5b988b50992 0x22a445c84a512ea 0x22cc35988b71526 0x1dbc2bf88ab0d6e) (w 0x25d6227852e8edf 0x10b25b9c3650699 0x14aa5c6c9f9088a 0x108c5fc4bc598ba))))) (q (q (q (q (w 0x1b843dd87d112e2 0x1a6c169828f06ba 0x2a3c4d086511372 0x169c5c487950f26) (w 0x28cc0f6435d8bd2 0x1eee2378a128847 0x29fa5e2c637178a 0xd745c4861b0c32)) (q (w 0x17a4264886d115e 0x2fe253fc8b51162 0x10943e087cf1342 0xd742c18581092a) (w 0x11e43ac4b898bd2 0x17a450389dd04ba 0x269420947598992 0x228c55a820713bb))) (q (q (w 0x19ec1ef83f71062 0x18cc503c6c70d9a 0x311c0a9884f0eb2 0x14ac2968813085e) (w 0x2e2429985410a8a 0x22c445a85e90992 0x18d46368457178a 0x22ac43688a5115e)) (q (w 0xd7261cc8b71166 0x1acc43688af1882 0x132435d88a10d6e 0x54c503884e987f) (w 0x2bec5844c43829a 0x1d64584cbb312e2 0x974621852f085e 0x109440987a10f72)))) (q (q (q (w 0x14cc2a185410a8a 0x22c424585e9187e 0x22bc6068169085a 0x22d426484e1114a) (w 0x22e43b78c390f4a 0x1acc45b86b71166 0x129445586bb1142 0x310e1a08672987f)) (q (w 0x18fc6038c758d12 0x110c4d587e90c0a 0x16aa63ec4270b7e 0x84c2098697166e) (w 0x1f243aa88a31746 0x1f044d087c71452 0x15d42d18c1a966f 0x1f41fb81e08b47))) (q (q (w 0x84441887f10362 0x168c2d581ff16de 0x1f243e389df1452 0x1aec45086330c96) (w 0x213c503814d109e 0x27e40a68153150a 0x139c35d88a10a5e 0x14cc45586b3116e)) (q (w 0x1fa22d1c5451026 0x1d6431986c70cd2 0x2e242a085a3085e 0x115c63e88b10bd2) (w 0x22d42648c3f084e 0x22944578c390f4a 0x1dbc45c84a510da 0x1acc45b86bb1142)))))) (q (q (q (q (q (w 0x168e45586b71166 0xfdc3d2c6690d91 0x10a45e2859d0fd2 0x1f8631b87e1084e) (w 0x674103897d1835 0x204c0a6884f0f6a 0x14cc2a288310a5e 0x10b41ae848b0b36)) (q (w 0x18d460684e11162 0x22cc45c886d115e 0x1ed645a857f116e 0x19bc3f48b371841) (w 0x2a1415f81b107ba 0x139c0a689f9109e 0x1514295852f1026 0xfdc2f4835d0a66))) (q (q (w 0x10a463e859d1162 0x21b445787b5084e 0x22d42bf88ab1172 0x167c45b88b30fc2) (w 0x1ee412e8b0886bb 0x122c3ac84250f42 0x10b42f485430a82 0x303427088b114fe)) (q (w 0x22e445288af0c6a 0x1adc45986bb1142 0x22d426486b3116e 0x1b2433587e88f6b) (w 0xfdc15f81b107ba 0x2a142738a96940f 0x15043ac8633140e 0x11142ce88b114fe)))) (q (q (q (w 0x109c214845718fa 0x13241ae842f0f6a 0x229445787e1116a 0x22842cf88b9094a) (w 0x22dc35b88b30d76 0x15fc3b788ab0d66 0x51c542435d8b46 0x1e943f445a382a2)) (q (w 0x14cc2b08bd68eb3 0x121c00984e88edf 0x1ed6219851a8f4b 0x1f86214844318a5) (w 0x170a503c7bb0b71 0x284c3f48a7f8bfa 0x281c5fa4a978c6e 0x22b460987bd1156))) (q (q (w 0xffc55a4b0986ba 0x4c4097826a966f 0x147c2eb871f063a 0x292c4bd87a3082e) (w 0x1f7c3ea825d0eaa 0x8541d5869b1752 0x228c45a88b10bd2 0x204c4d588b10866)) (q (w 0x1584234846f1152 0x22cc2dc85330a9a 0x20c432f88b90d6e 0x1ef42db88ab0b2e) (w 0x2c241ae88ad1826 0x19cc1a484e8825f 0x26dc2df86bf0ce2 0x64c07d811e84d7))))) (q (q (q (q (w 0xfd4603471f8322 0x1b3430586891613 0x22cc31b8a13159a 0x22ac35d86b71142) (w 0xd744568c130f7a 0x2b2e565841296df 0x2a3c4588c730ca1 0x1df4385842f0866)) (q (w 0x1fc40ce84cd17ce 0x8c411a89731062 0x7fc609835d115a 0x16c44564b89825e) (w 0x2b1c3274ba386ba 0x1d444d08a8f0d32 0x13341d584170e9e 0x8b43f888a312e6))) (q (q (w 0x292c5e04ac783fe 0x213c2f484330ede 0x2dbc45a8533158e 0x153445488b9025e) (w 0x1ef45d185611026 0x1dbe1ae88ad1826 0x1dbc45889ab0fc9 0x1ef45d1846908de)) (q (w 0x1dbe1ae88ad1826 0x22aa563c6371809 0x2ad420b470d8e1a 0x19641ff874b0612) (w 0x22d45f3863712fa 0x8d45c488a30fe2 0x22cc09781ff1172 0x67435d88a10d6e)))) (q (q (q (w 0x165c418870d109e 0xd74456876f1156 0x10cc13588b096df 0x2d14384877f0a3e) (w 0x2dbc409853f025a 0x10a445c84a50a2e 0x4bc0ff8c130f7a 0x1aec45086b71166)) (q (w 0x20c4386884f033a 0x22b43b788ab0b2e 0xfd4196426b86ba 0x2f1430587590cb2) (w 0x2dbe21386371426 0x2dbc45a84cd12ed 0x1fc45f3870b151e 0x31f445881ff046a))) (q (q (w 0x2c225b7c4a50f7a 0x2f14305875907e2 0x2e2621386371426 0xb3c5d1c6e10fa1) (w 0x98c1a984f70cfe 0x1a5c34d8413082e 0x26843a5837f06fa 0x7b4384897d1462)) (q (w 0x2a9a5d4c3ab0256 0xc740928129012e 0x7b40f782cf07ce 0x1d544ef8413082e) (w 0x1ee416989708253 0x129c21286510c96 0x16ec2be8bb308f2 0x13dc33a867309ae))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c34b869b0cf6 0x4a43c587ad0f92 0xeac5d4889f068a 0x197c43688a5115e) (w 0x204c2bf81ff08ae 0x165c418819d16de 0x22d42f4870d109e 0x31f4458812f1712)) (q (w 0x1adc459826b1152 0x22ac35d88a10f7a 0x304c1ae88ad0ede 0x4a645188b9094a) (w 0x2982097c15912e9 0x14ba135c75b0ed2 0xf413e42d3888a 0x129e32086c686bb))) (q (q (w 0xd762f0835d0bbd 0x31ea386c6390c51 0x1524216476f897e 0x18042ef45498aa6) (w 0x2dbe3008c568f73 0x2e262ef846917a9 0x2ea62b2855d0859 0x19525d9cb111761)) (q (w 0xa7c6034bc18c72 0x30361b58c0697af 0x306e31f8a950d99 0x308631f83f50d99) (w 0x30e634683f10d95 0x175a61fc71d04d9 0xebc3554c578bce 0x31ee1fd86cc98e7)))) (q (q (q (w 0xa7c3564c7d8c7e 0x31fe31b86090cae 0xcb2640c04d0321 0x10a460a4c8385b2) (w 0x321e098889e990b 0x18fc60a860d180d 0xfe41fd8c06982b 0x2c6e58d884e9913)) (q (w 0x15fc2c28c7d1061 0x132450988b498fb 0x2e2429186349917 0x2e264d585bf08d2) (w 0xd72639c68518e5 0x26dc3e14c8d978e 0x20c2647c60102d2 0x15fc2c286cb1912))) (q (q (w 0x324e51585ac9923 0x16aa64ac2e50d95 0x32245c04c979652 0x326609581ec9703) (w 0x326e34283410ce9 0x228c20983ff1645 0x1e6c3aa86bb1142 0xf7c41882170b52)) (q (w 0x1b24455857f0b36 0x155c31e88130f86 0x1a0429988ad0a92 0x174a591cc130252) (w 0x19cc3c085bb13ae 0x13a4219810d0a36 0x18d445884d70a02 0x12942f3846f191e))))) (q (q (q (q (w 0x327645486810a66 0x15944098345190d 0x2f6426b86350cea 0x1aec5ca88a10ade) (w 0x322c45884330a66 0x22b42528c9d1712 0x22a460981290d02 0x2c8e5fa88ab1646)) (q (w 0x292c1be8c090a39 0x2e26209874b036e 0x31c2591cb231155 0x2f5a5cacc07076e) (w 0x2f5e32a865b0c76 0x1f0c36483f70b39 0x2e5464b4bd98d02 0x2f64319863f0c96))) (q (q (w 0x323c58c84270852 0x1adc35d88b31142 0x1aac59888ad1156 0x191c34086a70bce) (w 0x2c8c45684a50992 0x1b22604c1291826 0xdac5844c718c86 0x228431b86c91613)) (q (w 0x22ac35b86bb1166 0x2c8c34086ab1662 0x1f0a643c1291826 0x22d2645c42d0c82) (w 0x3032604cc09190e 0x15fc3e186cb05ca 0x1a0459886ab1812 0x2c8e0948c131646)))) (q (q (q (w 0x2ff63388bfd0ce5 0x302621985d30b76 0x1b625b7c5bf16dd 0x340af4c0d8e2e) (w 0x42c27481b30a5e 0x19d431183dd0806 0x31cc1b18673076e 0x228458486c9182a)) (q (w 0x2cc43558c850d76 0x16c4455859708d6 0x1ef42af86810d4e 0x2fd459181291826) (w 0x278445141299156 0x10b424084b913c3 0xa8c3084b238aba 0x2c8e2b28b22982b))) (q (q (w 0x321e25a84691769 0x2fba647c3d50581 0x10b25f7c08915be 0xb741604c9d8902) (w 0x112c4ed852e993f 0x10a43458b1893b7 0x2bc0548a849943 0x313629d8c4c9947)) (q (w 0x2e545c0863f0d91 0x27864f084ba9703 0x12ea5cacc2d0859 0x112451b89db0f5e) (w 0x30b60f8884e8f5f 0x11243d781070a5d 0x7ec61647af97d2 0x30ca0fdc0890246)))))) (q (q (q (q (q (w 0x314a616c42d0c7a 0x12e2619c429087a 0x12143188ca580de 0x14bc2d18812994f) (w 0x1c322d1c5330a8a 0x276c542470d8902 0x26cc2d44ca9994e 0x32ae214859c9367)) (q (w 0x32b618c831d0dc1 0x18d2657c13d03e1 0x13942164cb1887a 0x113421f8a850c6a) (w 0x10b42408c629967 0x16fc5b78c6502d2 0x12042738b2e996b 0xf4c3168c070cea))) (q (q (w 0x1b2459e83f107ea 0x12ea597c6810f86 0x10f42978b3d83f6 0x84c59781690aa6) (w 0x228420188a3109e 0x4a445388ab0d76 0x4f41098b76965f 0x100c451889f109e)) (q (w 0x2dde35d88a107fe 0x2cbc65bc8a91156 0x1e6c3c889df1496 0x1aac5988b80965f) (w 0x16a45cc88131646 0x1a0409488a7165e 0x22b460988b90fca 0x2cbe2018b649647)))) (q (q (q (w 0x2a425b2c4971601 0x11bc6544b81965e 0x31b44d589d909ce 0x1f94636c4490b7e) (w 0x304c59186911953 0x2dda65cc129114e 0x1e6c3c889df1496 0x12043144b779152)) (q (w 0x278421f8cb302d2 0x16fc5bb85a9194e 0x22ac5fa8129114e 0x2dde60988ad1972) (w 0x1aec34d8b371141 0x2d8a59bc7931342 0x2cdc2d48b63965e 0x22ac45a88b10bd2))) (q (q (w 0x32e635c88b2966f 0x22b45918b77166d 0x2cde04484b89647 0x12e25bbc46b0969) (w 0x328c5428cbb890a 0x139c0ab852c997b 0x276c65e87f0997f 0x32c42954cc189a6)) (q (w 0x12ec2208cbc9963 0x140c3e14cc39946 0x32d45a4816917fa 0x331634086010b7e) (w 0x18fc3108c43180d 0x22ac35d88a117b2 0x2c64213846b096a 0x4a44538cc51942))))) (q (q (q (q (w 0x304c34086a71662 0x1f9445c8b230a66 0x1a446548a929887 0x12e2654c129114e) (w 0x328c2168cc58902 0x89464b4cc39986 0x228c66187f112ee 0x32c427084e71982)) (q (w 0x10da4bbc129114e 0x1f92015c5d50056 0x2a4c65488b112ee 0x2c8c2998c430d22) (w 0x25de60988ad116a 0x17ec51b84990ca9 0x310e24084b49647 0x5a431689db0fb1))) (q (q (w 0x2f3a3ecccb109ce 0x1a145eb4bcf884e 0x1f625ebc6a70d5a 0x2f5c5428607090a) (w 0x1f6665884e713b6 0x2e6432c875d0d91 0x155c2a488130c82 0x2c84216475d8a66)) (q (w 0x1e6a5ebc6370f76 0x31344518c979336 0xc2440983931732 0x181c54685650d52) (w 0x313614f865a9733 0x170460385fb0d52 0x19d4338864306ca 0x14242808b210d96)))) (q (q (q (w 0x14cc61e8bd7085a 0x1d744548b990d02 0x1f643f2475d8d02 0x1f9609488a70fb3) (w 0x122456685030c69 0x30f45da842d182e 0x181c29387e50d02 0x229c3ae86810d4e)) (q (w 0xb7c36447e58252 0x301c5ccc6430cb2 0x22a429d8813076e 0x1aac59887e50fb2) (w 0x22b445c86810eba 0x4a445389771826 0x2a1401a85e48ebb 0x28dc5f884ba8fb3))) (q (q (w 0x10ac2b347e58892 0x10f45f94a85884e 0x12ea5f8c427176b 0x10b465984e50fb2) (w 0x18d42df870d194e 0x6a409e87968fb3 0x2240f781f11156 0x190458d47978976)) (q (w 0x10b44558adf17de 0x7ec29884e109ce 0x168c2d4879b13be 0x229c25d84b500e2) (w 0x31942164adf8252 0x184c0b486410b82 0x4a44538adf0892 0x1f6430941698d22))))))) (q (q (q (q (q (q (w 0x277c65b47d98c6e 0x16a43c88a4b0f36 0x5a634881691526 0x2cbc45087d91971) (w 0x4a4453869102d2 0x14bc5eb8bf282d3 0x16a43cd89df03f6 0x12ec25a80710b46)) (q (w 0x229c0b48427087a 0x1e5c44841fb8252 0x228c09488a7158e 0x1e5e1ff8a908b47) (w 0x277c21385a317e5 0x2a4c0b485a90f36 0x229c0fd88a90d22 0x1e5c55a45a38252))) (q (q (w 0x196c4598309082e 0x228c2d1846b1426 0x2a4c2d4879b0eaa 0x7ee0b4869103f6) (w 0x11ac5098b811165 0x1d740b481fb13c2 0x22b409488a712ee 0x125c58841699826)) (q (w 0x168e21287ce83f7 0x16b23aecb290b59 0x10bc25d47978a72 0x9ec22685e28fb3) (w 0x22ce28084ea9123 0x1124297810717d1 0x32f46518a9a92ef 0x18ac24282c093c3)))) (q (q (q (w 0x18dc63e8c410c52 0x16842a184949523 0x177c23789d8958f 0x180c1dc86ac95bf) (w 0x1ee621f87b89637 0x31b2015c02b0ba5 0x4f459f4b2f996a 0xffc201889f109e)) (q (w 0x15bc2ba86bb1142 0x2a4459788a91703 0x5a409488a70b7e 0x2cbe60988ad1156) (w 0x18d421e8b3d1665 0x2a443348acc967b 0x27843f884d3116a 0x277c2bf8b3d09ce))) (q (q (w 0x22d44dc8b710fbe 0x1a0431986371172 0x22a45cb8c410cf6 0x229c35d8b811142) (w 0x304c0b488ad0252 0x182c50947f19162 0x1b343348c890c6a 0x15fc5488637159a)) (q (w 0x1fc231ac5851062 0x184a3f8c8ab165e 0x2fc421686410f86 0x2fd2548c5c118ca) (w 0x32423f8c8ab0fe2 0x2a4a597c6811662 0x22ac2998b2f0f5e 0x22b43f881691826))))) (q (q (q (q (w 0xaa3d7c129114e 0x2b1c12e87bf12f6 0x1adc2f485430a72 0x304c32f8129116a) (w 0x298438c87171162 0x160445788a50a86 0x2b1e0b488ad0b06 0x1ebc56386351521)) (q (w 0x229c59788b91526 0x22ac609857f0252 0x1fc429988ad02d2 0x18d6594865082d3) (w 0x12ea3d7c4d3164e 0x26b462f47f18882 0x136e26d851a9523 0x22ac4568b6302d1))) (q (q (w 0x10f4273852a82d3 0x10f44ed8984915b 0x225621e88ad112a 0x2fca549ca3b1859) (w 0x1eec5f94ac788d2 0x22e2597c42708d2 0x1584409855f1742 0x7cc5a34b3d8f7a)) (q (w 0x227c098851d0af2 0x292c35d88a107fe 0x1a6c3ef87d513be 0x26ac45885e9167a) (w 0x229c25d8bf30112 0x22d421388ab0252 0x22e4234846f0a66 0x204c2af854d1152)))) (q (q (q (w 0x5a460987bd0ac2 0x22b44f088949027 0x12d431086c8912b 0x2cc45fe846b1612) (w 0x225434086ab0d4e 0x3ac399833a9163 0xc741f38cc30db2 0x105c20982cf12e6)) (q (w 0x25f4518874b06fa 0x213c59c813d0e12 0x21b445784031146 0x22e455a88a1190a) (w 0x22841ff889f1162 0x22ac44a88a90d76 0x22d460987bd0cbe 0x165c41885b903fe))) (q (q (w 0x229c64288130b62 0x22ac5fa81690252 0x6cc33583dc9027 0x3c45086c90c56) (w 0x261435d82df05b2 0x36c24281f9065a 0x11ac32c84b50976 0x22ac50986370c16)) (q (w 0x2cbc2d885970b72 0x229c60987bd1026 0x22ac5fa81690252 0x16dc2af8a3a8253) (w 0x4ac5a541698b72 0x204e34486c88f7b 0x1952418c74306fd 0x1952436c42d093a)))))) (q (q (q (q (q (w 0x225632086c70d3e 0x2762450c5bb0ba9 0x297434b48a38b7e 0xe40838244914f) (w 0x22c6225852e915f 0x22e636c87210561 0x276645d86bb1189 0xb4424984f906b5)) (q (w 0xb460e281c3051e 0x234a1adc5510a5d 0x2fac29744938756 0x16fc31849e194da) (w 0x233435b88c4956b 0x15141d58c6a9613 0x2d1e39482f2967b 0x2d8e0d081a50dbd))) (q (q (w 0x2dc60d181a70db9 0x16462ca85910859 0x2e06185830f049d 0x21ca4cbc481132d) (w 0x2e5e0088017002a 0x2e8628585010ce1 0x14042744beb8b7e 0x2fd61b286ca97df)) (q (w 0x178253dc12d14f5 0x2e8c33f4c0784de 0x29be53784ac9747 0x77a2d1c5a317f1) (w 0x300a609c3f7035e 0x175a601c3150bd2 0x7924e4c69b1392 0x14a60bc1e101fa)))) (q (q (q (w 0x14e07482a908e6 0x30b616f82e30d99 0x19ca141c29d0505 0x196261ec3410d0a) (w 0x6740f74c4185be 0xd5c3e7867e98bf 0x12ac246864a98d7 0x1efc3d587750982)) (q (w 0x155c411448d92f6 0x12da52ec39b14ba 0x12ea636c44b015e 0xd3263ec44b015e) (w 0x22bc2974c8586d2 0x97c5584c898a56 0x32462ef85e50bce 0x19623d4c7a90bb1))) (q (q (w 0x1cc417a4ca38642 0x290e52184168e63 0x922459c8b30a5d 0xda41a54ca9820a) (w 0x1a5a658c6790ce2 0xb2c5534cb39342 0x290e1cd8a42996b 0x177c2f2829d04f9)) (q (w 0x32de11188208bbf 0x32e61f282190829 0x177a52eca5d118d 0x327c3144cbd8886) (w 0x11bc2f14c9f8c62 0x207c0aa88109983 0x331e22485e49987 0x177a664c4430859))))) (q (q (q (q (w 0x12742ce4ccb8892 0x1b62666c6cb0d92 0xc545f64ccf8e42 0x334622484ba97db) (w 0xbc2669c5230975 0x171c55347298e52 0x280c2f145c7883e 0x11bc235852e99ab)) (q (w 0x1d2c0db837a99af 0x336e04982f499b3 0x1aac598836b0775 0x14b401b8aee99bb) (w 0xdc2f24aef8a62 0x110c2974cdf806a 0x338e133894899c3 0x323414c850b0d51))) (q (q (w 0x2a62672c5e106ba 0x10fc6604ce78172 0x33a621f8a3a9983 0x1952675c46908a9) (w 0x15245fe4ced8c0e 0x18bc1eb834a99df 0x1b1c364849706ca 0x19c40868cef0c7a)) (q (w 0x18be5d086810ce6 0x1f9c31f83f50d91 0x1aac5988a0f06c6 0x19cc338810d0c5e) (w 0x1264318462f8d02 0x13343be4cef8c56 0x33c646c87f510a6 0x33ce04980a10fdd)))) (q (q (q (w 0x33cc42c808f0ff5 0x33de21984ae99eb 0x231a67cc4cd0ca1 0x29bc2d64ce399c6) (w 0xc545414a6f8992 0x33f62198a7a99f7 0x290a67fc13d0a39 0x1fda680c31504ce)) (q (w 0x340e47a88550422 0x340a682c12b1505 0x341e0ff80e913fe 0x12b2684c13d1695) (w 0xc544774d0b8992 0x3436325864d0992 0x2f8c371c6e30ee1 0x28442a4be38866))) (q (q (w 0x443cc4d0f91de 0x4443b4d11802a 0x27843c84d13802a 0x344e00b8d1293c3) (w 0x5c00880150e91 0x1b24287868e9a2b 0x5400b887a9a2f 0x26cc34c4d198022)) (q (w 0xd8c1c283bc9a37 0x2d3c2284d1d8532 0x34862df85e49a3f 0x348e47c843311e1) (w 0x3082692c5bf0bc1 0x345e1fa863f1a2e 0x13a2693c97b0ba9 0x2b643474d298a06)))))))) (q (q (q (q (q (q (q (w 0x34ae025818a95b3 0x328a64acc950d8d 0x18fc3154ca38c86 0x132c26989229a5b) (w 0x34c631d86589a5f 0x34ce4a285451041 0x34d611084d31369 0x34de46f85851069)) (q (w 0x195a69cca6d0959 0x16542db4d3b8c6e 0x34fe2738af09a7b 0x1b22271c4e30859) (w 0x10cc4604d418d02 0x11f423c87789a87 0x1b2c24e86449a8b 0x2dd40af4d478d92))) (q (q (w 0x29c3a44d498a5a 0x11bc5e940a7815a 0x10a5e9c6a90d56 0x1d22010c4670042) (w 0x16aa233c0a9015e 0x2cac2d84d4b8992 0x17a43264d4d9742 0x17826a8c3151a9f)) (q (w 0x34526a9c60b1516 0x170a6aac3290656 0x1acc42e4d578cd6 0x2d642164d5990d2) (w 0x18dc6188acc9ab7 0x357635b88649863 0x357e34683f10d91 0x19726aecd5d10b9)))) (q (q (q (w 0x1824626465d853e 0x35861fb8236989b 0x266a6b1c6370d91 0x3c2294d658612) (w 0x1b2a275c4eb18a6 0x15245f74c5387f2 0x16fc5e4862e9acf 0xa9c23786149793)) (q (w 0x11a44d546a58d4a 0x18f46314d6988de 0x2ebc4e04d6b8902 0x21743a484850c62) (w 0x27062df8b5909ca 0x95c159861506b9 0x10b44e08b8e8567 0x16fc226843f1ad6))) (q (q (w 0xf5c4db86cc9383 0x2e3e31289c11386 0x2ebe228800f09d1 0x35ae22784e70e91) (w 0x2d646b58c59175d 0x189403b8b8f0cf2 0xbd25c7c9c10b7e 0x33cc4b984b1145e)) (q (w 0x11dc55e806b01c6 0xa5c137884f090e 0x18dc31f88671a2a 0x1e94338867906d2) (w 0x110c2368b4f04be 0x270442c842f0852 0x16fc5c78cef0c56 0x3463284508f4b))))) (q (q (q (q (w 0x33bc3d2842d090e 0x1e964e085bf171e 0x318c5dd85bf18c9 0x13042d14a2f8f4a) (w 0x2a3c3ea864b098a 0x14fc28d87811496 0x135c283818f101e 0x219c30a8671054e)) (q (w 0x13b45f586370d0e 0x179c018803b1776 0x28bc42d8bd508a2 0x16fc32f886110ae) (w 0x21ac4e08859085e 0x11463d28c630c66 0xbc467a830901c5 0x196c43344c585ee))) (q (q (w 0x1fbc67984af099a 0xcf4633486181c6 0xa5c68a835d145f 0x1314397877510c2) (w 0x2af415e8069109e 0x318c16e8859085e 0x11ac3d28631055a 0x2d3c12f89c108da)) (q (w 0x2272262c5bf08a2 0x4040c7880f0a7e 0xd2433c84d7115e 0x9cc1378851193e) (w 0xb743448d150532 0x19ec2df863118c6 0x216c262874917fa 0x110c223846d169e)))) (q (q (q (w 0x1e94228842908d2 0x29a2137c5bf10d6 0x2f2c68a863f1422 0x1a043178673067a) (w 0x10b2137c26f0b7e 0x3452223c6390bfa 0xaf415c85df145e 0x16fc2f2829d001a)) (q (w 0xb0215cc26f1356 0x4341a0874904f2 0x96c34486710ce6 0xae413785bf0bca) (w 0xaf62bf86cc8573 0xae468a82b71385 0x26ac2df85e5053a 0xd044e142b984de))) (q (q (w 0x18fc68a86890ce6 0x9bc4d585e5053a 0x9be2df82b90c56 0x205a15cc38f0a5d) (w 0x20521c7c8eb0a7e 0x208a228c8d30a7e 0x2542262c5390a7e 0x1316262882d0a76)) (q (w 0x24dc4958545103d 0x11ac5d844c5898a 0x14ec4a747a58a56 0x1284042484f9056) (w 0x77c0f286cd00ce 0x21650b85b880cf 0x3262137c26f10d1 0x101c42948618402)))))) (q (q (q (q (q (w 0x89442f489d87fe 0x285a457c9ff0fde 0x18f436649c19a7a 0x233c26488c093ff) (w 0x2f2e58285b8971f 0x23025eac1190325 0x13242d64c598142 0x2ea41db8bd49933)) (q (w 0x109c215856899e7 0x22be4578d029a2b 0x119a010c28d0041 0x5c3f3428d8162) (w 0x198e3318c6a88cf 0x345a2e3c2430b8d 0x79c68347e784b6 0x30400680c298d7))) (q (q (w 0x30e2a98c328183 0x2cf254bc427152d 0xb743224b3d8446 0x30d60198c348c8b) (w 0xa0a605c00d1815 0x175a141c03d0bba 0x2d3c30a45dd8866 0x1dc1604d038bc2)) (q (w 0xb02683c62b0c52 0x29a4631807705b2 0x17de3d985f69a2f 0x1aa23bcc4310ef1) (w 0x133448d437186e2 0x17a44b747b39002 0x5c3cf4d3d92c2 0x17923cfc011002a)))) (q (q (q (w 0x11ec5874d1f9a3e 0x26cc34d4b0f88ee 0x35ae25080869367 0x35b63218ad918e1) (w 0x4400a80170495 0x35c600b82449adf 0x35ce40484cd1249 0x230a3a3c7150e8d)) (q (w 0x2ddc3084d7588a2 0x35de2f4869696ef 0x35e60cc81970dbd 0x1b226bdc7830a41) (w 0x11a45804ad995b2 0x14826bec52d0a62 0xc5c3f74d7f8866 0x360e2f485d49b03))) (q (q (w 0x2ac26c2c43310b1 0x361e1d0853f0262 0x36261d783b31add 0x17ec6468ce51619) (w 0x33961dd86aa991b 0x330e28b81591985 0x4400a80171021 0x5400880189b17)) (q (w 0x441234d8d802e 0x4443f4d8f802e 0x230243fc017002a 0xbd26c8c91f04ce) (w 0x66c41e4987930e 0x27f60f789fd1b27 0x364a6cac6810d51 0x2c445ba4d938352))))) (q (q (q (q (w 0x2dd604989249623 0x365e09e812b103d 0x222a58ac2671629 0x366600a80170022) (w 0x366e10d82170fd5 0x67e0cf81a9105d 0x230a6cec19d1069 0x367e6cb8815025a)) (q (w 0x2a1a688c0171a21 0x1b9c62f4da184ce 0x234c13389628dcf 0x352c05089bc9b47) (w 0x369605084b0937b 0x4f41bf4da78866 0xc545648d509b53 0x1a5c33085d49b57))) (q (q (w 0x175433d8b1c8cc3 0x28c457d8697140a 0x1adc49c4b1d9342 0x2b2467c4dad9296) (w 0x34b615b8d2c9593 0x10526d7c4331755 0x82c2094db1862a 0xcdc1c04db38736)) (q (w 0x51c0a88246866f 0xedc1d7815e9b6b 0x246a6dbc013001a 0x2845434db98142) (w 0x36f63198a689b77 0x2a0a67dc20519f5 0x1f426dfc313011e 0x25cc47e47398e72)))) (q (q (q (w 0xa7c197497395ca 0xe6c5688bec95cb 0x3706082852c95a3 0x287a6e1c50b0ad5) (w 0x96c1e14dc58456 0x371e35d89288787 0x216a6e4c08f03dd 0x1d546284dcb811e)) (q (w 0x373e35989289b9b 0x24d2504ca090d2d 0x32b43e84dcf9b9e 0xac26e8c67f195b) (w 0x374e17882f500ba 0x236a5c3c543170d 0xe5c3704dc79b8e 0x6bc5124dd5873e))) (q (q (w 0x37665a7842c9baf 0x2a626edc3b11add 0x295420b4ddd815e 0x378666f8d1e9bbf) (w 0x12e20d2c1a50da1 0x12043164de38c4a 0x2126f3c6391bcb 0x1ff441d808597fe)) (q (w 0x84c10782051256 0x37a6105881f03fe 0x33e26f5cc5d0c25 0x2d642744cf9863e) (w 0x4e43684ded8cf2 0x37c632186589bdf 0x193c2d586330579 0x1d443a98a8f1452))))))) (q (q (q (q (q (q (w 0x2aa633d8aa8857b 0x37ce4be83cf03d9 0x7b438483c714a1 0x25f43a58db294a3) (w 0x37ce6f9837c9beb 0x196a6fbcba90d59 0x142c3654df98c0e 0x37f634086ca9bf7)) (q (w 0x32326ffc4c91369 0x32362df89ab0e1a 0x17542ec845d0bf1 0x17e624e842c88bb) (w 0x692700c659151a 0x4cc6f741a18342 0x37be2a185a6834b 0x2c2a66dc26719b5))) (q (q (w 0x16562db85b90b2a 0x18ba701c6410859 0x24c449a8e058b7e 0x35441998a049c0f) (w 0xc2417a433384ce 0x26c04a86dc9c13 0x383634386ca9c17 0x3762707c6370cb1)) (q (w 0x216a708c5bf0d0e 0x14247004e139b3e 0x38564f782f29c03 0x18b268fc5bf1a3d) (w 0x220a70bc2d905c6 0x1b2270cc32b0652 0x305270dc36f06d6 0x305638d8d9508de)))) (q (q (q (w 0x36546fe846f1891 0x16fc5174e1d8e36 0x384631e8e109c3f 0x1a5c34d84f70cfd) (w 0x388e2fe865a9c43 0x16da712c60b0859 0xeb45ea4e27846a 0xc4c04982f29c53)) (q (w 0x38b61ce84129c57 0xcea717c39d1065 0xc4c56048999132 0x293e5278da89583) (w 0x6aa718c5ff0cb5 0x2a0a0d5c6d70e02 0x27bc17b47018142 0x23c5434e3383e2))) (q (q (w 0x25fe4bf81ee9c6b 0x107620c841d0a41 0x226271bc0f70355 0x105a120c24101ee) (w 0x22661cc831b8636 0x2dae09e8b6b0fb5 0xfb271cc5331649 0x15bc59f43ed8e8e)) (q (w 0x38ee0478a1c8e8f 0x18ba71ec4331571 0x2ea43554e3f8cde 0x38ee1898e3a9c83) (w 0x201a721c5390b51 0x34be69787fb0992 0x2512722c09b16e1 0x4c45694e478a72))))) (q (q (q (q (w 0x11bc2b44e498736 0x392e35586a90a12 0x2b42726c0810859 0x31644284e4f8262) (w 0x2acc249881498b3 0x2acc57488188927 0x367c098880e9567 0x2840f84ae98a2e)) (q (w 0x3232729c12d1ca3 0x546c74c8d8bf6 0x1a341db86aa9b1f 0x24fc35889429cab) (w 0x396635988fe9caf 0x25aa6f2c63d1bc9 0x16145a04e5b862a 0x1adc4b34b419672))) (q (q (w 0x32743144e5d8d66 0x398618a8b249cbf 0x397a731c63d0c59 0x397472b4e5f9776) (w 0xfd41f88d989caf 0x39960d28a609cbb 0x1b943264e67812a 0x39ae35b89309cd3)) (q (w 0x39b6194832b08cd 0x210a72cce5911e5 0x1adc4a54e6f8d6e 0x39ce3588d109ce3) (w 0x1acc4924e759b1a 0x350472b4e779232 0x246435b89209cf3 0x39ee35b88fa9243)))) (q (q (q (w 0x24c5574e7d91e6 0xe743f94e7f8626 0x104c1898e819016 0x2fec3854e83882a) (w 0x132415e89e897f7 0xc545db4e85862a 0x23bc04987f6976f 0x1e6435880189d0f)) (q (w 0x2edc5948d4a8d63 0x352c5948b7c9d13 0x132431a8d4a9653 0x2502745c3150c6b) (w 0x27a2746c845033a 0x2e4a515cd4b1456 0xa2c1f64b938eee 0xfb2747c3590596))) (q (q (w 0x15ec2564e918596 0x1e444ef8a6d03de 0x27da749c5ab0f36 0x25924fbcb9313be) (w 0x1d7a74ac9410d6e 0x20f274bc58b0b12 0xf9c2094e999cde 0x241c35b890e9d37)) (q (w 0x1d7c1f386e09d3b 0x277c62f4e9f8826 0x27c64f889389d43 0x175a751c6bb0ffd) (w 0x3e42de4ea5930e 0x235435d88f29d4f 0x17342e486949d53 0x3ab614b86569d57)))))) (q (q (q (q (q (w 0x3abe494813d1189 0xa4e36882930db1 0x1d1a520ca411b51 0x20407047478aea) (w 0x290420b4eb19752 0xe647484eb38426 0x1d1c2d44eb5872a 0x25471b470f8e1e)) (q (w 0x161442347478136 0x375e0d88dd69c6f 0x6ca75bc07f03c1 0x119a75cc00d001e) (w 0x1aec43b4ebb86d2 0x22ea75fc8871d7b 0x2040ee4ec18352 0x3ade1fd8eb69d87))) (q (q (w 0x77a762c1190311 0x10ea763c11907f2 0xec46404ec988b2 0x50637b81408763) (w 0x1bde31f83fb1a81 0x38c2640c74b18c1 0x6bc4454ecb8656 0x1cf41c04ecd8362)) (q (w 0x3b3e03e80e08e7b 0x1fb2768c1231439 0x1b2a769c21d044a 0x37ba76ac6c9093a) (w 0x99c2ee4def8986 0xe7429c869a8bbb 0x39ae73589289daf 0x21221f7c3ef1105)))) (q (q (q (w 0xe744934e2f9c5e 0xe743cf4ed99182 0x299c358479f972e 0x119c00a8011002e) (w 0x2b3453e46b19ade 0x1aa276dca3f0cf6 0x344a76ec3b90c06 0x1e7276fc3fb07f2)) (q (w 0x3b8600a8011002e 0x274a771c21d1071 0x3b9649d8885120e 0x224c4ab891113a5) (w 0x22862f388a093a7 0x642773c2e301bd 0x288441b4ee98536 0x35ee6bd87409443))) (q (q (w 0x147a775c3f508cd 0x2fe23bcc51d0ef2 0x81c41b4bf98bde 0x3bbe16c8d8e9ddb) (w 0x6743b94ef18546 0x35dc475477388f6 0x317a779c8e311ce 0x214a77ac5851466)) (q (w 0x251277bc8650d72 0x24f277cc9690d6e 0x219a77dc95d0d6e 0x277c17a81ef1b02) (w 0x119c6f64d818dd2 0x236405088529dfb 0x3c062648ef49dff 0x1b2a5a0c2071681))))) (q (q (q (q (w 0x88c47e4f039c96 0x1aec4744f059052 0x83440c48e98d66 0x1ad44a14f078426) (w 0x203a784c8e911ba 0x205a785c2130446 0x20aa786c8210d76 0x1c3a787c8210d66)) (q (w 0x3bf2387c12d0a76 0x221a77ec0171ade 0x3c4600b80150022 0x257a4ddc4c91375) (w 0x15144934f138866 0x2847804f15903a 0x3c5e2a288ea9e03 0x3c6646a86b911f5))) (q (q (w 0x366c40682210fd9 0x2ad416e8c629b37 0x3c5e78b88169e37 0x1ffa78ec0a118bd) (w 0x211278fc9190126 0x299a790c829042e 0x18342b44f2388ce 0x2e866ca871b1742)) (q (w 0x33f2792c6371a0d 0x18241554cfd8142 0x3ca6215856c9e4f 0x3cae49284cb1011) (w 0x34e2537c0a114dd 0x18c269cc7910996 0x446b84f2d857e 0x6a448c4d71802a)))) (q (q (q (w 0x7c40f680a11dfe 0x236435d89189e5f 0x251478088489e63 0x15b2780c92712da) (w 0x15b6296853108d2 0x23725e9c68117a5 0x12645f94d379a6e 0x3cce2248a370cb2)) (q (w 0x20d479ac19d11b9 0x1ebe18b87ae9e6f 0x3ce65ad89931079 0x24ca505ca0b05e5) (w 0x20f279dc8290a76 0x24c4934f3d8d76 0x2dd44044f3f9016 0x35ae1738d6a96eb))) (q (q (w 0x330a4b9c2eb12e5 0xddc5744cc3829a 0x3b7e1fb8ede95d3 0x17da5e8c58f17a1) (w 0x96c6b645f78b92 0x21611780849adb 0x36fa71dc20f1c75 0x80c3b94dbf841e)) (q (w 0x168e75585a28ee7 0x3bd25e8c68717a1 0x132c2564207840e 0x30d401b88b29deb) (w 0x3d066a789409167 0x218a7a1c2dd1b1d 0x3a8c3fa4d859b0a 0x16e45ee856a9d47)))))))))) (q (q (q (q (q (w 0x3d161018c5e97bb 0x2c7c2dc8ac717b9 0x2c7e0838678958f 0x209a20ec41d1209) (w 0x26e25eec9310a7e 0x237a7a3cd4f1352 0x209246dc8db0a72 0x237a7a4c92f0a7e)) (q (w 0x12e24d9c8eb1366 0x251217dc62d05f6 0x1c145f34f419e82 0x1ad635a88e68e0b) (w 0x25b449985391299 0x3d3646d88ea9e97 0x2f0a108c211164d 0xeac6014f4f885e))) (q (q (w 0x3c1c78588549ea3 0x38c03e82389ea7 0xa6c1404f5581ce 0x88611087f69eaf) (w 0x3d6646a8223102d 0x48c0a9851f1b8d 0x3d760548cba9eb7 0x284349897d03e1)) (q (w 0x1a4a7afc3150992 0x132405084af14da 0x1ca639484149ec3 0x300c7b1c3ab1e19) (w 0x3c5c35d8d329ecb 0x4a475489cf1eca 0x3d7453e4f6787fe 0x3d7c7988f699d46)))) (q (q (q (w 0x273c2f487af1386 0x54c6e38ea90a72 0x4a40918f670296 0x1d74328414b87fe) (w 0x13247ae8f308ebb 0x1ebc7518a7d0eba 0x3a8a7afc5e9062a 0x3d9e53e84d31eba)) (q (w 0x2f0c2dd8bbb0c51 0x10f47b3869312f6 0x1a4e53e842f090a 0x13843498f611e61) (w 0x14bc2178f091386 0x14cc29c8dc70a5a 0x3aa44e783151ebe 0xffc0a584070252))) (q (q (w 0x84c20389c28297 0x20625ddcea90d27 0x2eec0a542218442 0xffc754414b87fe) (w 0x1ba470582f49777 0x2c941f4879b049e 0x167c69b88350b52 0x3d7e43a88d711c2)) (q (w 0x3d8608b822f0311 0x1ca42c482af1dc9 0x1aec41e83e518f2 0x97c7ab8f611ebe) (w 0x3ac1a381450722 0x3c247518f0d1d7e 0x133c26881291386 0xe4c1d583a9074a))))) (w 0xc5460187af0eba 0xabe09484070bd2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,1053922586415644778),(16,1188999232510689289),(21,886463599420017561080559157320),(40,954875282531164297),(41,8596975459854200217740),(51,66497856829283426775498896),(57,1090000867430719627),(66,123705595469969),(83,6457072074813548388382),(94,113813010899103),(96,927837191354318991),(97,1121529362552316105),(148,1425454),(151,1040450275608092807),(160,118477903405421912725274630),(165,614087779472468491264548806753),(180,16711950496),(207,711654509138894875),(208,117570471193471488694116358),(210,117570471175457090184601610),(213,1825580289944514897476308764278790),(218,102265185861787),(219,3383607),(245,240188175866838093827227697166),(253,121510196502728),(259,3579078221848289452046),(264,12987016787981636984849),(272,684626314707599393),(288,282270278373146871828672757766),(290,91819019944070),(291,94018043199622),(292,98416089710726),(293,124804368777350),(295,14905419600110310195234),(296,92918531571846),(297,95117554827398),(298,99515601338502),(302,194621209395299),(309,454634856505781752285016908601761049657410),(310,10847144907794660253702),(311,1058472916629209118),(318,819750800968704134),(319,1035929631336022183),(320,1035923583082487942),(321,128106460790951),(322,1035927981531652230),(326,932325396946477086),(329,16616688727486171559200521059907477510),(343,21011160255050798891469739276156266994467890274336),(344,10994736881380184383498),(345,5030631863957386563715866889134251),(348,972895730301067431),(350,97023233508805795637493792),(352,837765199746654346),(353,1053937981860438154),(354,1053944578930204810),(360,212523165492200682788326650029407069528578917757329434),(361,972895730502123655),(381,8707921662516351344815),(392,13577348635934796931113),(397,11806208971938969419793),(408,131953275027600),(409,299615645646426766220475121711),(411,11437247068317056942099),(413,11289920815357093109778),(421,837769598330101906),(422,1089971177462849682),(429,1013428126947156118),(430,8560329705972183711912),(440,1121523863249158325),(455,9150422813659485626426),(472,65288746528717261354746001),(479,136351858475160),(480,11806208971939372072977),(481,136351858401432),(502,247606446115881701997610811420),(503,64684505060910222651138134),(526,188030850195478),(529,29319845686869884500394006),(530,14942313105852063088706),(539,12027664488512367419398),(540,12027736546106405347334),(541,12027736550504451858438),(547,8892398125847945208020),(552,9150404799260976144438),(558,891425031574052344718489354278),(563,98968060395688),(575,12175328519691929477130),(582,13245271208861257801798),(585,1116992773347090489),(586,500915750973232424705161973518060919259202),(595,134156593627341),(610,1117015867252736089),(618,2028478670243140771177216585777168),(621,12618090910408166268998),(623,12470512453668838203410),(625,968389932053233811),(629,599232500218713724553526886600),(659,1121530463808970968),(676,136903762043084),(694,74961665925842512922214550),(710,247616118703174372530829410332),(712,123709890822301),(714,136904298463389),(721,7626485626920758319577906935300162),(734,4316799350066922192914),(736,15705358563),(737,16242229475),(738,16242262243),(739,29922832695026112912244742),(750,108202698242195238399959087),(751,8523413684433464967302),(761,3023207),(762,2271889873848535090615370251567138),(763,297137347494716228791800496162),(764,130306960687304),(777,1117025214578606280),(791,1121529913650462902),(794,34155991763780352463994912),(802,1080994218401956011),(814,1085497268139139241),(816,931039112868091513011654033446),(817,222109201236019),(830,13872496542212319518776),(831,1675403390463148084),(841,837770142514946081),(850,131957033476281),(856,1121524962156708008),(858,131953878524016),(862,1837531327244222522),(872,14351864145614343323654),(873,113809588076679),(874,14499438098204019736582),(875,14647012050793696149510),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,1508763056686546982),(882,3023169),(883,225319595993939682890541670414),(884,3547439),(886,3318025),(888,3481873),(889,3514641),(890,3318037),(891,1121529913650028701),(893,3449113),(894,3514649),(895,3547417),(896,195614173317910356036405157910),(897,3416349),(898,13614052928362477994001),(902,1085496717980852429),(903,3579078225696647274521),(904,14499591230488700059682),(905,14647165183078376472610),(906,14794739135668052885538),(907,3187043),(908,3187015),(909,136905506881720),(911,534854176828936409132123234440),(912,3186987),(913,3219755),(916,19647258394225192691089440),(918,3481903),(920,34155991687194967395319822),(921,3186995),(924,3055923),(925,36574286156372784414244886),(926,16624574905800796888285198),(929,3547447),(931,14955153735230604675867090717352615951),(932,711649014735487006),(938,3547457),(939,3252579),(940,73450951463253438006657212),(941,827043686533867342118183862342),(942,34155991763778153507848224),(943,15052993570294320398402),(944,3252585),(946,3318087),(948,3187019),(951,1115169303443433507736411460740919381498912774),(953,34156102417216046910119953),(954,3514703),(956,465523393786755840861655188370248951742470),(958,24181431293125797785845777),(959,3449175),(961,3514711),(963,3383643),(964,3416411),(966,7564079388915934544008),(967,1035908187906162790),(971,12987052816778589241376),(972,1089951383434608754),(974,1080944184179867760),(975,74960116241692341310070841),(978,8597218685024632193230),(979,2941263),(980,1400676115538296870),(984,3579064710499651502097),(985,8265069165717538734161),(986,12618036865563303231567),(988,1121523315976560841),(989,132506923507913),(990,16926990841650492131713038),(993,136905507045596),(994,122408203798455938494070850),(1001,129757137559723),(1003,15101296729),(1004,13892698183),(1005,10551929453568162258970),(1008,1089998117913944265),(1009,571996610281023758743960379530),(1010,1053969320827805900),(1011,1117025764266959021),(1012,1062978719843991756),(1016,113812943519879),(1032,684627416971264024),(1033,133606502006965),(1048,1950089428668301334),(1062,132505983885488),(1063,8929233021562488823895),(1072,10551785325185745502233),(1078,1085495068377907400),(1079,136905372827879),(1081,819735405792378934),(1083,837749804301860922),(1085,80273610948672),(1087,927840490828922958),(1089,963869287847886934),(1091,80273610948698),(1093,1008886590141939808),(1094,1950094376806252576),(1096,1044962121035997319),(1098,1121528813132128461),(1100,11806208971389213605905),(1102,12281397278),(1104,1612416774937829414),(1105,74962367014719950362837190),(1107,931005871208383140415272714336),(1110,8966090515553747280019),(1111,123155906691105),(1112,972895730904776839),(1113,8929192488068478787719),(1116,2150183023526277184971203076702218),(1133,8265105217604838694970),(1140,16241868891),(1168,15705161806),(1208,1639370194860736556),(1209,131951059410991),(1210,1040450275608019079),(1211,1040450275608486035),(1212,11142049619144025038865),(1213,3383655),(1214,3383583),(1215,1445673074652561422),(1216,1445673074652561430),(1217,19647110820264355939172374),(1218,7637843854910089724038),(1219,1616818657659502606),(1220,9150621011627119288416),(1221,9150621011629736509529),(1222,69518842983037269615321177),(1223,2810177),(1224,9150666047626010296409),(1225,10551947470165694996502),(1226,6420237140058287759494),(1227,1058459725644292241),(1228,36574286156398625823326246),(1229,1950094376537817120),(1230,2941215),(1231,1292568830941724704),(1232,3449209),(1233,1445722007819452472),(1234,1445722008624889912),(1235,36574286156377732283760672),(1236,3088753),(1237,1094503917638443206),(1238,119311441690777),(1239,3383599),(1240,1697874653785276430),(1241,5030592235062102064729209459638304),(1242,299615645461932312132019552281),(1243,8966180598543021744334),(1244,13872496542763753201752),(1245,10588940058399395668000),(1246,279803768724178316658479456278),(1247,16644522104),(1248,1013429223908679833),(1249,12483543070),(1250,3088695),(1251,1896081971361808440),(1252,36573843430029008950460454),(1253,36574286196931022469922886),(1254,16107651184),(1255,15436562534),(1256,1589797059895279630),(1257,594245071879327059109264850984),(1258,36574286084320138245832736),(1259,3481959),(1260,12483739702),(1261,118761685901447),(1262,36574286156377732552261664),(1263,3547423),(1264,106695673542787255820214286),(1265,269902968788123804504984715298),(1266,11142297321521979711530),(1267,8966203116540420317386),(1268,11806425149669892284448),(1269,1080949679992873053),(1270,16643981371),(1271,2482463),(1272,15033909344),(1273,16107044923),(1274,15033172027),(1275,28110882973792946496987150),(1276,968386083359498375),(1277,1523819),(1278,10552240204141474078734),(1279,129207381893308),(1280,1094477525801844870),(1281,932354531118497878),(1282,11437526296992653131814),(1283,1085496717913694368),(1284,36574286196933771651383344),(1285,14508844018487257410519054),(1286,10551974489564368805902),(1287,837771247731761298),(1288,16375980203),(1289,16175161576),(1290,132506923385002),(1291,123709622419609),(1292,1121523864993988761),(1293,136905506832562),(1294,19647258394216945615552526),(1295,123708548317337),(1296,103908144267292),(1297,1121530463808848073),(1298,963850593868234838),(1299,55314591967526261657600136),(1300,3514721),(1301,279803768724178326555694850080),(1302,3481935),(1303,133605830877365),(1304,3449143),(1305,1292586425543950368),(1306,707150362641645626),(1307,127008023109834),(1308,15100805273),(1309,15101305032),(1310,1445681871819423758),(1311,36574286084320138514333728),(1312,11843201539279130247199),(1313,19647073926779507122053142),(1314,1292563883072208918),(1315,2810143),(1316,26599578080260235488083990),(1317,3383639),(1318,3088727),(1319,10588822942266880737311),(1320,151046518514938761147261861910),(1321,1891538234929102862),(1322,1117010367546572857),(1323,9150593984536427307062),(1324,2892119),(1325,3514655),(1326,67707852753721205614714937),(1327,1932097572630560800),(1328,14315123807345938333762),(1329,1589806406616612896),(1330,1062978718233223343),(1331,136905506963634),(1332,1094504467595583658),(1333,19647258394225192422604814),(1334,3383631),(1335,279803768576604378913216659487),(1336,118211393167502),(1337,16174915760),(1338,136905507012824),(1339,2744607),(1340,2941271),(1341,26599578080260235488075790),(1342,1917114),(1343,1090003616613032137),(1344,13208413754460270542886),(1345,19647110820264355939139598),(1346,1117015867454570701),(1347,14508844000472858901004302),(1348,118211795427475),(1349,16174620839),(1350,132505715417264),(1351,3481969),(1352,968386083359547545),(1353,9150675060877478756552),(1354,129206173802669),(1355,1090003616747077833),(1356,127007485706375),(1357,118211392684167),(1358,136351858475181),(1359,1035877396009836583),(1360,1035927975893524519),(1361,7969898772231695442056),(1362,2028448957264014187361744988487686),(1363,2028404384168011861222355525255174),(1364,1693488165703065656),(1365,6862832853051513225232),(1366,13872496542762679066649),(1367,19647258394225192691040270),(1368,36573843362457421347078166),(1369,136349642858551),(1370,1094503917571096746),(1371,13872496542762075086873),(1372,13208332681418425950255),(1373,15839232117),(1374,129207784038539),(1375,299601136617913825975664427040),(1376,96718529974000387191210001),(1377,13872496541113814548536),(1378,132506923581610),(1379,74962034905761082697318552),(1380,279805883864684250897179738129),(1381,11806907063417927303200),(1382,134156593750236),(1383,711635265403674654),(1384,279794095952431733781381193750),(1385,19647258430258388293386262),(1386,15839494325),(1387,132506990731465),(1388,1117025764334076084),(1389,1693488158186602552),(1390,1612416766616289350),(1391,9150666051479267909830),(1392,7416487435123968778406),(1393,1080959577744744497),(1394,1080965627274182828),(1395,3023191),(1396,711652309847171095),(1397,127007486189710),(1398,8302003222551797006486),(1399,8486470663288824971407),(1400,8486470663288824971398),(1401,972895730905194646),(1402,1013428127551529110),(1403,289712427268365160154757873716),(1404,1013428127551553686),(1405,3449191),(1406,1040449725315760270),(1407,118211594215559),(1408,121510599164104),(1409,118211393175753),(1410,123709622509772),(1411,851282596235452572),(1412,15704965174),(1413,136904298930380),(1414,119311240364231),(1415,8707628864760642625600),(1416,8154433776310325674119),(1417,13872496542762007986201),(1418,31435871654542306642878486),(1419,833265998635532440),(1420,9187577558973267247304),(1421,1121523315305160857),(1422,8539496118570289373311757392994342),(1423,1094498966211584147),(1424,15839469781),(1425,9187564043225576104141),(1426,29319845722916825407553568),(1427,12987016787981636993041),(1428,34156139369260889183739936),(1429,133605831188693),(1430,1121530462063894697),(1431,132505715466441),(1432,136905573990569),(1433,118211594494102),(1434,6715263390866586460175),(1435,13893189647),(1436,86441553801710807428620317),(1437,8154384215269987958920),(1438,4464548965583463874585),(1439,26599578134303431016529942),(1440,29319808829440772280672285),(1441,29319845722898681519357974),(1442,10551929440923711389721),(1443,1445681871819456526),(1444,1099011915513651410),(1445,16926990841650492131688462),(1446,1117025214175748296),(1447,127008761258150),(1448,136905372786864),(1449,29319698144468883111936022),(1450,931027632500050764523907579929),(1451,29319698112917294823981070),(1452,133605831123122),(1453,10551803340134145040406),(1454,1040449725517127830),(1455,7637843854910693818512),(1456,129207784562893),(1457,123615100291544634567647238),(1458,121510599155912),(1459,29319698112943136233275424),(1460,101250895091998261088796686),(1461,26296202859679909463449626),(1462,16926990841650492131721238),(1463,9187573052624927908041),(1464,122407096840658888262115334),(1465,1089975025887764626),(1466,8929151952371149299727),(1467,8855486620551492485288),(1468,26599578134303431016497166),(1469,29319698112917294823981078),(1470,13577312604388730871887),(1471,26599578080272879938953242),(1472,122105197422654854925770786),(1473,13893189703),(1474,1085494518957400233),(1475,12987052816778052313120),(1476,40546382714877364928629657437309501462),(1477,1035925232752582790),(1478,968390481808662663),(1479,8855364996965891448886),(1480,1950088878576943126),(1481,15938405764483546472462),(1482,9187559541275551695048),(1483,819754099772031030),(1484,16376537261),(1485,55616491349509745386070151),(1486,13893189767),(1487,11437373169657520209951),(1488,616567590146598210915469172888),(1489,289712427268365146958739079202),(1490,8670879545684550647964),(1491,871610736541923756916582121486),(1492,136903761952921),(1493,23879015370781403396653070),(1494,932356186828955787),(1495,7896161342680993431751),(1496,8486475169637500305608),(1497,69521389061617488005529800),(1498,1053960524197888201),(1499,111225344855148633803726895),(1500,1585386372356341792),(1501,1499200),(1502,36573843362462369485094944),(1503,136904298954967),(1504,132506923630797),(1505,13208413754460270772294),(1506,1085496717242679497),(1507,1121523315976634537),(1508,9187577560622870356153),(1509,123709488201888),(1510,1121529913046130869),(1511,1058472370632253645),(1512,8966198612391372693708),(1513,9187573055373639614631),(1514,65288783476248604570755208),(1515,132506923507916),(1516,75264598451603160558043323),(1517,133606502310101),(1518,8634040080387332194393),(1519,132506990280809),(1520,134156258123976),(1521,279805884750272098667825020966),(1522,851278747542053002),(1523,10551893412126692425745),(1524,1040450275608510671),(1525,1094503917571219669),(1526,96718234826095207838384153),(1527,119311374639250),(1528,128657290551497),(1529,128656753656006),(1530,134155184021683),(1531,1099010266179010764),(1532,931043344108455660063375917129),(1533,1292595222710714416),(1534,1099011914909532372),(1535,123708816728209),(1536,1053937981860438159),(1537,299615645461891771489036132384),(1538,72846488039968136470396960),(1539,1044962122311000233),(1540,7261706826296608980219839304622159),(1541,102265051635847),(1542,13097638680886774136866),(1543,57126209611323005865492512),(1544,26599578134303431016529945),(1545,8117409653533988520083),(1546,9187573055373639614641),(1547,8117414157133615882380),(1548,1292568831210225696),(1549,129207381868717),(1550,134155184070813),(1551,14765490285),(1552,129207381745837),(1553,1085496717980844236),(1554,931027631725287513428106608672),(1555,1020159314553834893220843552800),(1556,103673506144330821719752736),(1557,10551929440373620023313),(1558,14765400237),(1559,34155991687204313848217632),(1560,132506923532469),(1561,1089989871509561545),(1562,118211594018951),(1563,1062978719844114637),(1564,136903963140277),(1565,29319845722916825407553565),(1566,1121529913046163637),(1567,14462706746241732370438),(1568,132506990387373),(1569,129206509478086),(1570,827042477460455760500823244872),(1571,972895731106177177),(1572,14832697501),(1573,129755795390621),(1574,136905372410025),(1575,1117025764334338265),(1576,11806353092076122865689),(1577,134155184021661),(1578,1085494518957662409),(1579,1612416766616059942),(1580,7600878300365559554063),(1581,8966203116541158547657),(1582,132506990485703),(1583,10551947455322220896270),(1584,1441249191900151840),(1585,1094504467595583690),(1586,133605831139541),(1587,133605830860978),(1588,1445708812874612768),(1589,8264934055531237351455),(1590,968387732895309959),(1591,1504313881341321230),(1592,134156593365165),(1593,1121529912375042229),(1594,133605830910133),(1595,1067481768171782315),(1596,29319845722916825340444701),(1597,129757137445021),(1598,118211392708743),(1599,1121528814138753193),(1600,1855580357618237472),(1601,797232803033186448),(1602,1103514961828012178),(1603,1035947225669820618),(1604,972895730300936330),(1605,9187573055922724569288),(1606,616567590700050082070049243310),(1607,851275998628765834),(1608,571996609764109550677930729494),(1609,1445708812606111776),(1610,16376365229),(1611,1589806406348177440),(1612,12987016787981637378080),(1613,1121529911972421813),(1614,1058462474557808840),(1615,8670987639222433071242),(1616,1121528264047395029),(1617,16174669997),(1618,113813010866315),(1619,129207784562827),(1620,98416425255046),(1621,1008927826257715356),(1622,112736502093620529255030818),(1623,10551929453568162258958),(1624,8966135548799832473746),(1625,1896081971361939512),(1626,16616688737389691836617105506075492358),(1627,684600475714592801),(1628,11806208973588706598929),(1629,129206508961931),(1630,69823804979450584575099014),(1631,1094493471136735379),(1632,1040450824827379878),(1633,968361341193633816),(1634,129206509478030),(1635,1040455773166624934),(1636,1040449725651321031),(1637,69823804979453883109982342),(1638,1099001468609331356),(1639,11031603344631304355874),(1640,127008023109774),(1641,977399330801049742),(1642,70126220865746935122444374),(1643,128107534688406),(1644,1445686270402904102),(1645,91277699765998297211592721),(1646,9187577545776375971992),(1647,127008760782983),(1648,1040450275608436886),(1649,8486511180284925698087),(1650,75264635254996223537774744),(1651,127007485845639),(1652,1040455223813464263),(1653,1035947225669755014),(1654,136905372827849),(1655,129207784546474),(1656,4178636939804741314811721683304474),(1657,75263159357832243644145800),(1658,927828394320977935),(1659,12322888959833724805134),(1660,13577312602188029632529),(1661,279794095989311702333623812110),(1662,255042247670909137507758366745),(1663,12617969311018801094687),(1664,279805581116675472230868787222),(1665,9150666051479267508390),(1666,160949132097932079029763121166),(1667,8707921672960638042284),(1668,26296202859679909463449614),(1669,12322934001327489499150),(1670,111228775972070390909116463),(1671,927828388952268815),(1672,1089970077414260850),(1673,837768498281513018),(1674,1008925627905581208),(1675,73450951463264431780536494),(1676,98967590600768),(1677,36574286124867380446691360),(1678,136351858450599),(1679,73450914551752541345202310),(1680,1094503917571063974),(1681,1035945567341568064),(1682,1094503917638443174),(1683,1860043827621675046),(1684,121510397894802),(1685,65289410570967669760229511),(1686,129207784399021),(1687,1080977169931051089),(1688,132506923172013),(1689,1116976276981891161),(1690,36574175471427282584936465),(1691,1008908581582118970),(1692,13023838208638473871374),(1693,132506923630768),(1694,9150675058121249792105),(1695,73450730012249808406995078),(1696,136905507045564),(1697,7600878270131204579382),(1698,2028466291749516073564784185065478),(1699,1099010266178748588),(1700,65289927304997658451706002),(1701,12987016787981905813536),(1702,133605831221461),(1703,13577348635934797389872),(1704,111225640025577860217970735),(1705,1085494518957547689),(1706,8892141388778314014750),(1707,134705611301043),(1708,16241639454),(1709,1094498967956816050),(1710,15704768542),(1711,136905036882101),(1712,6973711521513819275408),(1713,134156593750204),(1714,1950155949793017888),(1715,1121515618388508818),(1716,1094503917571219657),(1717,130302598029450),(1718,1117025764669620397),(1719,124806650757288),(1720,98967590600871),(1721,8929151952371149840465),(1722,9150548930945954291766),(1723,13872496542763753201720),(1724,123615100178952994481725446),(1725,1400667318371532822),(1726,995413729243398294),(1727,12618036865013211848726),(1728,8782877617357913024862267493269518),(1729,13208413754460270772262),(1730,8486430102296889712670),(1731,4464580488031405129753),(1732,1121521114201645228),(1733,810742502202212376),(1734,1053941280395296874),(1735,98967590625448),(1736,8486430115490425069607),(1737,85765866643483),(1738,136905507012792),(1739,963853886832238615),(1740,1008905284121591904),(1741,702645114417979425),(1742,6862891406993494630427),(1743,963870386016215063),(1744,255032272593907155633241767950),(1745,9150620988537844391975),(1746,12322780866295170981919),(1747,100949106358957323512569887),(1748,11437373169657520111647),(1749,299615645646426766220542205984),(1750,15705309280),(1751,255041945144283802426570653710),(1752,11806425149670160719904),(1753,11806208974138932191257),(1754,968367938397724810),(1755,9187311814154826997899),(1756,8265069139324829949967),(1757,23878056036510077672480790),(1758,1094503917570834541),(1759,2398328957001978265617),(1760,972895731106341011),(1761,9150688561780017922200),(1762,123708548309145),(1763,14362820694),(1764,10551749296938616569873),(1765,7895918079570966880271),(1766,15975317252734481530905),(1767,16242098262),(1768,2373324208112046637570627813646370),(1769,747805852612901954708832616486),(1770,123617129618052973334986786),(1771,7896048723000072126550),(1772,1040455772965273766),(1773,8375655076012594921625),(1774,127007485730951),(1775,792356586439485648907503271968),(1776,8523413693231168536719),(1777,1067482318196007054),(1778,129206509478058),(1779,1085496716705767594),(1780,963817603619627039),(1781,1117025214578606279),(1782,1094498968627724434),(1783,12987052816778924777545),(1784,16174678189),(1785,1022632166377712273343293677590),(1786,10588723865274101784601),(1787,1121523864255791257),(1788,136905372541104),(1789,120960843423932),(1790,136905506914492),(1791,299615645461932311582263738393),(1792,132505983983792),(1793,132507057684680),(1794,1121529913650503862),(1795,75264155630643103404998742),(1796,1360184397399375886),(1797,122406174417886809864421391),(1798,133605428469948),(1799,16175161520),(1800,9039999101135031689382),(1801,7896026205551489368087),(1802,1292559484488859662),(1803,129206173704365),(1804,8892294512816187121750),(1805,15839207605),(1806,1121529910496002205),(1807,1094503917570941109),(1808,113652751966364216383176756),(1809,132506654941360),(1810,1085495617529675945),(1811,123709823328401),(1812,65288746582760457151651976),(1813,11142189240628413808657),(1814,11806461178467179749408),(1815,9150404801458388541468),(1816,132506654736553),(1817,14206428078128464511811598),(1818,14508844000472858901004305),(1819,8928926755895965884507),(1820,65587804796810836253736992),(1821,2398346971400487747601),(1822,108202661326189092844003375),(1823,9187573052623585460403),(1824,1121530461325557913),(1825,12987052816778924843040),(1826,1002758937318736161087940681743),(1827,1116946039942357079),(1828,26296534923593984359268377),(1829,75264635291046463315312792),(1830,954873082702602381),(1831,279800745413397015364444094489),(1832,10551893420373096783894),(1833,86441406191725022686732313),(1834,136903694655641),(1835,1982698),(1836,1982528),(1837,8929305058262517162031),(1838,1008910232930549856),(1839,1058470171474780360),(1840,279803768724218858952609620000),(1841,129206375235754),(1842,16617053857906804222961999335368351754),(1843,136126905203972540194504757103782497804303),(1844,1445717610041507888),(1845,15705227350),(1846,1085466478256726161),(1847,128653330178076),(1848,128657893621851),(1849,1089970077414260843),(1850,1089999764765114536),(1851,16242032718),(1852,136905037267132),(1853,15704219712),(1854,1916992),(1855,23878683284360327426474001),(1856,9150404794861318774800),(1857,792356585258722879859044245536),(1858,465499610504731267044357824544),(1859,927820692370874383),(1860,279807093454708262015361998880),(1861,279805884528888647386187292704),(1862,1080949679992332315),(1863,247606446115904219445924741148),(1864,247606446115881701447854997532),(1865,240188176272882662619633410062),(1866,16108044400),(1867,123314123386407213708361757),(1868,15704752156),(1869,11806208971939774726173),(1870,1916995),(1871,29231147898225489307122973059942490050185186770973),(1872,15975290212992829071374),(1873,12483428368),(1874,31435871654537908059422734),(1875,4316911943906366947368),(1876,1523776),(1877,206716307021912),(1878,1085497268139008167),(1879,963870381855465495),(1880,616559729693498723383416832136),(1881,240186664156269352916145717279),(1882,2028401911008532970001525452849180),(1883,8117346603139205382289),(1884,86871888846983),(1885,134702188298408),(1886,837749804301860955),(1887,102264380407942),(1888,6863008500583537827867),(1889,66498483964537087903039633),(1890,55617266144289887205113992),(1891,8117382631936224346265),(1892,12027736550505055838214),(1893,132506654679185),(1894,8264983604474263158880),(1895,5903665248452677296264),(1896,45639348037424201655902222),(1897,702640713217089569),(1898,16376242364),(1899,113643491624268673533354039),(1900,9150512902143969075257),(1901,4888605464316853259990842873413664),(1902,1121530463137374361),(1903,103915124400186),(1904,1080962878159519856),(1905,7600761173241754034209),(1906,27203930336646697224339496),(1907,71635238106271946609098888),(1908,65288783422209257534333078),(1909,851283145991282856),(1910,702614872478982175),(1911,98967926169768),(1912,128105185681579),(1913,931005871798895159290219675704),(1914,12322861933837510909966),(1915,128655343992862),(1916,16644915320),(1917,15705358438),(1918,1094492369276207272),(1919,7600896314764337471503),(1920,5030631855189906882460554528817183),(1921,75264635291042613279785112),(1922,1080947480969617441),(1923,83569393541151),(1924,1982650),(1925,711652310518341665),(1926,12483493912),(1927,16241590296),(1928,98967590600794),(1929,8855473044873370263623),(1930,9150512885652569923662),(1931,9150422813660022513722),(1932,15704997952),(1933,1094503917571096749),(1934,86441553765677612363145245),(1935,927820694115704847),(1936,8855139800492855271457),(1937,9187573047673702678696),(1938,8892389113697733558444),(1939,75264524430413293931511944),(1940,9150593986187239162008),(1941,8929151952371149709393),(1942,1058470170803527819),(1943,708163969013848060646545154070),(1944,13825949774),(1945,8892384612848831684784),(1946,837701418608730139),(1947,837755296490446875),(1948,10552240204141474078742),(1949,8855401009271242760281),(1950,10469466140),(1951,9150512881256066572303),(1952,111230326070529735120338992),(1953,130304208887976),(1954,10551947454772330766350),(1955,36574286196933771584536624),(1956,8486466127797655748697),(1957,9150666047630171045977),(1958,9150593984536695742522),(1959,13208765039629923311714),(1960,299615645461891771488432029721),(1961,86871619936289),(1962,554650336165769160998196961416),(1964,837753100084658209),(1965,103370020590089068973064262),(1966,129206508986507),(1969,837753101695328313),(1970,3772904556625328925880093459734560),(1972,113811936862224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x371c7848cbf1d7d 0x273c15785330a72 0x1a4c5dd814b07fe 0x21520a5c3ff1776) (w 0xffc4e642af9dda 0x3cc20a5c14b0b13 0x147c04484331976 0x1e444ef8a4b03e2)) (q (w 0x1a4e4e78a7d0f36 0x26623d7c4e10ce9 0x84c41749998b76 0x2162157c2af043a) (w 0x218a65fc8ef0426 0x1d22776c8f90426 0x270a3a4c87b0426 0x52a7abcea90426))) (q (q (w 0x13c070414b880a 0x1aec1ff88ea9ebf 0x32920a5c14b128a 0x1340714ca580ee) (w 0xc6e1d4831a9ec3 0x1b443e58bf914c1 0x21d444e813b026a 0x2e025fcceab11ae)) (q (w 0x2d342164eab874a 0x92c1238ac49ecf 0x109c24c86129ed7 0x23a27b6cbf3096a) (w 0x179c5094f6f87fe 0x16a43c989a10d2a 0x1b24366867b0afe 0x3aaa7b8ca7d0c6e)))) (q (q (q (w 0x4ec09a84130dba 0x2c943cd86930eaa 0x2232349c0550b52 0x2fe436e87df1702) (w 0x2cfc1d2813b026a 0x16042ba85831db6 0xf7c349857f0ade 0x273c35980551ee2)) (q (w 0x227443a88d711c2 0x1a4e20281290d76 0x179c1c88b8b1a75 0x268434c86950726) (w 0x19ec2bf85a90f26 0x223631b86c90d9a 0xe447928e1b1bb5 0x22347078b8b05be))) (q (q (w 0x1a4c75f8347028a 0x3aa46e3870f1e1a 0x29f444e84050c6e 0x1962349c6bb0296) (w 0x2cfe592888d8612 0xf7c53e86371d52 0xe445c58e0e9703 0x355c5fcc1531717)) (q (w 0xe4c1d58f251e1a 0x34dc5668edb07f6 0x3dc41ef8b810afe 0x1aec754859f0d26) (w 0x1a4e0a58a7d080a 0x34de0a98deb0a5d 0x1a4c2998f4d1e2e 0x3dbc1ff8a7d0c6e))))) (q (q (q (q (w 0x1a4e0a5859f0d76 0x2a9a6edc3ff1e11 0xea404d8095026a 0x277c20b8a0b03da) (w 0x19643cd83090eaa 0xf84366857f0b52 0xf7c1e483cb07c6 0x37ae442893b120e)) (q (w 0xeac59e857f1db5 0x29f431b8b3e9d57 0x1dfc7ad4b3f8296 0x3cc479784330e12) (w 0x270c0918e3b1ed2 0xb6c7924f2f9b8e 0x3cbc75f4f5b958a 0x3d6c6ab8b8b028a))) (q (q (w 0x2b343668edb0726 0x3aac7868b3f0afe 0x24f44798dc71bd6 0x1014094863711ba) (w 0x52c53e84071386 0x355c1c98bf8967f 0x3aac5668edb1e1a 0x2e041ef8f5b0afe)) (q (w 0x10144798b3f1ee2 0x371a59fc14b14fa 0x14cc29c8d331a6e 0xffc53e8637167e) (w 0x2fd2349c14b0d26 0x11b40c74b3f86d2 0x348c4774b8b88d2 0x182c028847497eb)))) (q (q (q (w 0x34de6b2879a97f3 0x355e084810b0cf1 0x359611282230fd5 0x37ae7b38cd71425) (w 0x1a4c20383ff1ead 0x20dc10d87f68d27 0x307c6a7421b9da6 0x3aae105881c983f)) (q (w 0x2f82459c00f1165 0x1eba769c4270c7a 0x1c425d47af8d0e 0xd1c27386789db7) (w 0x2bd42718aec9e5f 0x141e283818a89c7 0x28f2576c2bb0659 0x32ea7b4c9e9062a))) (q (q (w 0x92c6634f6f816a 0x3dc622489771912 0x30ba7b9c3150c99 0x15345494f75863e) (w 0x2ba65748e129eef 0x276c51b84851ee1 0x3de63198daa9c27 0x2a2c17e802f04f9)) (q (w 0x17f432d85e308ea 0x3dee21e8a3a85fb 0x1c6a7becca50581 0x99c5024f7f82f6) (w 0x3e0e29f881c9f03 0x3e064678f8112bd 0x91612282511a05 0x3e16673824b19ce)))))) (q (q (q (q (q (w 0x30127c3c1f719ad 0xb840434f898a7e 0x22d2043c0e101ce 0x2c5c33948b59f02) (w 0x239a7c5c6ab1662 0x3e363fa88d919f2 0x23043f98cf9119d 0xa8c16c8aec9f1f)) (q (w 0x2bb632c862b0caa 0x19da7c8c22b0b69 0x47a33bc5030a1e 0x3e4e0c5819106da) (w 0x3e5640b82151069 0x22f27cbcab31179 0x215468788f91b42 0xdc019852e9f33))) (q (q (w 0x83c10287ec9f37 0x32fe65f891a9f3b 0x3e7e4a5821311f5 0x1fea7d0c21311e5) (w 0x1fee48d88ef044a 0x3e8e3ff822511e5 0x21927d0cfa110b9 0x81441e4fa59f3e)) (q (w 0x80442a4fa790ba 0x2032100c8371032 0x32dc479480d8416 0x32461d08c90996f) (w 0x3ea66d9812b1301 0x132c0498d390b55 0x208c10f88009a73 0x3e8449c4d659aca)))) (q (q (q (w 0x132c5198be69f57 0xcac1948f109467 0x3ebe24e86129f5b 0x3ec624b8e171099) (w 0x3ece35385db0ce1 0x3ed6106812b1379 0x20327d9cfb30a55 0xb04316480d840a)) (q (w 0x246426489409f6f 0x178c15c82fc9f73 0x16e27ddc5fd0886 0x11144fc4fbd846a) (w 0x20f410e89389f7f 0x81442f4fc191e6 0xabe15788f5107e 0x7b27e1c3c514f9))) (q (q (w 0x51c0c54fc5948a 0x1f44434fc7822e 0x10b42038cbc9f93 0x4bc24e8c650812) (w 0x284a65ec9b70b7e 0x38827c3ca071f0e 0x31942ce4fcb8fa2 0x3f364db85bf093a)) (q (w 0x13342dc822d1d45 0x17a418a83ab185e 0x24f44a081291042 0x32f47c384091b8a) (w 0x3f3e51d8919078a 0x48c462839d1f89 0x2d3c297825f0572 0x3f464a285bf0886))))) (q (q (q (q (w 0x3ef44be8be71d45 0x3ea42098f0d0e96 0x28727e9c3c5073a 0x4a418481230142) (w 0x284c2028e0f19ae 0x59c7de8f0c9fab 0x3ce40e1869b1d46 0x25f438189a117ce)) (q (w 0x104c3a5874d0e9e 0x59e6c983e5078a 0x14bc266842f0ef9 0x3c347de81531d46) (w 0x25042f481670756 0x24f47e988c51faa 0x3f3c42e8d931fa2 0x28ec2cb883d07ca))) (q (q (w 0x24644a288f31272 0x3f0c1e2857f0d76 0x59e2138caa82a7 0x28a46f58d4b1281) (w 0x104c4108753029a 0x23141f2839d167a 0x24644a288f3107a 0x140c2bf84070d76)) (q (w 0x3f0c7e681671762 0x2cea3bec1530b3e 0x27f42298089008a 0xc2409189df0a5e) (w 0x17a431a84230f36 0x3d9c4a084c91a96 0x28cc59e8ea31042 0x24f442e83e51b26)))) (q (q (q (w 0x24644a288f3107a 0x140c2ce877d0d76 0x15fc7e681671762 0x54c2cf8fc3078a) (w 0x2a7457280e88efb 0x2e0259ec19103aa 0x31743ac8a911a66 0x4a25c0c637178a)) (q (w 0x25045158cab8812 0x27644a2839d1702 0x101c75486bb1e62 0x3f0c1e2857f1892) (w 0x2e063be859b02a6 0x1e6c0918b911189 0xcd4297825f0572 0x19cc2218b4f1a96))) (q (q (w 0x1afc48c8c491282 0x26dc2df86bb0c6e 0x13244334fcf8afe 0x2447514fd190b2) (w 0xfe40918fad143a 0x1d64184852f07be 0x18dc5e28e0f18ba 0xe9436c4fd39232)) (q (w 0x108c1e581a10826 0x10bc21a852f0246 0x18cc3f485bb1786 0x2a3c18e83190c96) (w 0x1e5431a875512f6 0x352c2f4879b0f22 0x21747e989410992 0x24644a288f3127a))))))) (q (q (q (q (q (q (w 0x1aec483893b110a 0x166c1e2857f1892 0x54c3be8b811f9e 0x57416941539f86) (w 0x1aec2dc89388343 0x20f2169c15303fe 0x1aec21ac8f3043a 0x882325c2d302a6)) (q (w 0xa8419581931aca 0x75c1fd8d6f053e 0x2f14707875907f2 0x7fc31b87e9085a) (w 0x75e2cc859b0b3e 0x3474233804f17a9 0x22bc7a989ab053a 0x179431f86bf0ce6))) (q (q (w 0x26dc2df8cbd0886 0x1042150c59f03fe 0x2cf40c5477d862a 0x5340278409080e) (w 0x1aec65b8fa31f42 0xb4c32581d71892 0x54e0a981ff1f86 0x3dfc33983871f15)) (q (w 0x180466b85c102d2 0x1a04353871b1476 0xe1e3408bc885a7 0x192e1f28c1916b5) (w 0x1aec479883d10ba 0x5a409181ff03ee 0x1a043538a3b19ae 0x2e9259ec71b0726)))) (q (q (q (w 0x59c66681fb06d6 0x1c6c34083c5167a 0x1ecc6174b3d8a06 0x27ca3d9c8f5129a) (w 0x1ecc6978ea9185e 0x88447a4b5b878a 0x25cc5ad82219aca 0xdb40d681db00fa)) (q (w 0x18bc1dd824b07f2 0x56c0ac812903ee 0x139c1c984091522 0x1d541e5841296b7) (w 0x13246a584230f36 0x2464479894110ba 0x48c1c989f50d76 0x18bc37b8d6e9703))) (q (q (w 0x27d47a983b7076a 0x11ac66b8b5b1702 0x165c2cd8c490c0e 0x3f0c1c387a5167a) (w 0x179c598871b0afe 0x54e0a986810d4e 0x2cf64f486e51a19 0x2d3c29780390bbd)) (q (w 0x10b25adc5bf0886 0x1d6631b8759178a 0x28ea5c0c12b1f89 0x3b8c4774ba58a9a) (w 0x59c7e68fae9793 0x2e942ce8a7d197b 0x34360a98509078a 0x166c68ecbd714f9))))) (q (q (q (q (w 0x34360a983c51a1a 0xe74771c4051189 0x1e6c09487550826 0xf9463c85a9062a) (w 0x24e441e8941043a 0x2e9435d894511e6 0x34340a985330afe 0x24f46b48a7c87cb)) (q (w 0x32dc41083ab136a 0x250462489ad0992 0x24644a288f31272 0xf942cb859b0d76) (w 0xf960a983c51a1a 0x32f24dac493082d 0x3c1263ccbd70b36 0x16a42d38bc90992))) (q (q (w 0x2c941848e00996f 0x15fc299883d042e 0x142466683df1272 0x155c410854f0d02) (w 0x3436479815307ca 0x4a4628839b1dc5 0x25043cd83150eaa 0x23cc6868cb7164a)) (q (w 0x20f410b83df0a66 0x1aec49c85571042 0x15fc3408509199a 0x31240a983e50a9e) (w 0x54e0a983e50aa6 0x20344078215105d 0x2c145d942018402 0x67443042179f5e)))) (q (q (q (w 0x212443588d307cb 0x674505480d905a 0x34361338a6a9767 0x3b8e40182670fe5) (w 0x3522782c47b1a71 0x3c143fb4d499b82 0x35f26e0c8ef11f6 0x6aa782c42d0a06)) (q (w 0x92a7d1c1330272 0x29743d94fcf835e 0x31a45f64a5d91ea 0x248c460881d0446) (w 0x3f3a634c91b11de 0xa642f14fcf8362 0x16ac5318dc09fa7 0x37060958e5094c7))) (q (q (w 0x3f563f9812b0fd5 0x2ec258ec39d1639 0x233a7ebc5030a12 0xc547ecc95f04ce) (w 0x88c1cd8a2a9fb7 0x326c5988ce49fbb 0x2c62672c5030a1e 0x1adc46e4fdf8a1e)) (q (w 0x48c7e24fe191ca 0x110c5a7852f04be 0x2443fa4fe38b7e 0xc241938123143a) (w 0x1d647078deb07be 0x37ae204885311b2 0x268413186e11f95 0x1c247e283e907ce)))))) (q (q (q (q (q (w 0x21840958fa904c7 0x3e327e5c205073a 0x205c7de87f50e0a 0x37ac47385e91f96) (w 0x6741028fe311c6 0x21d432f840910a6 0xe7447088d911ba 0x3e1c205470591d6)) (q (w 0x3e347de8f949bd7 0x2c743a787c1082e 0x37ac47385e9062a 0x4a45ad88e304ce) (w 0x22ec475839d0e0a 0x3202382c8d5106a 0x21846b580e312fa 0x35046db8f9b033a))) (q (q (w 0xeec0af823710a6 0x3dfc40b81f719ba 0x1e940b484e703fe 0x1a9c1c98cd708e6) (w 0x1a045b7871b165a 0x22ec46e88d50e0a 0x2e9451d858f0b26 0x54c7f08597106a)) (q (w 0x2dbe1cd8dcc8e0b 0x333440b879b07be 0x14cc28485570b52 0x237c41a821d0afe) (w 0x150c3aa8e9e9903 0x1e6c18c831d0a82 0x17a46a586351366 0x15fc2458cbd11ce)))) (q (q (q (w 0x235c47088d910ea 0x237c41a821d11d6 0x35ae0a98fcd11c6 0x3f346b58fd70b39) (w 0xe7453e870502ce 0x54c47588bb11aa 0x239c2f38b289ad7 0x316c31982a11356)) (q (w 0x15fc4db8d690886 0xa860a98c4911b2 0xc245488f171649 0x383c62e81d707be) (w 0x23542bf86370eb2 0x54c62485990b36 0x194458e87c09523 0x132462dc5e9062a))) (q (q (w 0x4a41338a9111ce 0x235447588d90812 0x2a460a982a111c6 0x383c20583251dbd) (w 0xd7c1f64db78eb2 0x26842098dcd9de6 0x1e4c18c831d0eaa 0x17a46a586350f36)) (q (w 0x214c1098db711ce 0xe7447088d910ea 0x6f447588bb11aa 0x3d647b24db791c6) (w 0x14cc63c89ad11ce 0x36dc2048a910252 0x235447588bb0afe 0xa84471859b0b32))))) (q (q (q (q (w 0x1c1446f8a7d1ad6 0x35a45ad4a9182a6 0x352c09189e09ad7 0x383a4f0c4c9137a) (w 0x350470d83fd05be 0x320438d8b190c6e 0x320646a868102ce 0x18cc7ac8b2911cd)) (q (w 0x386c1db85e70c0e 0x2cb46b7871b0d4e 0x166c62486f70a92 0x237c45d857f1902) (w 0x2a44702862f0d02 0x54c46c870514fa 0x28ec5d28fba8e0b 0x2ca635b895c9523))) (q (q (w 0x1d3c56086b71009 0xc4c51e8ac09903 0x209c0ce8b809b6f 0x99c35b884310ca) (w 0x1afc62e4b819652 0xcd4091867306b6 0x99c5188a0506fe 0x2e047de8b291902)) (q (w 0x7fc2e084010252 0x39425c0c39d0b72 0x36dc3ff4a45948a 0x291409588211f7a) (w 0x217449e80a104ce 0x1004094839d1702 0x39f477c85b903fe 0x2e9451d89210806)))) (q (q (q (w 0x2a4658487051522 0x2e064218cfb12c9 0x1adc41e8cfb1281 0x35741ce80a11702) (w 0x100409484031cfa 0x3be4221852f0246 0x2a444908a3b174a 0x20125c0cb090e0a)) (q (w 0x320626685b9045a 0x3dd267dc22d0b71 0x20142f48c81042a 0x210c4ae8965104e) (w 0x36de18f8ac89903 0x25043ff85e90432 0x320435b883d127a 0x2acc67d8ef91cfa))) (q (q (w 0x32065d28a3b1b8a 0x209c7de8db71009 0x8140ce85e91f96 0x210c432895d12ca) (w 0xe7435b888f12aa 0x37ae77c8e7b0cbe 0x3a7e048831f1505 0x2a3c5e186191a9d)) (q (w 0x1d2c3a884a912f6 0xe744da8c2f1506 0x32cc38444a98bd2 0x4ac3de81f10b7a) (w 0x32ce37d874e8c33 0xf9c088841302de 0x1b4437586d90082 0xc6418e8619013a)))))))) (q (q (q (q (q (q (q (w 0x65c0cc8e9f0952 0x24ec410812b1f96 0x17a4102839d110a 0x36dc3ff4041928a) (w 0x8142f480411f7a 0x217449e8941073a 0x20f449f894511e6 0x54c32f8c811bd6)) (q (w 0x2e944908a911d3a 0x2c245c08a3b08ae 0x27409986de8083 0x317c0f6875f012e) (w 0x25f40ce85410a86 0x223c4aa88651296 0xc2420b86b70e96 0x122c24e884d180a))) (q (q (w 0x4cc3b74111873a 0x317c6f785ab0272 0x1d4c4be8a2903da 0x36320b7c19d0e96) (w 0x104c1ef8c711c62 0x28cc4028e6d02de 0x2554432894b033a 0x1ebc1a086b7111e)) (q (w 0x4442ce84ed0a1e 0xe742bf8e9d0806 0xabc73d8ef91cde 0x248402087050806) (w 0x132c7d687fe8223 0x28a471085ab069e 0x1d3c3a987cf1342 0x150c2a08417084a)))) (q (q (q (w 0x195460283090bce 0x15fc245849d109a 0x14b20b7c93b120e 0x1d2c0db837d0246) (w 0x109619a8945073a 0xf7c6388e311e21 0x109420b84130612 0x143c3d785090682)) (q (w 0xe740b7859d0a06 0x4444a288f31272 0x197c20182af1242 0x1c12088c0410e0a) (w 0xf9c36c416f8806 0x105c2098319063a 0x1e6c04b8755034a 0x13246a58423040e))) (q (q (w 0x210c4328965033a 0x39c435b888f12aa 0xabc73d8ef9073a 0x100445544239d3a) (w 0x250449c839d1456 0x108c157894511e6 0x15fc088816f1242 0x44658480410e0a)) (q (w 0x26407a85411549 0xdfc2f785a9013e 0x2c7451482f5140a 0x1d3c3a989af036e) (w 0xe7413384170e96 0x210c10e88fa884b 0x3d9a2f7c6b70953 0x4442e08c6502ce))))) (q (q (q (q (w 0x100c21146198082 0x150c2a08ee48847 0x2684209869b07ce 0x1e4c18c831d0eaa) (w 0xe746a586350f36 0x24f44a089390bd2 0x108c41e894511e6 0x1adc2548e708847)) (q (w 0x167424584231f82 0x186449085c118ca 0x15fc38280410222 0x35ac21640419612) (w 0x3f3463285930802 0x35ba088c7050b7e 0xfc41fa8a130c16 0x18dc10b87590fd2))) (q (q (w 0x1d3a10bc58f0b26 0x23046c889e9163a 0x16e2211c91f0bd2 0x2e9421184a983fe) (w 0x23bc4938ed91246 0x257c66d88068c33 0xac439187628edf 0xb34132847d0876)) (q (w 0xbd425684af05e6 0x200c26680930c9e 0x1c8e2f48b1c88fb 0x99c3918f3f05e9) (w 0x29b4547876f08fa 0x1d2c3a78751135e 0x33ec5598ae3082e 0x115c09485171b8a)))) (q (q (q (w 0x2b8c3b7447d8a9a 0x1c2c414872d1f7a 0x2845228c5f0256 0x257c433839d04ce) (w 0x1dbe094896d108a 0x1f3e4208f1d10c5 0x25f43e782670e45 0xe744f4874b0e9e)) (q (w 0x368c05086e68f9f 0xc543e7884910d6 0x1534094847d0ede 0x27a4391874e88fb) (w 0x24f44a0839d04ce 0x54c51d847d128a 0x100409486190c2e 0x1040888705042e))) (q (q (w 0x1334049873088fb 0x1b9e47e87f712e6 0x21543b7c12b1489 0x3ef467d8ab31032) (w 0x2e9413385e90dce 0x11f447c890111fa 0x85c20081290c32 0x11f602081110e0a)) (q (w 0x33ec2498ac90fe5 0x3ef44da46e79b8a 0x25f4547874b1f1e 0x21440508c5f0e16) (w 0x2e942f483150dce 0x232c45e88cf1476 0x11f446288d31066 0x85c20081290c32)))))) (q (q (q (q (q (w 0x85e02081110e0a 0x11f641782190fdd 0x7fc30ccba50b71 0x108c4914217842e) (w 0x274a211c9271db2 0x16a46f783e70a82 0x1b9e3a787930826 0x114c0188f9b1675)) (q (w 0x16f434c47cf8a5e 0x48c07a87cf0a66 0x26845188f8106fe 0x25cc187830b0dce) (w 0xe7413384250612 0x2444422895f129a 0x15fc4b689571126 0x2c72212c4230916))) (q (q (w 0x26243a786e784ce 0xe7451589e91292 0x100c780886a8f9f 0x15fc21287cf12a2) (w 0x1096211816702a6 0x233c417c5e91d15 0x234c420c8c71196 0x4a465e8423084a)) (q (w 0x15fc7eb84010b3a 0x59c02081110e0a 0x2f2448d4425842e 0x211410e894c9157) (w 0x274e20182ae92cb 0x109610b8705084a 0x9744b887570f6d 0x25ec54785d516fa)))) (q (q (q (w 0x18d43c88795061a 0x99c47e85e91a96 0x1674094848b197a 0x197c2bf8fd70802) (w 0x23e447781670c2e 0x22f44e988f51202 0x1040888705084a 0x2846ae4041842e)) (q (w 0x105c3a589af05ea 0xc247114217873a 0x17f42f1825f042e 0x24842018ef90886) (w 0x3a52212c4010252 0x36b477c839d1456 0x165c2bf8921084a 0x100409480411892))) (q (q (w 0x196a212cb090e0a 0x2914184812319ae 0x21944ae8267042e 0x122e1ce84010252) (w 0x139c7df8fc901d1 0x35f4410822f009e 0xc4c091812b0ffe 0x99c10b8a450612)) (q (w 0x122c35b893d10ba 0x31242cd839d0806 0x248477c84010252 0x85e38284250082) (w 0x3be42bf87cf1d29 0x85c49084010252 0x109402087050b2e 0x1ea47c042179612))))) (q (q (q (q (w 0xf743d0833504ba 0x15415f81b10dba 0x3efc297879d085e 0x35f441484e70aaa) (w 0x48c09581390266 0x257c4338267148a 0xe743e788931222 0x109630b865f0afe)) (q (w 0xc546a580a113a1 0x25b44a88da310d6 0x122c21288408917 0x4a46b584230806) (w 0x15fc10b87590802 0x31242cb85990b36 0x85e020870507ee 0x108e6d682131ab9))) (q (q (w 0x10964a8821310d5 0x122e463821310a1 0x85c38284030845 0x294a211c0410b2e) (w 0x99c18a80a10e46 0x1c8e4a4894d10be 0x3f44433826718b5 0x35ac39182131dda)) (q (w 0x108c3ac84010252 0x100c65f84250916 0x16642cd8c49042e 0x1042cb870507ee) (w 0x27842aa8818842f 0x23f442a8d0f1f6a 0x166c2bf87590806 0x23d447783f70b32)))) (q (q (q (w 0x10040948c490b2e 0x22f447987051cf6 0x39ea211c041042e 0xc24635472396b6) (w 0x23f426485e90e62 0x99c35b88fb03ae 0x343c03e872311f2 0x10047e3812910f6)) (q (w 0x3d4c2aa8fbf009e 0x7fc20188af10aa 0x22f447a8c490846 0x85c47988ef1202) (w 0x1042cb87050b36 0x75e133876e8083 0x85e41386b71041 0xb4a211c6370c25))) (q (q (w 0xa7c60a42d38a9e 0x20043b9885e8e47 0x24e441f894b129a 0x1dce2098e7c8edf) (w 0x33923d0c4010e09 0x298c47947a98a12 0x25cc6cd8d2f164a 0x182432e8d948f6f)) (q (w 0x21bc2e08a6708ce 0x3a43db876e8cbb 0x14cc57282a518d2 0x1a043018b311b2a) (w 0x362a3b7c2390252 0x2e5c770887f1fba 0xfd41f88d191cba 0x17041e98a668f6f))))))) (q (q (q (q (q (q (w 0x5bc32e87b70ede 0x1b141f883f5093e 0x1ea4666859d07be 0xb4c34087050afe) (w 0x19763d081290082 0x3f5c5338eeb1999 0x10434087050b82 0x35bc791476f82ce)) (q (w 0x140c66683f50f43 0x2cc41db876f1f66 0xb4c32e85570e36 0xb4e02086810e0a) (w 0x57c3118eb907b9 0x3dfc66e81f71a82 0x335c2738e3f02d2 0x153c51d86a70f4a))) (q (q (w 0x18bc08886810e0a 0x29720fbc04105a6 0x23f232ec8f51aca 0x19746cd8b250c6a) (w 0x19762998c6912e6 0x25241338d6514d5 0x1dbe4b988c711ea 0x19723d2c6090ca9)) (q (w 0x215232ec5e700a6 0x1e6c47988371d42 0x33d43b78cb7164a 0x365415280e912e6) (w 0x8e43d287230cba 0x14cc2ab816f055e 0xfd424f8d6f1662 0x16741ef86c507e2)))) (q (q (q (w 0x7dc0b38fd7199a 0x1c142bf84010252 0xb4c31781110d02 0x6c40ed41118082) (w 0x3efc0bb817b0492 0x299c7c5834919ae 0x38746a385c105ce 0x152435386010c0e)) (q (w 0x219a0b7c68107ee 0x1ecc6978b3d03d6 0x22bc4b98cf51f32 0x73466b80530246) (w 0xf742018195038e 0xd041db8ae50252 0x18fc3118d6f0802 0x18cc2bf816f0c5e))) (q (q (w 0x179c70e8393165a 0x1a9c30386010b2e 0x3124340859b0a92 0x16642cb8bd907ee) (w 0x1c1402081110b36 0x14e53e83ff0083 0x110c2df82b90bc9 0x7fc1ef8ed08223)) (q (w 0xc2444e8cd71dfe 0x284c7c38a070eb2 0x5be20281291c1e 0x105c7de83ab102d) (w 0x25f4547874b1f1a 0x8140ce81ef0e16 0x17a420388531dfe 0x238c0b788e7062a))))) (q (q (q (q (w 0x163c5d28a3b0222 0x23ac46a88dd0b26 0x14c2028129106a 0x239a088c1530082) (w 0x3f5c2ce8cbd105e 0x59c7e6821d11c6 0x1014094811111be 0x236402980410afe)) (q (w 0x54c41a88d511d6 0xeac2f489b28223 0x31e440b8f5911ce 0x238c0d08fbf0a66) (w 0x312446f82a10d26 0x15fc088859b0b2e 0x23ac46a80530082 0x14e02083ff02a6))) (q (q (w 0xc544298eff1505 0x3e54473812302b6 0xe4c1da860719ae 0x2e9451d871b0d4e) (w 0x2aba088c8d50d02 0x18b41848eff055a 0x56e24b884d080e 0x239c58c83151c71)) (q (w 0x16741ef86c502b6 0x3f3410e8fd7199a 0x20d408888df02ce 0x54c46a86810afe) (w 0x10453e84050252 0x31cc689411180a6 0x1bdc6248549165a 0x29f408886810b36)))) (q (q (q (w 0xffc029804102a6 0x3e7423e40418082 0x2ec47eb84ea80a7 0x97c18341118082) (w 0x7c41bf83090112 0x1d544ef8743082e 0x56e44a8b0a82a7 0x21420b7cb910f59)) (q (w 0x283a0bbcd9f15d2 0x99c39e417b8706 0x71e0508a7a8343 0x7ae3408a231915) (w 0x1ab4342829f1df9 0x33b430382e30d4e 0x385c32c41f79bf2 0x2c5c33a42a18c76))) (q (q (w 0xb4e34185030d56 0x7da173ca470a41 0x7de2c98a3b1616 0x153c35386071475) (w 0x21620fbc68103ee 0xe0e48b88c11a12 0x24bc4318d091195 0x11f64188784876b)) (q (w 0x3672275c84d0859 0x24ba2f2c1ed1326 0x18ee42d88c31b42 0x7c232ecdcb0ff9) (w 0xb5c2fb47058122 0x7c239ec6510c9e 0xcc4594759811e 0x1ea67cd8f708edf)))))) (q (q (q (q (q (w 0x32e23d9c07d03b9 0x12ea0cdc19b12fe 0x57445847b78152 0x20be05084ae8f9f) (w 0x342a418c4d3019d 0x335c308484194ee 0x22c615e8416909b 0x23c4aece1503e1)) (q (w 0x128424e81e492e3 0x5f62b4842d02fa 0x2a92250c9bb1ca1 0x5c227ec4fd01da) (w 0xa4a4c9c9e91966 0x3cc02b82d5003e 0x7c406680cf03de 0x32d200fc359011e))) (q (q (w 0x3cc03080290516 0x7c40f782f505e6 0x15e1ac89df0dd2 0x3cc01480610dbd) (w 0x39440f782f505e6 0x336050897d135e 0x149a067c6431881 0xb8c5a842938d16)) (q (w 0xa542fb42d590de 0x105c02b84148bef 0x3b40f640578eaa 0x3c22076c12502e2) (w 0x26ce43481258806 0x179c76b49bb8426 0x274e7af8c4893a3 0x9024ddc9bb11fd)))) (q (q (q (w 0xab431649e1834e 0x2dd425682f308ee 0x283e4928809062e 0x2022511c5970b6d) (w 0x211c2b082191f7a 0x26ec4a785971476 0x2a47674a2b91fe 0x291e1ce88d09467)) (q (w 0x2040ee818501d1 0x294e0ff85b6830b 0x28ae51589bb129e 0x20ac10a8597108d) (w 0x26ec4a788ff1456 0x29761fb8f089457 0x16da531c50b0d96 0x7fc4dd894f1456))) (q (q (w 0x168c6ee8d3c9457 0x132426884cf124a 0x1e4459385ad1012 0x244c384897d1342) (w 0x21a253dc96f1456 0x13246494a918806 0x1a3c1b483dc954b 0x2b2662786cb0c4a)) (q (w 0x1e2426c85810af9 0x7bc3cc870714f6 0x2ea45648195035e 0x12ec415896b0112) (w 0x395c243870f17ae 0x11dc2998a2b1286 0x4944348f0907ee 0x27fc531842d08d2))))) (q (q (q (q (w 0x24d478483f71cae 0x56c4b744d9929e 0x12b46b9896b16aa 0x25f44d08a2d0e96) (w 0x24438287090e16 0x4b44048533124a 0x1e262408e5682b7 0x26843a58acb1625)) (q (w 0x29ee1d5870912fa 0x30ac28e85791285 0x25bc1d58a7b1852 0x4b40ad87891616) (w 0x8c440488ff1056 0x24d426c85b70466 0x49443485331456 0x1264627415b88ee))) (q (q (w 0x121a26ccb050a9e 0x7c404487898976 0x126421684691456 0x26843a58c249593) (w 0x309a565c70912fa 0x396c45b4ae98e96 0x105c1848405151a 0xfdc4744b179456)) (q (w 0x123c27d86cb0b1a 0x1a642d685a90cf6 0x1d3c3a989a11452 0x2b2409588d1162e) (w 0x244c4ac83ab1596 0x21a429981bd1456 0x25bc26c894f024a 0x20ac531842d08ae)))) (q (q (q (w 0x56c6278499135a 0x297436644d991fe 0x56c26c85490932 0x16b4264892482b7) (w 0x1d4c4b08a29146e 0x25ac1d589e91ea2 0x14cc4d68bd71056 0x15244a7896f11fe)) (q (w 0x27fc20088b7160a 0x287475a895c89b3 0x249409e80a11506 0xc541ff84b511a2) (w 0x25ac26c893511fe 0x27fc2168bd708d2 0x225c4ac8401116e 0x105226cc3c51456))) (q (q (w 0x1d2c17a84171d1e 0x282c385897d0e5a 0x163618a80a103de 0x395a474c4010251) (w 0x49443483f709b2 0x3c24531815b037a 0xffc64286ca82b7 0x6c41fb82bf07ba)) (q (w 0x395c26cc0131e12 0x133c57b415b82b6 0x16a42f884fb06c2 0x28a434d86990b5a) (w 0x264c3a787531342 0x250a1b0c3ab13d2 0x18b41568a0b0af6 0x11dc515861b12ce))))))))) (q (q (q (q (q (q (q (q (w 0xf4435e45f18c66 0xbcc0f7861f0af6 0x1efc37489df019a 0x244c2f8864f0f92) (w 0x17c62568a2b112e 0xb0230dc54f1eed 0x151c30d46bd8806 0x19fc39c833a8c37)) (q (w 0x264c1aa80f10e73 0x23440988e490a3a 0x30a478486bb07fe 0x28ac1ef83ab147e) (w 0x1b2c49a896f1056 0x14cc58285590ab6 0x2f5c4b5850b09da 0x3c628489430856))) (q (q (w 0x14cc592815b1c6d 0xc5436583df06ab 0x26ec4a1850b0a12 0x253c0788bf68ab3) (w 0x142421586470ab2 0x2b3472b40f18a16 0x142428580f112d6 0x1cb45168a0e81e3)) (q (w 0x14d629a89348ab3 0xc542adce0f12d5 0x211a323ce570612 0x2c6c4b7499387ee) (w 0x384c49a884f0a72 0x2d7a4ddc5330b3e 0x180403f85e30806 0x1a2c216859d087e)))) (q (q (q (w 0x18fc1fa86c91842 0x14e47098934941f 0x283c3f34a5d8a66 0x18ac2e184870b3e) (w 0xadc316806b0936 0x283e72b863f1e12 0x20c21f80d30975 0x2b642cb8a3b02d2)) (q (w 0x1004507894f0d9a 0x126c243862b0b86 0x18fc31682e900d6 0x3c2412d82b707ea) (w 0x1c3c4d940839cae 0x3142069c9431456 0x10bc098851f131e 0xecc47f85e311a2))) (q (q (w 0x180c35483930532 0x20ac585894f0a66 0xba62a489351752 0x10143cd8b6f11a1) (w 0x88c2c288b70b52 0xfe447f884701e2 0x250c1ef82e91a22 0x142c28486cb1836)) (q (w 0x2ea4216894f1056 0x3c22174c5331616 0x2f435e498f9abe 0x24d45a088691ede) (w 0x31244a18a37108e 0x2f66f284270a66 0x22dc10e85851cc1 0xfdc53288ff108e))))) (q (q (q (q (w 0x12d235ec6cd07be 0x2f4174c2e908d2 0x14cc31682b70d7a 0x18f417440bd91a2) (w 0x25ac3018a1285d3 0x357c05e82b71a22 0x2f678482e90c5a 0x20ac58580d3129d)) (q (w 0x34e2a489351752 0x34c2408ddb0179 0x73c1fe40bd9286 0x16dc2518c1b07aa) (w 0x2f44a78a3b13fe 0x120431e8de5131e 0x321a05ec0d3084e 0x170c314863d0a92))) (q (q (w 0xc5c4bc40bd817a 0x99c5a7896081a7 0x23fc18a82f104be 0x1ba40e7c3ff11a2) (w 0xaec45b82ad0f36 0x12ec057880885d3 0x253c17485ab09a6 0x365a251c4411456)) (q (w 0x48c61988d1031e 0x11cc044895d07fe 0x284c25d8e1b06e6 0x3174364830915b2) (w 0x18dc32c8ced17ae 0x296c65746bd9456 0x73c619872f126a 0xfdc35e896b1456)))) (q (q (q (w 0x14d453041cf916e 0x26c25d86d1087a 0x23440e78089012a 0x91c1ff84cf01d6) (w 0x128c5dc85a90b56 0x256435e896b05d2 0xab42bf88971226 0x115c2cb894f0b36)) (q (w 0x22dc15f83f71892 0x12d20e7ca2b0576 0x73c2e18627087e 0x292c28e41cf9892) (w 0x82440c42e989ae 0x5640aa887a8947 0xb9e17381f28a6b 0x10ac5e085ff1ecd))) (q (q (w 0x389450946bd884e 0x6a40ce8a2092f3 0x283e24b8486931f 0x363a510c1010a59) (w 0x1aac1b58b3105b6 0x29966748bf294c7 0x2b261dc83b71b1d 0x33b4216886f179d)) (q (w 0x2cb62018d60962f 0x196462e80db0975 0x206409888bc9677 0x124e2498f96967b) (w 0x394a5a8c22d0b6d 0x6745d54b558416 0x1afc56b8a3a96b7 0x2a5c51d4b6f8b62)))))) (q (q (q (q (q (w 0x2e063218c7a96eb 0x29d45e38c7f0b89 0xb5443f45c58c12 0x2e46293868d0b8a) (w 0x35bc32087b90859 0x1a345c882d510de 0xa4e29382930b8a 0x190c626868d1ce9)) (q (w 0x284c32a86ad0d4e 0x299c73942d594ea 0x190c31b86b08a4f 0x622e2c2d50c12) (w 0x119c6c78ac50a4e 0x35bc00b80150022 0x39e2293c2d50c12 0xb646a085c3158a))) (q (q (w 0x171429380cf0cb2 0x170433b8e568a4f 0x312451d8637199a 0xb543038c391abe) (w 0x1a34355836b06c6 0x33322e2cf090a4e 0x37f41698c491476 0x1aac1b583af0b8a)) (q (w 0x1824293868d1caa 0xa4e14982d50c0e 0xb4e79c85e511b9 0x2b147d882db0d99) (w 0x82c52142d58c86 0x199c29045278256 0x2540d281ec8b8b 0x82c7d445e5840a)))) (q (q (q (w 0x1ac676c88ee8cef 0x4b629f812d0a39 0x2d123dcc31f0c9d 0x81441c486f8416) (w 0x317c52a8c189073 0xf7c47882051b2a 0x2e462008dc6968b 0x7ba5cbc40310b5)) (q (w 0x371a5d5c85b0cba 0x2e5e4788de9172e 0x16da5e0cae50325 0x371a5e3ca1f0b22) (w 0x53c5134bc98806 0x2ea46ef4a278092 0x19c07380810612 0x24ac2d4857f03ca))) (q (q (w 0xfdc0c985331382 0x375c019804904ae 0x7b44be87910e96 0x6545e4885b0246) (w 0x19e6e388f1172e 0x24dc497831f1a9d 0x182c30686051266 0x18cc47887fd08ea)) (q (w 0x7246eb804901c2 0xec01983f70d9a 0x7b43858a8f1bae 0x2e5c0ca885b0246) (w 0x3bd24e0c1790396 0x24431e893108f6 0x38425b87fd122e 0x270421686cd0932))))) (q (q (q (q (w 0x72c0bc85b51256 0x24a4033811b0392 0xec019804907ee 0x7b43858a2d1bae) (w 0x2f2442d8dc70246 0xfb2033cb97032a 0xdf425bc2cf06a6 0xe4c4788413082e)) (q (w 0x25f4518874b00ce 0x24b409181ed0e12 0x216c0de8b971102 0x230c0ca83c51792) (w 0x159a033c2871b8e 0x27062348c491bf6 0x2e5c5eccbab11d1 0x27040e4818a982b))) (q (q (w 0xfc60a808501be 0x216c5cb81ef0112 0x1245e483f7032a 0xa6414f8dc71bae) (w 0xf0447449c18772 0x1ff260ac8f1172e 0x62c0e48c1501d2 0xfb41af86990a66)) (q (w 0x1d2c2098417059e 0x2704384897d1342 0xe4c14f83b9126e 0x6f45cb8881125a) (w 0x375c0248287078a 0x27066e388f100ce 0x30564998e1901d1 0x24ac4548917176e)))) (q (q (q (w 0x306604280ad015e 0x24ac3208b271265 0x14cc5cb85631752 0x24dc52a8698964f) (w 0x30643fe8b27964e 0x25f44d08a8f0f22 0x2240f787090e16 0x9640ca885b172e)) (q (w 0x64429981c911e2 0x1b3431986cb0cf6 0x19c4e081890396 0x2f241fb8dd70092) (w 0x1f545934c199b8e 0x2f62593c5330f22 0x2e5c3fe8b2712fa 0x19ec3668191032a))) (q (q (w 0x27040c481cb0d96 0xfdc6eb804900ce 0x30640708dc71792 0x19c4e081890392) (w 0x1266e38dd70092 0x4640e48ee71105 0x1a8c1b783bc80cf 0x220c17180e88d47)) (q (w 0x271a4e0c1190392 0x1594384893714aa 0x624091817d03da 0x19ec28586a31382) (w 0x5f62998195172e 0x1e6c1848a551335 0x166c2d480e91752 0x5f4365857f039a))))))) (q (q (q (q (q (q (w 0x24ac6eb8045172e 0xfdc42d853311e2 0x2146e380491792 0x48c033818a82fb) (w 0x2e5c0f781ed0112 0xcc0c549c1832a 0x3a407381c9138f 0x2f661848b27808a)) (q (w 0x6440c9803300cd 0x1d2c5ec84170726 0x2e5c0be89c112fa 0x1140248bc910b6) (w 0x19e4788dc71bae 0x260a0bec1cb0d99 0x64c0c583930246 0x1140ca8b9702fa))) (q (q (w 0x1a8c36441cb9bae 0x7360e686cc8d47 0x1141fb803301c2 0x260e0338dc71bae) (w 0x1a8c4c1817d0311 0x2f241fb885b0396 0x371c6eb80450092 0x3a20bec06711e2)) (q (w 0xc246eb80450392 0x260c35181888397 0x5f40e58dd7008a 0x371c1fb804900ce) (w 0xcc0e680de8093 0xc240e580490316 0x1141fb806702fa 0x7ba024cdc71bae)))) (q (q (q (w 0x1d2c4f44067933e 0x5f61f983ee81bf 0x104a0e5c22f0091 0x2a0c4be874b096e) (w 0xe4c09181f11696 0x220449681930316 0x6f41e288c3172e 0x216c6e388f1050e)) (q (w 0xa7c07441cd8112 0x58c128819100fa 0x8bc02681cd022e 0xfce23a8e4c87df) (w 0x64414f82a701d2 0x46c1f78033006e 0x736026822f039a 0x1d2c27d80cd0ebd))) (q (q (w 0x24dc52a84170d32 0x24cc70c81851752 0x130c26484bf0afe 0x1e6c3ef85ad0b52) (w 0x2414440892d00ae 0x214495822f172e 0x14cc0e588f104b2 0x62408d8566830b)) (q (w 0x196c1f7c2a708de 0x3c9a25bc04d045e 0xc5449984b70772 0x22a448b81850612) (w 0x2b40578033006a 0x224478804d010a 0x12fe04080e8896f 0xfbc34d81231361))))) (q (q (q (q (w 0x24dc52a865b0bce 0x8bc5cb84bf1752 0x14cc044804d010a 0x16b21f7c85b039a) (w 0x1e4434d84170c92 0x1c244be89a10e96 0x16a42bf8c12897f 0x22a418a80570f36)) (q (w 0x2414440892d0802 0x1941288117172e 0x23c4042892b045e 0x12dc29980891b8e) (w 0xfbc499885b039a 0xfbe026822f01d2 0x15fc128811703b9 0x1e6c48b85a91466))) (q (q (w 0x3544548057030a 0x12dc1f783090646 0x24b404481cd0a66 0x8bc5cb89051102) (w 0x23c402680851256 0x304a0c2c85b0396 0x24bc6ee8251022e 0x2ea449b8a551806)) (q (w 0x38448b807d0102 0x16b42d484c90afe 0x214495822f172e 0x6146e388f1009a) (w 0x29520e6c3231152 0x1e6c3aa89e91d62 0x1341178b97039a 0xc8c454818511e2)))) (q (q (q (w 0xec1f980e0839b 0x64408d811702c6 0xa7c15181cd0326 0x39c0c2804d045e) (w 0x7360c2804d045e 0x39a0eece5111d1 0x8bc0e689331c32 0x7360c2804d04b2)) (q (w 0x8bc0c9829f01cd 0x7342998185009a 0xfbe01d84748647 0x2040c88251085a) (w 0x38414f82a300fa 0xc8c08d811701ce 0x8bc0c281cd0a66 0x10b20c2cbc9009a))) (q (q (w 0xad403c84971ebe 0x78408d8117144a 0x6140be807f03b6 0x73611780491b8e) (w 0x14cc2d48d3701cd 0x1acc0d543238afe 0x25404d897d03da 0xfce20b8a830e96)) (q (w 0x24d41f9830901cd 0x48c083836f0cea 0x2954191818b17aa 0x2e5c482888119e6) (w 0x216c49581bd078a 0x77c24f88a90806 0x289419f88f101d6 0x220c08c81db00fa)))))) (q (q (q (q (q (w 0x5f411780850092 0x2e440e68dc7030a 0xdd40bf810e81d7 0x13c216850f0a06) (w 0x1f4512833f01d6 0x4640ef81db093e 0x6140be81cd1106 0x3ae11780491b8e)) (q (w 0x12ec1848701122d 0x2e5c1c988f101ce 0x48c454840310b6 0x2e4407580450076) (w 0xc8a0bfcdc7045e 0x5fc5ea88f114aa 0x127c03f888319e6 0x24ac5cb81df03b6))) (q (q (w 0x1246e3818502fa 0x3ac022822f010a 0x73603f80e082ff 0x5fc19fc1191106) (w 0x3ac022822f030a 0xcfe117833e82ff 0x62c1c9832311e1 0x5fc19f81df0312)) (q (w 0x24ac5cb80eb008a 0x1246e3818502fa 0xfb2024c22f010a 0xdfc075c2cf0512) (w 0x23c452a84170826 0x344441834f19e6 0x77c0ed849f00fe 0x25f408b8a310e96)))) (q (q (q (w 0x7c46eb81630e12 0x220449681230066 0x6f41e288c3172e 0x5f4201885b045e) (w 0x1240448dc7030a 0xb3c14883ec82ff 0x268420b84130d36 0x16a43cd87930eaa)) (q (w 0x14cc1c9893711e2 0x62c0c4834f19e6 0x127c03f80d11106 0x24b40ef81db0afe) (w 0x6f41e28b971102 0x5f4042892b045e 0x5fc0248dc7030a 0x5fe2648c1481a3))) (q (q (w 0x3a2167cb971d25 0x16ac3cd80570612 0x2bc454891702fe 0x22044968045015a) (w 0xc8e0448b97120a 0x277c0f88fa303dd 0x22042d582cf0f36 0xf144618b97120a)) (q (w 0x13c27542cf9b8e 0x13240bf893301b2 0x1540548917059e 0x15fc4788323144a) (w 0x464441807f03c2 0x72c068811b022e 0x100c42d80490112 0x214495818502fa))))) (q (q (q (q (w 0x1266e381bd045e 0xdc2068c511023d 0x329416140d986d6 0x5fe2ed86a682fb) (w 0x61612c825b065d 0xc544f480a1168d 0x12c476484ac8397 0x394430f87670272)) (q (w 0xc5405081cb019a 0x13a2167ca6d12fa 0xc5429343238216 0xdec126833a867f) (w 0x1d2c4d781b71ba6 0x1c6a1a7c31513d2 0x124473243719752 0x150c2a08fc5185e))) (q (q (w 0x295460185e91b56 0x24c46628371126e 0x67435986b7126a 0xcfc40f80491076) (w 0x220449688f1062a 0x230c1338b97120a 0x245c04a865d0112 0x22a45e4885b0142)) (q (w 0x8ac51c43759252 0x1c9c39b834e87e7 0x1acc35b86dd093f 0x207c1cd8a43024e) (w 0x22c046892907e6 0x241444087fd0cba 0x23c418a83c5172e 0x24dc52a8c02824f)))) (q (q (q (w 0x8d42dc85330ac6 0x100c42d833f103e 0xdd449588f1024e 0x230c1338b971b8e) (w 0x6640d241279152 0x220442d863b03de 0x100c4618b97120a 0x12441d83e90db2)) (q (w 0xe54397881f14b6 0xbd4535839b0732 0x371c47883151ed2 0x173c5cb8881125a) (w 0x8d645488c304ce 0xe547b44375824e 0x29ac44c83e9049e 0x2e5c440892d11e2))) (q (q (w 0xc5c17a89af0e96 0x241444081990dba 0x1cbc52d8bab01e6 0x18ec09c826705ea) (w 0xdd43fe8317024e 0x230c5cb85cf1152 0x8c42ca44b790b6 0x295400f84d31256)) (q (w 0x20ec4788f6914d6 0x216c31d8177096e 0x2e5c4828881125a 0x1cbc52d86f30b9e) (w 0xdd43fe831705ea 0x49c45488c304ce 0x207a00fcdc70806 0x230c52a839b06e2)))))))) (q (q (q (q (q (w 0x317c41d412791e2 0x5dc4be804906e3 0x29544f48a830e96 0x24a435b89311c0a) (w 0x216c00f892f172e 0x22a447883151792 0x117c2488a6086eb 0x30bc34d864d09da)) (q (w 0x17845a785e7085a 0x1c9c39b834f04be 0x7b42f281331c16 0x26843a5897d033a) (w 0x27a43a88a8f0e9e 0x356a1a7c3150d6e 0x2b4412f8335169e 0x12440f8177067e))) (q (q (w 0x331449b834f1076 0x1adc49885bf1c0a 0x230c4828881125a 0x371c00f892f078a) (w 0x28448b80890cbe 0x22a45e4885b06ea 0x2ff225bcb9711e2 0x365421584bb0bb6)) (q (w 0x12dc52a81270d02 0x22405089171252 0x7c49788a906ea 0x49e6e78bc910b6) (w 0x207c0bb839b1505 0xdd642d88c3172e 0x193225bc4d30b55 0x34c2f382ad1b7a)))) (q (q (q (w 0x1d2c12f89af0bc2 0x24dc52a8ac11ed2 0x1adc49885bf1c0a 0x7c49788c31252) (w 0x197402b87c90ffa 0x2f2442d892d024e 0x23c418a8881120a 0x7e6e788a9172e)) (q (w 0x8610880211061 0x49e51c81870b61 0x49c2cb83711251 0x69437580211256) (w 0xdd47b480610256 0x19745d58dbf01a6 0x230c482888110b6 0x1d2c4d7897d062a))) (q (q (w 0x1d4c51487510de2 0x22a400f839313d2 0x371c20187fd172e 0x20ec1f289288043) (w 0x207c1df81690466 0x3ef2069c85b1186 0x389c51d81278ac2 0x1d2c4be80d3030f)) (q (w 0x22a400f839313d2 0x34e5e48021172e 0x382c35986b7093d 0x8d41bf81331252) (w 0x230c482888104ce 0x1d2c0db8dc7078a 0x22a400f839313d2 0xd3c49b4235972e))))) (q (q (w 0x245c2df8e05198a 0x24d46a589310112 0x1acc2c286b718be 0x230c4828881125a) (w 0x28a43a5897d078a 0x7c1c989e90ea6 0x8d44978b971152 0x371c5e4885b1256)) (w 0x84024883b01a6 0x499252 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,1053922586415644778),(15,7896035225946360258646),(16,64684246747930998707241025),(21,886463599420017561080559157320),(32,133605495595214),(36,64684246747935946509566017),(40,954875282531164297),(41,711654512695713825),(43,71946493676246668789299004826024402958),(51,19647110820264355939172366),(57,1090000867430719627),(65,133052719538290),(66,123705595469969),(67,61661120461090940959932552),(83,6457072074813548388382),(94,75264561553607564885311602),(96,927837191354318991),(97,1121529362552316105),(102,8377647825138995449960361045000223),(103,16174784685),(104,995394484165582994),(108,136904768463029),(111,15200626059232449781792),(117,247606446115881704746322771996),(118,708186330525489717430808944659),(120,8929201529900201680943),(136,8486497688185728516296),(146,1982623),(147,123708548259985),(148,1425454),(150,12618117929806504124441),(151,1040450275608092807),(160,118477903405421912725274630),(165,9150666050926625734753),(169,8782716688776668839248514517295126),(173,1089992070666625138),(179,123160135016604),(180,16711950496),(183,1616822506151526422),(187,963870386419859479),(189,102266997989522),(190,1053956123936522411),(191,9187577554025263595719),(194,131953543487662),(195,15100747921),(205,160950038533970314825782403086),(207,711654509138894875),(208,31131869222130632009891854),(210,117570471175457090184601610),(213,1825580289944514897476308764278790),(218,102265185861787),(219,3383607),(227,217903743965704388027491803161),(229,279798327561762288056119066655),(230,6383294111765278867592),(231,4908925022702957699346364155969567),(235,255039526444008785631066185753),(238,10552379826725038841878),(245,9187573055922724602068),(251,1121529914053107933),(253,121510196502728),(256,86871888822305),(259,3579078221848289452046),(264,12987016787981636984849),(267,15704719384),(269,85771571437601),(272,123155504037921),(282,4340886317949380567125908439703583),(288,282270278373146871828672757766),(290,74962256293718157952106630),(291,94018043199622),(292,98416089710726),(293,124804368777350),(295,14905419600110310195234),(296,92918531571846),(297,95117554827398),(298,99515601338502),(302,194621209395299),(305,14412967397604026600971711826637241687059987329807450839924758),(309,454634856505781752285016908601761049657410),(310,10847144907794660253702),(311,1058472916629209118),(318,819750800968704134),(319,1035929631336022183),(320,1035923583082487942),(321,128106460790951),(322,1035927981531652230),(326,932325396946477086),(329,136905372663886),(336,132506923385005),(343,123155906789409),(344,10994736881380184383498),(345,5030631863957386563715866889134251),(348,972895730301067431),(350,97023233508805795637493792),(352,837765199746654346),(353,1053937981860438154),(354,1053944578930204810),(359,309053613271985774591433702950505797581122511250391071),(360,212523165492200682788326650029407069528578917757329434),(361,10552375365456609140758),(362,1085496717980836013),(371,26297162157915291007500302),(372,1860102650487037974),(381,8707921662516351344815),(382,8892371093802672767158),(392,13577348635934796931113),(397,11806461178465904492561),(401,117661972979867),(408,131953275027600),(409,299615645646426766220475121711),(411,11437247068317056942099),(413,11289920815357093109778),(415,34154552728566677006180377),(421,837769598330101906),(422,1089971177462849682),(426,40213609539906943537625701810360942624),(429,1013428126947156118),(430,8560329705972183711912),(432,1349350272047792569611518550783156927389179926),(449,4340945741489597362302450498011150),(451,1121529913650503865),(455,9150422813659485626426),(472,65288746528717261354746001),(474,4665484102188652763256395961466894),(479,136351858475160),(480,11806208971939372072977),(481,136351858401432),(498,10551947467966604615705),(502,247606446115881701997610811420),(503,8560262138231797121159),(505,15100797081),(526,188030850195478),(529,1117025214511497416),(530,9150593953745940783137),(538,85768417263649),(539,12027664488512367419398),(540,12027736546106405347334),(541,12027736550504451858438),(547,8892398125847945208020),(552,9150404799260976144438),(558,891425031574052344718489354278),(563,98968060395688),(574,1544765462204956694),(575,12175328519691929477130),(581,8264961087019841667105),(582,13245271208861257801798),(585,136351656902713),(586,500915750973232424705161973518060919259202),(592,279803768576604364068803043350),(593,684582329947250705),(595,134156593627341),(596,15101263905),(603,12987016787981905428497),(607,710614156725252678529719926816),(610,1117015867252736089),(618,2028478670243140771177216585777168),(620,1090000317205160075),(621,12618090910408166268998),(623,12470512453668838203410),(625,8302003220902327795859),(638,16617236399593237087901235419493253126),(643,65289853522512868277403784),(659,2398324453952576544793),(666,968361341193633856),(676,136903762043084),(684,70620146203576469987566333923028500527),(685,1090000314252017776),(694,74961665925842512922214550),(708,16107626608),(710,153824246800682805358604214570015801966618),(712,123709890822301),(714,136904298463389),(721,7626485626920758319577906935300162),(734,4316799350066922192914),(736,15705358563),(737,16242229475),(738,12618090908207934758934),(739,29922832695026112912244742),(750,108202698242195238399959087),(751,8523413684433464967302),(754,529526884168629542562048714466003387629583),(759,1053928081221967905),(760,55500177449428805461282218508225339406),(761,3023207),(762,2271889873848535090615370251567138),(763,297137347494716231541116469282),(764,130306960687304),(777,1117025214578606280),(780,123709890945184),(781,1090000317541195991),(791,1121529913650462902),(794,34155991763780352463994912),(802,1080994218401956011),(803,1089933786348920879),(805,19647221536757595215470614),(814,7895918111459421577231),(816,931039112868091513011654033446),(817,222109201236019),(827,2398346975798534291481),(830,13872496542212319518776),(831,1675403390463148084),(841,9150620989088540336225),(850,131957033476281),(856,1117005969499996217),(858,131953878524016),(862,1117025214511292585),(872,14351864145614343323654),(873,113809588076679),(874,14499438098204019736582),(875,14647012050793696149510),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,1508763056686546982),(882,3023169),(883,1042418959786412277015595376687),(884,3547439),(886,3318025),(888,3481873),(890,3318037),(891,1121529913650028701),(893,3449113),(894,3514649),(895,3547417),(897,3416349),(898,10551893412126692392977),(902,1085496717980852429),(903,3579078225696647274521),(904,14499591230488700059682),(905,14647165183078376472610),(906,14794739135668052885538),(907,3187043),(908,3187015),(909,136905506881720),(911,534854176828936409132123234440),(912,3186987),(913,9187573055373639557289),(916,19647258394225192691089440),(918,3481903),(920,34155991687194967395319822),(921,3186995),(924,35365286459710967164330002),(925,36574286156372784414244886),(926,500915584819723041118006952914951292125218),(929,3547447),(931,14955153735230604675867090717352615951),(932,5829828728713110102049),(938,3547457),(939,3252579),(940,10551749296938616537105),(941,827043686533867342118183862342),(942,34155991763778153507848224),(944,3252585),(946,3318087),(948,3187019),(951,133055336538247),(953,1441280527645999136),(954,3514703),(956,465523393786755840861655188370248951742470),(958,11806425149670160793647),(959,3449175),(961,3514711),(963,3383643),(964,918845937702518922),(966,7564079388915934544008),(967,1035908187906162790),(971,12987052816778589241376),(972,1089951383434608754),(974,1080944184179867760),(975,74960116241692341310070841),(976,1121529909959033000),(978,136905372827817),(979,2941263),(980,8523368657784717566090),(983,133605092925618),(984,3579064710499651502097),(985,66496823744058005491163275),(986,12618036865563303231567),(987,113812742217867),(988,13577312604387119996945),(989,132506923507913),(990,16926990841650492131713038),(993,136905507045596),(994,122408203798455938494070850),(999,972895730905047175),(1001,129757137559723),(1003,15101296729),(1004,13892698183),(1005,10551929453568162258970),(1008,1089998117913944265),(1009,571996610281023758743960379530),(1010,1053969320827805900),(1011,1117025764266959021),(1012,1062978719843991756),(1016,113812943519879),(1021,1008919575892967457),(1030,708176662587380121594640662619),(1032,684627416971264024),(1033,133606502006965),(1047,12322785372643577421855),(1052,7600761162795520892959),(1056,10588940058398791647246),(1062,8855486620552029077654),(1063,8929233021562488823895),(1072,10551785325185745502233),(1078,1085495068377907400),(1079,10551929459065653248025),(1081,819735405792378934),(1083,837749804301860922),(1085,80273610948672),(1087,927840490828922958),(1089,963869287847886934),(1091,80273610948698),(1093,1008886590141939808),(1094,16175169585),(1096,1044962121035997319),(1098,1121528813132128461),(1100,11806208971389213605905),(1102,12281397278),(1104,1612416774937829414),(1105,74962367014719950362837190),(1107,931005871208383140415272714336),(1109,1008919576698273825),(1110,8966090515553747280019),(1111,123155906691105),(1112,465499610504735770643985203232),(1113,1089989317391147143),(1114,6288141257870824840332470433357874),(1116,2150183023526277184971203076702218),(1133,8265105217604838694970),(1140,1531950),(1168,15705161806),(1198,14508844018487257410486286),(1202,8855446047466539458593),(1208,14508844018487257410486289),(1209,131951059410991),(1210,1040450275608019079),(1211,1040450275608486035),(1212,1085496717041303721),(1213,3383655),(1214,3383583),(1215,1445673074652561422),(1216,1445673074652561430),(1218,7637843854910089724038),(1219,1616818657659502606),(1220,9150621011627119288416),(1221,9150621011629736509529),(1222,69518842983037269615321177),(1223,851230361647308827),(1224,9150666047626010296409),(1225,1089975026222776348),(1226,6420237140058287759494),(1227,1058459725644292241),(1228,68611004897670781668360230),(1229,1950094376537817120),(1230,2941215),(1232,3449209),(1233,1445722007819452472),(1234,1445722008624889912),(1235,36574286156377732283760672),(1236,3088753),(1237,1094503917638443206),(1238,119311441690777),(1239,3383599),(1241,16241279006),(1242,96723215973969593341706272),(1243,8966180598543021744334),(1244,13872496542763753201752),(1245,599234011929354512608252403801),(1246,279803768724178316658479456278),(1247,16644522104),(1249,12483543070),(1250,3088695),(1251,65287897906425678936473735),(1252,36573843430029008950460454),(1253,36574286196931022469922886),(1254,16107651184),(1255,15436562534),(1256,113647623771502378138214455),(1257,66799055198961112827674764),(1258,36574286084320138245832736),(1259,3481959),(1260,12483739702),(1261,118761685901447),(1262,36574286156377732552261664),(1263,3547423),(1264,2312420019852856447709170228224006),(1265,269902968788123804504984715298),(1266,11142297321521979711530),(1267,8966203116540420317386),(1268,11806425149669892284448),(1269,1080949679992873053),(1270,16643981371),(1271,2482463),(1272,15033909344),(1273,16107044923),(1274,15033172027),(1275,28110882973792946496987150),(1276,968386083359498375),(1277,1523819),(1278,10552240204141474078734),(1279,129207381893308),(1280,1094477525801844870),(1281,932354531118497878),(1282,11437526296992653131814),(1283,1085496717913694368),(1284,36574286196933771651383344),(1285,14508844018487257410519054),(1286,10551974489564368805902),(1287,121509860958346),(1288,16375980203),(1289,16175161576),(1290,132506923385002),(1291,123709622419609),(1292,1121523864993988761),(1293,136905506832562),(1294,19647258394216945615552526),(1295,123708548317337),(1296,972895727079563411),(1297,15100805277),(1299,6752269527285920596103),(1300,3514721),(1301,16241279009),(1302,3481935),(1303,133605830877365),(1304,3449143),(1306,707150362641645626),(1307,127008023109834),(1308,15100805273),(1309,15101305032),(1310,1445681871819423758),(1311,36574286084320138514333728),(1312,11843201539279130247199),(1314,195611453197918226425913270294),(1315,8929043853335708835897),(1316,26599578080260235488083990),(1317,3383639),(1318,3088727),(1319,10588822942266880737311),(1320,151046518514938761147261861910),(1321,15101296673),(1322,1117010367546572857),(1323,9150593984536427307062),(1324,2892119),(1325,3514655),(1326,599234011929354486219973337177),(1327,1932097572630560800),(1328,14315123807345938333762),(1329,1121530462130905259),(1330,8634116681719883620556),(1331,136905506963634),(1332,1094504467595583658),(1333,19647258394225192422604814),(1334,3383631),(1335,279803768576604378913216659487),(1336,118211393167502),(1337,16174915760),(1338,136905507012824),(1339,2744607),(1340,2941271),(1341,86748544669725463517855769),(1342,1917114),(1343,1090003616613032137),(1344,13208413754460270542886),(1345,19647110820264355939139598),(1346,1117015867454570701),(1347,14508844000472858901004302),(1348,118211795427475),(1349,16174620839),(1350,132505715417264),(1351,3481969),(1352,133053457252382),(1353,9150675060877478756552),(1354,129206173802669),(1355,1090003616747077833),(1356,127007485706375),(1357,118211392684167),(1358,136351858475181),(1359,1035877396009836583),(1360,1035927975893524519),(1361,7969898772231695442056),(1362,11843318655411645177888),(1363,2028404384168011861222355525255174),(1364,1693488165703065656),(1365,6862832853051513225232),(1366,13872496542762679066649),(1367,19647258394225192691040270),(1368,36573843362457421347078166),(1369,136349642858551),(1370,1094503917571096746),(1371,13872496542762075086873),(1372,13208332681418425950255),(1373,15839232117),(1374,129207784038539),(1375,299601136617913825975664427040),(1376,96718529974000387191210001),(1377,13872496541113814548536),(1378,132506923581610),(1379,74962034905761082697318552),(1380,1121498023584948377),(1381,86748544669726013273866272),(1382,134156593750236),(1383,711635265403674654),(1385,19647258430258388293386262),(1386,15839494325),(1387,132506990731465),(1388,1117025764334076084),(1389,1693488158186602552),(1390,1612416766616289350),(1391,9150666051479267909830),(1392,7416487435123968778406),(1393,1080959577744744497),(1394,1080965627274182828),(1395,3023191),(1396,124527476532683174983434272),(1397,127007486189710),(1398,8892393622247847714960),(1399,8486470663288824971407),(1400,8486470663288824971398),(1401,972895730905194646),(1402,1013428127551529110),(1403,289712427268365160154757873716),(1404,1013428127551553686),(1405,3449191),(1406,1040449725315760270),(1407,118211594215559),(1408,121510599164104),(1409,118211393175753),(1410,123709622509772),(1411,851282596235452572),(1412,15704965174),(1413,136904298930380),(1414,119311240364231),(1415,8707628864760642625600),(1416,8154433776310325674119),(1417,13872496542762007986201),(1418,31435871654542306642878486),(1419,75264524664632913168072911),(1420,9187577558973267247304),(1421,1121523315305160857),(1422,1042418959786412277015595376678),(1423,1094498966211584147),(1424,15839469781),(1425,9187564043225576104141),(1426,29319845722916825407553568),(1427,534843295611012576391082418311),(1428,128658296324187),(1429,133605831188693),(1430,851283144715993232),(1431,132505715466441),(1432,136905573990569),(1433,118211594494102),(1434,6715263390866586460175),(1435,13893189647),(1436,86441553801710807428620317),(1437,8892393606853006991505),(1438,819738700904136727),(1439,14765433011),(1440,29319808829440772280672285),(1441,29319845722898681519357974),(1442,330793012599933601180324400287669960286222),(1444,1099011915513651410),(1445,16926990841650492131688462),(1446,1117025214175748296),(1447,127008761258150),(1448,123709823377553),(1449,29319698144468883111936022),(1450,86441406191734919298015257),(1451,29319698112917294823981070),(1452,133605831123122),(1453,225328966165309991435037286414),(1454,1040449725517127830),(1455,7637843854910693818512),(1456,129207784562893),(1457,123615100291544634567647238),(1458,121510599155912),(1459,29319698112943136233275424),(1460,101250895091998261088796686),(1461,26296202859679909463449626),(1462,16926990841650492131721238),(1463,1103514415360909528),(1464,122407096840658888262115334),(1465,1089975025887764626),(1466,8929309628393336840398),(1467,8855486620551492485288),(1468,26599578134303431016497166),(1469,29319698112917294823981078),(1470,13577312604388730871887),(1471,26599578080272879938953242),(1472,132505916514461),(1473,13893189703),(1474,1085494518957400233),(1475,12987052816778052313120),(1476,40546382714877364928629657437309501462),(1477,7416487435122425118868),(1478,968390481808662663),(1479,8855364996965891448886),(1481,15938405764483546472462),(1482,9187559541275551695048),(1483,14362001441),(1484,16376537261),(1485,55616491349509745386070151),(1486,13893189767),(1487,11437373169657520209951),(1488,616567590146598210915469172888),(1489,289712427268365146958739079202),(1490,123709890961623),(1491,871610736541923756916582121486),(1492,136903761952921),(1494,932356186828955787),(1495,7896161342680993431751),(1496,8486475169637500305608),(1497,225319595993957697289051152398),(1498,1053960524197888201),(1499,111225344855148633803726895),(1500,1585386372356341792),(1501,1499200),(1502,36573843362462369485094944),(1503,136904298954967),(1504,4868313148474759945618195741835400),(1505,13208413754460270772294),(1506,1085496717242679497),(1507,123705796829337),(1508,14362599510),(1509,123709488201888),(1510,1121529913046130869),(1511,1058472370632253645),(1512,8966198612391372693708),(1513,9187573055373639614631),(1514,65288783476248604570755208),(1515,132506923507916),(1517,133606502310101),(1518,8634040080387332194393),(1519,132506990280809),(1520,134156258123976),(1521,279805884750272098667825020966),(1522,851278747542053002),(1523,10551893412126692425745),(1524,1040450275608510671),(1525,1094503917571219669),(1526,96718234826095207838384153),(1527,119311374639250),(1528,128657290551497),(1529,128656753656006),(1530,1035945575864393792),(1531,1099010266179010764),(1532,596752388752150814567853006993),(1533,1292595222710714416),(1534,1099011914909532372),(1535,123708816728209),(1536,1053937981860438159),(1537,299615645461891771489036132384),(1538,72846488039968136470396960),(1539,1044962122311000233),(1540,7261706826296608980219839304622159),(1541,102265051635847),(1542,13097638680886774136866),(1543,57126209611323005865492512),(1544,26599578134303431016529945),(1545,8117409653533988520083),(1547,8117414157133615882380),(1549,129207381868717),(1550,134155184070813),(1551,111229292818681574258958384),(1552,129207381745837),(1553,1085496717980844236),(1556,103673506144330821719752736),(1558,14765400237),(1559,34155991687204313848217632),(1560,132506923532469),(1562,118211594018951),(1563,1062978719844114637),(1564,136903963140277),(1565,29319845722916825407553565),(1566,1121529913046163637),(1567,14462706746241732370438),(1568,132506990387373),(1569,129206509478086),(1570,827042477460455760500823244872),(1571,972895731106177177),(1572,14832697501),(1573,129755795390621),(1574,136905372410025),(1577,134155184021661),(1578,1085494518957662409),(1579,1612416766616059942),(1580,7600878300365559554063),(1582,132506990485703),(1583,10551947455322220896270),(1584,1441249191900151840),(1585,1094504467595583690),(1586,133605831139541),(1587,133605830860978),(1588,4868332964280395761704454691864623),(1589,8264934055531237351455),(1590,968387732895309959),(1591,1504313881341321230),(1592,134156593365165),(1594,133605830910133),(1595,1067481768171782315),(1598,118211392708743),(1601,797232803033186448),(1602,1103514961828012178),(1603,1035947225669820618),(1604,972895730300936330),(1606,616567590700050082070049243310),(1607,851275998628765834),(1608,571996609764109550677863374870),(1610,16376365229),(1611,1589806406348177440),(1612,12987016787981637378080),(1613,1121529911972421813),(1614,1058462474557808840),(1615,8670987639222433071242),(1616,1121528264047395029),(1617,16174669997),(1618,13892935819),(1619,129207784562827),(1620,98416425255046),(1621,1302574),(1622,112736502093620529255030818),(1623,10551929453568162258958),(1624,8966135548799832473746),(1629,129206508961931),(1631,1008919576832491553),(1632,1040450824827379878),(1633,968361341193633816),(1634,129206509478030),(1635,1040455773166624934),(1636,1040449725651321031),(1637,69823804979453883109982342),(1638,1099001468609331356),(1639,11031603344631304355874),(1640,127008023109774),(1641,977399330801049742),(1642,70126220865746935122444374),(1643,128107534688406),(1644,1445686270402904102),(1646,9187577545776375971992),(1647,127008760782983),(1648,1040450275608436886),(1649,8486511180284925698087),(1651,127007485845639),(1653,1035947225669755014),(1655,129207784546474),(1656,4178636939804741314811721683304474),(1658,927828394320977935),(1659,12322888959833724805134),(1660,13577312602188029632529),(1662,255042247670909137507758366745),(1663,12617969311018801094687),(1664,279805581116675472230868787222),(1665,9150666051479267508390),(1666,160949132097932079029763121166),(1667,8707921672960638042284),(1668,26296202859679909463449614),(1669,12322934001327489499150),(1670,255035295351214087569393582094),(1671,927828388952268815),(1672,1089970077414260850),(1673,837768498281513018),(1674,1008925627905581208),(1675,73450951463264431780536494),(1676,98967590600768),(1677,36574286124867380446691360),(1678,132505715441850),(1679,73450914551752541345202310),(1680,1094503917571063974),(1681,1035945567341568064),(1682,1094503917638443174),(1683,1860043827621675046),(1684,121510397894802),(1685,65289410570967669760229511),(1686,129207784399021),(1688,132506923172013),(1689,1116976276981891161),(1690,36574175471427282584936465),(1692,29319845682389375690997777),(1693,132506923630768),(1694,9150675058121249792105),(1695,73450730012249808406995078),(1696,136905507045564),(1697,7600878270131204579382),(1698,2028466291749516073564784185065478),(1699,1099010266178748588),(1700,65289927304997659861041304),(1701,12987016787981905813536),(1702,133605831221461),(1703,13577348635934797389872),(1704,111225640025577860217970735),(1705,1085494518957547689),(1706,8892141388778314014750),(1707,133605830647955),(1708,16241639454),(1710,15704768542),(1711,136905036882101),(1713,134156593750204),(1714,1008889889078911009),(1715,1121515618388508818),(1716,1094503917571219657),(1718,1117025764669620397),(1719,124806650757288),(1720,98967590600871),(1721,8929151952371149840465),(1722,9150548930945954291766),(1723,13872496542763753201720),(1724,123615100178952994481725446),(1725,1400667318371532822),(1727,12618036865013211848726),(1728,8782877617357913024862267493269518),(1729,13208413754460270772262),(1730,8486430102296889712670),(1731,4464580488031405129753),(1732,1121521114201645228),(1735,98967590625448),(1736,8486430115490425069607),(1737,85765866643483),(1738,136905507012792),(1739,963853886832238615),(1740,1008905284121591904),(1745,9150620988537844391975),(1746,12322780866295170981919),(1747,100949106358957323512569887),(1748,11437373169657520111647),(1749,299615645646426766220542205984),(1750,15705309280),(1751,255041945144283802426570653710),(1752,11806425149670160719904),(1753,11806208974138932191257),(1754,968367938397724810),(1756,8265069139324829949967),(1757,23878056036510077672480790),(1759,2398328957001978265617),(1760,86441110935733452277014553),(1761,9150688561780017922200),(1762,123708548309145),(1763,14362820694),(1764,10551749296938616569873),(1766,34348054096390127696811677979410665516806558728220),(1767,16242098262),(1768,2373324208112046637570627813646370),(1769,747805852612901954708832616486),(1770,123617129618052973334986786),(1772,1040455772965273766),(1773,1982647),(1774,127007485730951),(1776,8523413693231168536719),(1777,1067482318196007054),(1778,129206509478058),(1779,1085496716705767594),(1782,1094498968627724434),(1784,16174678189),(1785,1022632166377712273343293677590),(1786,10588723865274101784601),(1787,1121523864255791257),(1790,136905506914492),(1791,299615645461932311582263738393),(1792,132505983983792),(1793,132507057684680),(1794,1121529913650503862),(1795,75264155630643103404998742),(1796,1360184397399375886),(1797,122406174417886809864421391),(1798,133605428469948),(1799,16175161520),(1800,9039999101135031689382),(1801,1058472920522350799),(1803,129206173704365),(1804,8892294512816187121750),(1805,15839207605),(1806,1121529910496002205),(1807,1094503917570941109),(1808,113652751966364216383176756),(1811,123709823328401),(1812,65288746582760457151651976),(1813,11142189240628413808657),(1814,11806461178467179749408),(1815,9150404801458388541468),(1817,14206428078128464511811598),(1818,14508844000472858901004305),(1821,2398346971400487747601),(1822,108202661326189092844003375),(1824,1121530461325557913),(1825,12987052816778924843040),(1826,1002758937318736161087940681743),(1827,1116946039942357079),(1828,26296534923593984359268377),(1829,75264635291046463315312792),(1831,279800745413397015364444094489),(1832,10551893420373096783894),(1834,136903694655641),(1835,1982698),(1836,1982528),(1839,1058470171474780360),(1841,129206375235754),(1843,136126905203972540194504757103782497804303),(1844,1445717610041507888),(1845,15705227350),(1851,16242032718),(1854,1916992),(1855,23878683284360327426474001),(1856,9150404794861318774800),(1857,792356585258722879859044245536),(1858,465499610504731267044357824544),(1859,927820692370874383),(1860,279807093454708262015361998880),(1862,1080949679992332315),(1864,247606446115881701447854997532),(1866,16108044400),(1867,123314123386407213708361757),(1868,15704752156),(1869,11806208971939774726173),(1870,1916995),(1873,12483428368),(1874,31435871654537908059422734),(1875,4316911943906366947368),(1876,1523776),(1877,7600743148397011410975),(1878,1085497268139008167),(1879,963870381855465495),(1881,240186664156269352916145717279),(1882,2028401911008532970001525452849180),(1883,8117346603139205382289),(1884,86871888846983),(1885,134702188298408),(1886,837749804301860955),(1887,102264380407942),(1888,6863008500583537827867),(1889,66498483964537087903039633),(1890,55617266144289887205113992),(1891,8117382631936224346265),(1893,132506654679185),(1894,8264983604474263158880),(1897,134156191015117),(1898,16376242364),(1899,113643491624268673533354039),(1901,113813078196363),(1902,1121530463137374361),(1905,8486322008206566809616),(1908,65288783422209257534333078),(1910,1035914782559707169),(1911,98967926169768),(1912,128105185681579),(1913,931005871798895159290219675704),(1915,128655343992862),(1916,16644915320),(1917,15705358438),(1918,1094492369276207272),(1919,7600896314764337471503),(1921,75264635291042613279785112),(1922,995413728840712342),(1923,83569393541151),(1924,1982650),(1925,711652310518341665),(1926,12483493912),(1927,16241590296),(1928,98967590600794),(1929,8855473044873370263623),(1930,9150512885652569923662),(1931,9150422813660022513722),(1932,15704997952),(1933,1094503917571096749),(1935,927820694115704847),(1936,8855139800492855271457),(1938,8892389113697733558444),(1940,9150593986187239162008),(1941,8929151952371149709393),(1942,1058470170803527819),(1943,1094498968694874259),(1944,13825949774),(1945,8892384612848831684784),(1946,837701418608730139),(1947,837755296490446875),(1949,8855401009271242760281),(1950,10469466140),(1951,9150512881256066572303),(1952,111230326070529735120338992),(1953,130304208887976),(1954,10551947454772330766350),(1955,36574286196933771584536624),(1956,8486466127797655748697),(1957,9150666047630171045977),(1958,9150593984536695742522),(1959,13208765039629923311714),(1960,299615645461891771488432029721),(1961,86871619936289),(1962,554650336165769160998196961416),(1963,102265185378337),(1964,837753100084658209),(1965,8892389113697934983342),(1966,129206508986507),(1968,6494015106405159256204),(1969,837753101695328313),(1971,1117025214175805640),(1972,34154552733070276633559054),(1973,1085496712611577990),(1974,9150670556728431075526),(1975,129206509101195),(1976,8523368657784717525126),(1977,13577312604388730609711),(1978,34155991687204313848086545),(1980,586820152796741659992583954464),(1981,1013431426623332551),(1982,932347389125427371),(1983,9187573042174869315735),(1985,7600743172038122463310),(1986,74962256293707713464123530),(1988,596758430023414470365864525849),(1992,1013430876934234265),(1993,534854175943384603354314457224),(1997,118761685377159),(1999,1053965465220816927),(2000,86867928891425),(2002,1053965468711075873),(2003,711654509071835169),(2005,123155906248737),(2006,1085466478122246234),(2007,9150670554528803823816),(2008,1085496717645291693),(2011,71335294236807155785498762),(2012,1080977166776877137),(2015,968386083560824967),(2017,1916987),(2018,16926990787607296603275286),(2019,65289927079803932852248712),(2023,1022419930287661190),(2025,1044962120432033961),(2026,6715299469140554866704),(2028,8855473083357954695207),(2029,72544035498842526474166311),(2031,75264487744115471537578184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a435986b71c0d 0x8d44978049077e 0x7c0108bc910b6 0xd4c36d401f91e2) (w 0x371c200801e8043 0x96c3468d46803f 0x34e14885f48093 0x15a211acba90d5d)) (q (w 0x8c45e3434f8a12 0xc242f389a686e3 0x12ea1bac6590caa 0x18dc73543bf8162) (w 0x35e2261c6c9093f 0x13ae0f781f10272 0x127c276cb9706e9 0x29543048d94893f))) (q (q (w 0x373c00f89330726 0x24dc52a84ec89f7 0x190c6388d410cf6 0x373c00f893307ea) (w 0x127a276cdc711e2 0x19ec340893714aa 0x23c46e7801f1266 0xc8e2818322893f)) (q (w 0x7c499849f0985 0x195c5468e02893f 0x29d433a829f0a02 0x130e34086091b2a) (w 0xa7c2facd3b1cd5 0x19745a289288c13 0x24cc30485f51c32 0x100c42d8dcf003e)))) (q (q (q (w 0xfdc41d84011152 0x13b46e383f11106 0x1b9c49745f5893e 0x24dc2fa85e70bfe) (w 0x13ec209874f0986 0xf7c1f883d31106 0x100445484ed093e 0x24cc4618b9711e2)) (q (w 0x7e6e38dcf003e 0x127e3a585bb1a4d 0x374c1cc823f199d 0x13b6133841713ca) (w 0x13ee4698ac31195 0x12e425d846916c9 0x253410988fc8beb 0x6bc0d8879c8c13))) (q (q (w 0x18ee4c084128c3f 0x2172324cfa711e5 0x136e26d851f1d5e 0x195e475839d11a9) (w 0x19764a081a911cd 0x23fc4b7839d13d1 0x3c1c47a46a391a2 0x1ae635c88de8dcf)) (q (w 0xa4a375c31505e1 0x34f401546f397ae 0x259c12e8a5d12c2 0x298438c87170a72) (w 0x117c4ac89130a82 0x25bc2648925099e 0xb7431282c48057 0x137a162c307194a))))) (q (q (q (q (w 0xc1e28f852109de 0x234226fc639162d 0x494434813d1bb6 0x7c44d944ef926a) (w 0x147c21784bb0112 0x28ac4be8a4b09de 0x16a2277c9350a66 0x2eda380ca2b14ba)) (q (w 0x9f42f146e58dca 0x29b4637862c8e2f 0x36c473f874b055a 0x18aa39bc6cd07be) (w 0x24d23afc6cd05b6 0xa0c16247fd99a2 0x196c32c84b90976 0xa0e20283270166))) (q (q (w 0x2aba162c13d0ff9 0x10523feca0b0796 0xf241e8881f92fe 0x7ba418c0a10ffa) (w 0x20ee04784d317f6 0x13240f78a770be1 0x20c22f8ca2b0142 0x1b946d84831862a)) (q (w 0x216e64283dc8dcb 0x170c054843f1309 0x24942428f2d0972 0x18cc31b896b1d12) (w 0xf744a78c850d92 0xafc2bf8c490b2e 0xffc47f8e5709b2 0x6c420088b7024a)))) (q (q (q (w 0x4c0068a2b07ee 0x12c0c744d99e12 0x383c1518a129103 0x34443598f109107) (w 0x217475789709153 0x3cac5d348c38ffe 0x1e6a47fc6b31cee 0x28418a8d4b00ae)) (q (w 0xffc5238374922f 0x357c364896f0cf6 0x383c1948d1107e2 0x1ddc3cd88ff1106) (w 0x225c784864700ae 0x28435989591226 0x396472b86371cee 0x7bc2bd8d0a91ff))) (q (q (w 0x1e6c3c889df14da 0x1acc47f896b1a96 0x234247fce770142 0x24ae5f6892587fe) (w 0x15f40e084f30226 0xac4002806300b2 0x1b6412787210dea 0x105c1f382cb0516)) (q (w 0x1e2c381874b082a 0x15c17a870712fa 0x185c78483c518be 0x256448988971cae) (w 0x211c102819d0c8e 0x149c49241138d66 0xbbc40481871e1e 0x7063238f09011e)))))) (q (q (q (q (q (w 0x70462f89ef0225 0x211c102857f12d6 0x2b12089c6b30b2e 0x70651d8a1314fe) (w 0x27940448aeb12c1 0xbbc0f844f385e6 0x4946ac812b067e 0x26bc4be864709e6)) (q (w 0x25ac4688bed0e96 0x2a42177ce571426 0xe6c68244f38142 0x12b42bd8a0a925b) (w 0x49c2d88d730226 0x1ddc496882b142e 0x13cc0928d5900ae 0x3c242138a9712d6))) (q (q (w 0x256448988971cae 0x1acc5158e770c8e 0x25f41f28d5889e7 0x3c3c5f6874b024a) (w 0x2a4c44a856312d6 0x56c0788847085a 0x395c2798a3b0b62 0x27fa1f2c6b31456)) (q (w 0x3c420a842d07be 0x1562279ce570c8e 0x21a44b58b511ae6 0x22a47878b551106) (w 0x18f461c856312fa 0x10b4549874b0ea2 0x24d472c80f109e6 0x28ec61085b10c36)))) (q (q (q (w 0x28ac73b8e571e12 0x234417783e489e7 0x28ac4a18f0907fe 0xf962b08f0f08de) (w 0xf942acc401116d 0x2ecc42343e59e12 0x186e0478a0a8ac3 0x186a434c4011e11)) (q (w 0x120405e48958226 0x3c4279842d1526 0x282a05ece5707ca 0x24aa078c19d0226) (w 0x320c70741139456 0xbba0e0c1c11106 0x12ec787846b07fe 0x2844048e77030e))) (q (q (w 0x67407888950112 0x191c51589431e12 0x16c42cb88471476 0x3c672c89b3017a) (w 0x28ec5ba8b3b0381 0x18dc05e85b10b72 0xbac72b8e5901e2 0x249205ecf090ab2)) (q (w 0xe7455f40f18736 0x30844418d108383 0x25aa177ce571e12 0xf9631986370c9e) (w 0x2a3c20a83df0d9a 0x16ac3cd87950eaa 0x4a42c286471cae 0x26cc109894310d2))))) (q (q (q (q (w 0x20aa279c0bd129e 0x2fb435183931bee 0x25822acc8d1082e 0x179416286d90bda) (w 0x25f462f81ed0112 0x225c2f385590e96 0x23440ce89591226 0x25822acc3e907ce)) (q (w 0x13b40f68089058a 0x1d5437489df00ae 0xfa42ac864d0f92 0x225c30b83c507ce) (w 0x67432389591226 0x250c109858511fe 0xffc46880bd129e 0x18dc4b586331e12))) (q (q (w 0x13e453042c59cae 0x1c0c62f81c30bca 0x2c943a5874d12fa 0x133c26882c51b62) (w 0x225c72b863712d6 0x84c32389591226 0x67405e894f0b0a 0x3c241ff88d11286)) (q (w 0x170c4dd8b248387 0x2b5431583df1a22 0x3c2461081c30d9a 0x161447f8de50c8e) (w 0x253c4d989430426 0x395c4348129017a 0x112c49a41c389e6 0x15f404485190976)))) (q (q (q (w 0x25f43c381ef03da 0x642162cb9d08ee 0xc449a884f045e 0x12ec404844b0076) (w 0xbd2276c089011e 0x1c2c1f6872d0516 0x13b450581ef0596 0x1d2c20b839306b2)) (q (w 0x225c78483c5058a 0x23fc423864712b2 0x2f44a789430426 0x65409e842f1492) (w 0x2bc1ee89350976 0xfdc3cc8c8513b6 0x253c4a1821311fe 0x234442384d9017a))) (q (q (w 0x3c3a145cf0907fe 0x304c49a822f0e1e 0x32a408680ff0a5a 0xa2c00781af07ba) (w 0x18dc4b584d31012 0xfdc72b86cd0d96 0x4a40ad84d91e12 0x26cc109894310d2)) (q (w 0x70c42380bd129e 0xb161f28e568517 0x16ac3ca8a8f0d9a 0x21a409486470516) (w 0x2f44a789b30426 0x3c240e1884707ee 0x13408c88a88517 0x20ac1178191031a))))))) (q (q (q (q (q (q (w 0x7b42d6812302da 0x28a40ad83931012 0x1f1c458883b13be 0x18dc162896b0f92) (w 0x395c61086cd0c66 0x84c43481290c8e 0xfdc05e894f1366 0x5b678481c3108e)) (q (w 0x1834027844108e9 0x1a3c2168d110f32 0xf9608d8119022e 0x1e6459380dd1781) (w 0xf9460981df03ca 0x1b4206ec3f7045e 0x7bc07680950136 0x1d2c3a7897d0df6))) (q (q (w 0x37478780f10226 0x56c73b880914c2 0x17c426984d109b2 0x1b2c31e863712d6) (w 0x225c72b8c210d9a 0x4a432389591226 0x253c4d9821310d2 0x3c678483f7017a)) (q (w 0x160c2c0816d0b42 0x2f44a789430aea 0x24d20adc1c3108e 0x374216884f0186) (w 0x134c01588090d16 0x1b34365863712d6 0x25ec51485ab1842 0x2c9426c874b0ea6)))) (q (q (q (w 0xa2c6f2841506aa 0x211c1fb815b11fe 0x395c30b8f090386 0x21a409486471286) (w 0x2f44a789b30426 0xa1406d8ae08187 0x12e425a842d0e3e 0x189406e868b173a)) (q (w 0x13436686cb0c7a 0x1ca441583df1592 0x26ec4b08267067e 0x30e41ff8d1111a2) (w 0xafc15681290c8e 0x25ac78480c3056e 0x26cc10988691cae 0x37629980bd129e))) (q (q (w 0x1d5463e814b0d45 0x14e452e87ad126a 0x185c06e896f0056 0x395c26988090252) (w 0x21a44b584c91cee 0x2f44a789b30426 0x1b340448de281bb 0x2c943cd83df00ae)) (q (w 0x211a0a5c2130b52 0x15d42c0858501e2 0x132473b80dd0296 0x225c72b896b099e) (w 0x191c4a189591226 0x253c4d988690252 0xbba06ec0c3017a 0x37606e8e571862))))) (q (q (q (q (w 0xb142c289930d99 0x3c243cd87c90b56 0x21a409486471286 0x2f44a789b30426) (w 0x378c36640dd81ba 0x22405083df1cee 0x3743aa8057082a 0x191c4d982130186)) (q (w 0x225c72b88690252 0x2f44a789591226 0x191c72c40c39cb2 0x37678484010252) (w 0x16ac3ca8a8f0589 0x30c2bf80bd129e 0x73c2b040f181ba 0x12e404480b11ab2))) (q (q (w 0x39dc07884d31012 0x18dc312896b1d12 0x250c72b8f090c66 0x30c2bf80bd129e) (w 0x52e156812901ba 0x67424b8b371415 0x23fc0e788470b3a 0x253c4a18e571e12)) (q (w 0x4a406e857f017a 0x30c364850f055a 0x52c0adcf091522 0x3c242008e590297) (w 0x70e1ff86a282db 0x383c4b58b310055 0x14cc4bd8a290b56 0x1054592874b0ea6)))) (q (q (q (w 0x1b0c72c81cf9a22 0xadc0b683df07e2 0x15fc05e894f0c2e 0x3c2472b80c301ba) (w 0xfd436181ce82db 0x395c30b8f0907be 0x30c2bf80bd129e 0x13bc3c841cf81ba)) (q (w 0x77e2bf85491772 0x170c21f860508e9 0x143c315842d00a2 0x253c0ef8b310d7e) (w 0x395c6f280c3017a 0x28a401585a880a3 0xae3a5875312f6 0x202473b80510386))) (q (q (w 0x25ac68884d30992 0x253c30b8e0f0106 0x1004094857f017a 0x5b47848e570186) (w 0xb5c14a83ec8107 0x383c4b5864f0ca2 0x105c2ce8359037a 0x2a3c24b850f082a)) (q (w 0x1e5431686c90eaa 0x20c2d580f10f36 0x3c241e28e57039e 0x2f44a78959112e) (w 0x5b406e80c30afe 0x73e6af81c28107 0x2f44a780f1057a 0xfc4200812901ba)))))) (q (q (q (q (q (w 0x1afc72040f19e12 0x73c35183931056 0x4a406e84170226 0x3c24061840107fe) (w 0x3c42648e771bca 0x395c05e894f0106 0x179c353411382da 0x357c5dc86330c9a)) (q (w 0xac5478a290d1a 0x3c408987510ea6 0x2f44a78e570c2e 0x20c06e80c30afe) (w 0x396472b855b1e12 0xfc44418d8e8107 0x395c31b8f0902b6 0x1c041ce8c9681e3))) (q (q (w 0xa4c1ff896f11a2 0x250c78488ff094a 0x3742bf80bd129e 0x2b142e181291cb2) (w 0x18dc316849717ae 0x3c45488e570186 0x11dc69c40f19e12 0x3ec470b88090de6)) (q (w 0x3c41fa83291ada 0x2f44a78e571e12 0x4a404180c30afe 0x10fc6ee871681e3) (w 0xffc31585c30c02 0x10b42018d5911fe 0x1b24316850f092e 0xfd415b87e70c7e)))) (q (q (q (w 0x250c72b8f0904ae 0x30c2bf80bd129e 0x20c07883310252 0x250c02888fe8227) (w 0x30c2bf80bd129e 0xcbc0a583310252 0x396404180f10226 0x1aba028cf091522)) (q (w 0xf7c3618b250a66 0x15fc05e894f00a2 0xa8c57280dd0186 0x39640788113065e) (w 0xac52f40518106 0x25ac02881c30ea6 0x185c784812901e2 0x15fc05e894f1cae))) (q (q (w 0x28ac78484010186 0x1460c389388057 0x20e36082351e81 0x3c241f883f51151) (w 0xa641c2827c817b 0x178c2e140c3806a 0x1a8450784b30c56 0x18fc36686c90c5a)) (q (w 0x2f445483bd056e 0x1ef206ece571e12 0x335449e40f18416 0x18cc7d083331a12) (w 0x61c4a28ad91272 0x3140788f0f0772 0x100c1e98d59017e 0x396404481291e12))))) (q (q (q (q (w 0x3c4628393066a 0xa7c1538d3b1282 0x30c1a6801301ba 0x1acc72b836310d2) (w 0x2d7449e40c38056 0x3da45a582671d5e 0x28e449c40dd918a 0x374089c1ff1f42)) (q (w 0x356406280f11e1e 0x396404488690252 0x37601586b3118a 0x30a0a5cd3b1281) (w 0x29aa061cf0907fe 0x24e20adca1d06f2 0x8bc11887ff0422 0x14242d78ccc82db))) (q (q (w 0x63c299816d167e 0x15c787879b0312 0x2214483893b125a 0x1acc46280c30112) (w 0x32145b98d590056 0xcc6ed834d06ce 0x4a472c8315005a 0xe6c078402d90d2)) (q (w 0x6342388b0081e3 0x3c14494416d8312 0xe742f18d091716 0x1aa455e89450b86) (w 0x9f43e4864d0bce 0x7fc0168057110e 0x2214483893b02da 0x35640788f0f0186)))) (q (q (q (w 0x9640448335118a 0x358c4a0831506ce 0x4a472c802b0d66 0x18cc1a68b3f10d2) (w 0x2dcc64286c90c7a 0x1922016ce571bb6 0xe745a581ff03b6 0x1b403286ab128a)) (q (w 0xcc0b18887135a 0x1b2431e802d0246 0x3c478780c31cae 0xac35988c51ab2) (w 0x2dcc0448e59066a 0x376c1a68367190a 0x63c06b818c805b 0x25141ce80dc81af))) (q (q (w 0x35c5eb8ba91282 0x3fc05f80c51bca 0x3c009810d020a 0x35640788f0f005a) (w 0x396404488691cae 0x376c46280c3066a 0x3c24201802b0d66 0x3aba016cf0907b6)) (q (w 0xafc12383ff1166 0x25740ca812307ba 0xac3598e571416 0xb404488690252) (w 0x14602887fe8187 0x82c1078fa11e1e 0x396401586b301bb 0x30c78441059ab2)))))))) (q (q (q (q (q (q (q (w 0x2a0c75a8a1c8187 0x28d401988b31d5e 0x224442893b037a 0xf7403681b3118a) (w 0x30e1ff80c3055a 0xac3598f09078a 0x396418a8d59005a 0x5b608288690252)) (q (w 0x12c40e1c4c108fd 0x118451b843b1cee 0x221c327864d00e2 0x99c45982cd127a) (w 0x231475782b1027a 0x1d9c3b683ff0e4e 0x3cc0308d790dba 0x48c014897d03de))) (q (q (w 0x29ac557883d0e96 0xf7c1fb8db1143a 0x15c3bb87c902da 0x3c241e28315020a) (w 0x241c49d8e570c2e 0x4a401586b3110a 0x356472c808910d2 0x395c44180bc8053)) (q (w 0x383c18480c281e7 0x396478483c501e6 0xa44a08d59005a 0x41472b802b0d66) (w 0x30e0d781da8053 0xdd41ff839d1189 0x19ec1b980c31f4e 0x2f46af8d63128a)))) (q (q (q (w 0xcac06a8fad01b6 0x1acc78486370cb2 0x4c05f8e590056 0x395c4348029001e) (w 0x26b41568de48187 0x24f44d7897705e6 0x27a475782670e96 0x31472b8a831ed2)) (q (w 0x3c3c014800f0026 0xc546ac88c5125a 0xac35980c31282 0x396404488690252) (w 0x3abc2ab80d681e7 0x155c51041058246 0x4160918eaf020a 0x3f40818ba901ad))) (q (q (w 0x257415683dd1bca 0x25140ad83df020a 0x24b41c9839d1e1e 0x3c241ff88c501e6) (w 0x356401680891cae 0x3c00980c5017e 0x30c4a083150052 0x4a472c802b0d66)) (q (w 0x1acc6ac80dd10d2 0x3c242018e590056 0x18dc32789408053 0x12b423b862d0c66) (w 0xb601586b31cae 0x30e1068d331685 0xdd206bc5e91629 0x357c4a280f3873a))))) (q (q (q (q (w 0x3e842cb893881fb 0x189c25c41058c92 0x28449e8e770bc2 0x1acc72b82f313ca) (w 0xa443481290056 0x5b615681251ab2 0x2ea42d4857f13fd 0x61c35689390a66)) (q (w 0x2fb41ce8f0f128a 0xac3598e57082e 0x28a472c88690252 0x73e4d7874b0e5e) (w 0x19247d08a231271 0x2c3435641df83fe 0x24f2108c6a90d16 0x18cc3108dab0bc2))) (q (q (w 0x8444a28ad9073a 0x8466f284b90976 0x15c3bb87c90059 0x241c49d80a10992) (w 0x4a401586b3110a 0x39640928d5910d2 0x8461088e768517 0xa40948e570516)) (q (w 0x73c0b681851cb2 0xcc4572812503be 0xa5c01586b31282 0xc24434832f0546) (w 0x24b405082108517 0xa2c49c81871e1e 0xa8c14b81cf02da 0x4a472b8ae5065e)))) (q (q (q (w 0xc2472c8d590052 0x1acc4a0812503be 0x21a419881850056 0x4c039885a82db) (w 0x170c2168aeb141e 0x1b24315850f092e 0xadc31f8c2d1c2e 0xa472b8f0902da)) (q (w 0x1ce01586b3118a 0x10b207ec0fd1f59 0x220c54b832d1f62 0x170a0b6c8691cae) (w 0x284c57684bb0bb6 0x143c33d80fd02da 0x1cc31b86cd1ac6 0xa472b8f0903be))) (q (q (w 0x1acc4628e59024a 0x220c72b40738056 0x1db4031847e81fb 0x3346d284c10396) (w 0x25040e18da480c7 0xb42f180fd085e 0x99c1568061127a 0x29ac55781ef0eda)) (q (w 0x395c30b80a1019a 0x21a40948885120e 0xa5c15188c51ab2 0x1d2c536897d017a) (w 0x3e9c20a8751151e 0xac3598f0907ee 0x1cc1ef8309024a 0x286475740cd9cb2)))))) (q (q (q (q (q (w 0x199431983811e82 0xab4562862b1e1e 0x27942e185270bb2 0x21a409485cf04ce) (w 0xa8c14f88c51ab2 0x25ec0db89af017a 0x10543a88a8f0e96 0x1acc78483f71f4e)) (q (w 0xf7c18481250056 0x3f672b8e5900e6 0x3c3c1ce8b1b1289 0x14cc3338e49173e) (w 0x112409e84db0a42 0x10bc07e893d1406 0x6dc05e88c51ab2 0x3e9c20a874b1496))) (q (q (w 0xac3598f0907ee 0x1cc1ef8309024a 0x3f60668e771cb2 0x2b1431586330105) (w 0x149c1568f0f1bca 0x170c49e826713ca 0x33473b80fd0bc6 0x1d2c3a889af151e)) (q (w 0xa7c1518297082a 0xf7c1fb80bd1f4e 0x395c784830900e6 0x4946ac88690252) (w 0xac35988c51cb2 0x3abc71a87fe80e7 0xee41558a19009a 0x3c4434686a88107)))) (q (q (q (w 0xce4705824f058e 0x2a1c1c083950732 0x28644948eaf1b52 0x231444289071276) (w 0xedc61c81050d66 0x1ffa066c6b31e22 0x20c155820f009a 0x34b406640fd8772)) (q (w 0x1a3431e8234819b 0x3320b6c3b71abe 0x3c3c18a85cf0b86 0x1cc69d8941067e) (w 0x4a413381251ab2 0x1acc4628e5910d2 0x3367848e570056 0x99c05089871c79))) (q (q (w 0x73e25d8e768387 0x3abc1c086650386 0x3341dc8a191252 0x250418a833f1e1e) (w 0x35640148e571a76 0x99c0398e59024a 0x1acc46288690252 0xe6c1bf40cd8056)) (q (w 0x7c2108c12b0387 0x1ba44ef82f5081e 0xdfc33285d50f5a 0x14ba11ac2670702) (w 0x48c757828b8aae 0x12ec73b80a1046a 0x3342f382111e1e 0x39640928d590052))))) (q (q (q (q (w 0x2314434812904ce 0x3c3a066c02b0d66 0x48c757812b0516 0x1acc46281251ab2) (w 0x39440e742118056 0xac35989391f42 0x356401488690252 0x3343a08a5b024a)) (q (w 0x83c3ac42358422 0x1ffc0c382348517 0x1d0452d82110516 0x4946ac8e59019a) (w 0xac35988690252 0x8467078940819b 0x395c0668f0f067e 0x1cc72c81251ab2))) (q (q (w 0x2314434812904ce 0x842066c02b0d66 0x21a40948e5713d2 0x8d601586b31cb2) (w 0x383c3198d511281 0x192408283f70d9a 0x6dc547874b046a 0x395c784837f0e7e)) (q (w 0x4a41338073024a 0x231472c839d10d2 0x14211ac02b0d66 0xf02155c20f1f42) (w 0xade189808f147a 0x52e2f385e90295 0x150c2a084911ccd 0x300c6d58f69185e)))) (q (q (q (w 0x24e47078941062a 0x2214483893b06b6 0x52c133839d0246 0x3abc0958f0f0556) (w 0x395c0668945046a 0x4946ac88690252 0xac35988c51cb2 0x35e42f240cd80e6)) (q (w 0x13ac2c5809b14c2 0x11944be883d1d2e 0x22c4617874b07ee 0x2214483893b13d2) (w 0x22a211ac4f5062a 0x3c3c4a28b1b1872 0x308411a839b073a 0x4a472b8f090afe))) (q (q (w 0x3e8472c8d5910d2 0x14cc01586b3024a 0xe64232873c846b 0x36c43288395073a) (w 0x1e543aa8a8f082e 0x221411a85ab0f36 0x4a472c8315127a 0x1acc0928fa110d2)) (q (w 0x13240e742358056 0x2840e742bd8052 0x16b43cd8057058b 0x24ec7d082bd046a) (w 0x35640148885120e 0x4a472c8315024a 0x1acc46280cd10d2 0x15543f042358056))))))) (q (q (q (q (q (q (w 0x1cdc1568a3b1186 0x18cc25d8e77005a 0x15c3bb87c90c9e 0x24ec0c387ff011e) (w 0x35640148885120e 0x396418a8e57024a 0x33449e88690252 0xac35982351272)) (q (w 0x3c3c162892c805b 0x4946ac8029005a 0x4a472c8315118a 0xb601586b310d2) (w 0x3c3a066c029039d 0x133449687ff030e 0x356401680cd0142 0x4a472c8315024a))) (q (q (w 0x8d449c88c510d2 0x1ffa016c02b0d66 0x83c0828f0f1c4e 0x39640928d590416) (w 0xac35982351272 0x1acc72b8211005a 0x395a016c0730056 0x1aba066c0731c1e)) (q (w 0x2ea4216868b0772 0x2a046f285e7128a 0xab44bd8e770bae 0x29ac394874b0142) (w 0xfdc05e8fa71b62 0x10bc72b8f0907be 0xcfc7878315005a 0x3564434812904ce)))) (q (q (q (w 0x39640668941024a 0x2f601586b3118a 0x251456c839d1ef1 0x397c2ae8ca0839f) (w 0x170c4a08113039e 0x315a089c259127a 0x15c0e780fd0f5a 0x114c05082ab007a)) (q (w 0x395c12c81131cee 0x1cc44289071276 0x3c3c18a802d085e 0x21a40948267067e) (w 0x3344a081251ab2 0x24f405e88c51cb2 0x3c4205ec02b0d66 0xaac4cd40fd9a5a))) (q (q (w 0x10bc1ce8a810f5a 0xcfc7878315005a 0x3564434812904ce 0x39640668941024a) (w 0x44e01586b3118a 0x2f41dc860d1431 0x3c242ab8e5501fa 0xcfc78785c31cae)) (q (w 0x3564434812904ce 0x39640668941024a 0x24f40898945118a 0x3f20e7c02b0d66) (w 0x11040b682850106 0x1cc72b8f0908d6 0xcfc78785c3005a 0x36ec73b8113128a))))) (q (q (q (q (w 0x24f413381cf1d5e 0x3344a08315118a 0x4a472c802b0d66 0x20e0928d5910d2) (w 0x2f4308816d01f9 0x3c3c2e18e571e12 0x21a40948267067e 0x3344a081251ab2)) (q (w 0x44c4a288c51cb2 0x2f601586b3127a 0x7fc10780e70ffd 0x1acc05e846d0106) (w 0x4946ac80290056 0x1ce01680731cb2 0x1d2c5368063105d 0x2e7a031c315082e))) (q (q (w 0x11245018eaf0b8a 0x6dc52580631cee 0x395c30b84170e96 0x4946ac8885120e) (w 0xc54016842f118a 0xac35980cd1282 0x173c43481291cb2 0x3746ac406380e6)) (q (w 0xac3598e59024a 0x2f60c387fe8107 0x20bc26484cd00a1 0x24ec05080570eee) (w 0x4946ac8885120e 0x250418a802d085e 0x3c3c4348129019a 0x396404180630736)))) (q (q (q (w 0x14601586b3118a 0x2c6c35685db01f9 0x33145d440cd9caa 0x25140288e77019a) (w 0xe4c1cd839d1e1e 0xb4039808300c6 0x1acc72b8f09118a 0xa672c80290056)) (q (w 0xa2015c7c90ca1 0x1982014cf0907fe 0x1b32016c7ad0fbe 0x8340e3405182ce) (w 0x82c37340638866 0x1ce7a9882310be 0x1eca041cf3b1299 0x7fc15788af0362))) (q (q (w 0x3760508862819b 0x147a07ec4610bed 0x49629d81138262 0x16e42db8b2f1475) (w 0x139c0ab853082db 0x3aac42c41c78892 0x8464d289e8839f 0x27a211ac5391371)) (q (w 0xad41ee42ab99b2 0x18744f242b587ea 0x390a15ec3151aa2 0x28402b42c58afe) (w 0xc4c0478d0c85df 0x12942a482928667 0x38c0228238869b 0x2bc3f840e381ca)))))) (q (q (q (q (q (w 0xf742008c7681cb 0x24c45ee851c86ab 0x23cc324863a86e7 0x1edc4c2437990ba) (w 0x3e7c10986b8870b 0xffc53e43e59e32 0xf961f28ef6881f 0x20dc42a82030fed)) (q (w 0x17bc21a405380a6 0x11b635b8fa4886b 0x29f42cf84031f42 0x209c0c388048983) (w 0x100c432820b041e 0x13046d688fb14fa 0x1adc20181de89b3 0x19c20efca7d09b2))) (q (q (w 0x10ac5e844d98d02 0x13ae2138fbe89b7 0xada276c20b1259 0x109c7d742b7841e) (w 0x66e102819a89df 0xcca069c5c901a5 0x341c24333841e 0x13ce106870e870b)) (q (w 0x3dfa27ac42917f1 0x8bc4e944f98ac6 0x30e0b280c28a33 0x20ea2acc213122d) (w 0x20c42c64317862e 0xd862a283608ab7 0x207a2aec6910d25 0x1a622b0c08f0626)))) (q (q (q (w 0x19d22c6c51d1d4e 0x209c26b8b130cf6 0x25a428b8e5706e6 0x3ee07d816286e7) (w 0x10b22d0c31312e1 0x3bc39c45af8882 0x5c41be835709fe 0x14fc09883a1156e)) (q (w 0x1f543c287430dfe 0x180c2e045c39496 0x175e614851c8b8b 0x361a2edc40314f9) (w 0x17b613385e58bd2 0x36b22f7c5391a35 0xfc46b745f19a36 0x19141ee45f787ea))) (q (q (w 0x1b2c6a08323093a 0x2cc42e085fb0bee 0x395c533868114ea 0x3be4306ca7d0a2e) (w 0x12746a0461d8a66 0x17dc21686478d96 0x192634086030c02 0x130c2f1800d04f9)) (q (w 0x284432284690586 0x12741ee842d0802 0x103c3658d410646 0x140432486810a2e) (w 0x29f453385c10c1a 0x1d543b946459cae 0xee40bb851d0f0a 0xe4c32283df0bee))))) (q (q (q (q (w 0x170428086491b2a 0x187477c8a670c1a 0x77c2078e5709ae 0x183653e85db0a2e) (w 0x3be230ec84103e1 0x183672b860d1436 0x34a322cacf10a1 0x1a64209846506a6)) (q (w 0xc544d0874b0d2e 0x1c244be823d0616 0x39445228a831a12 0x35fa330c13d0142) (w 0x17dc3654665827a 0x10e62e884388ccf 0x10e621c80f90a41 0xf9c02d80250481))) (q (q (w 0x32bc3ed8da9173e 0x1d544ef87430826 0xcec00184388ba3 0x1d943e887331c42) (w 0xfa412786e10db2 0x104c20b828906a6 0x28c43a58da9173e 0xe7409e870912fa)) (q (w 0x1a36144858c8873 0x104c20b853d07d2 0x1e143ef874b0872 0x17445b58fc512fa) (w 0x4f41ce819d1672 0x105c1a980ea8d1f 0x25f43a5841301d7 0x4f45b58fc50fb6)))) (q (q (q (w 0x3a546f8817c8d27 0x4a420b89e90612 0x390c0c38dac82fb 0x292c4d08a2906e6) (w 0x5f43a5874f0ea6 0x36fc402869103be 0x176c6ae813d0252 0x39f42078b09073a)) (q (w 0x15d41ee84010c1a 0x210c1fb8693032a 0x395c32f89210d1e 0xe7453e83c503be) (w 0x183473e840f1612 0x255444785db1aba 0x19821b9c6b7121e 0x99c130830b0b7a))) (q (q (w 0x2845228a831a12 0x1a4c0d184010252 0xe7453e83c503be 0x357409e860d1cfa) (w 0x223c2078b090bb6 0x1a3e1b986b712aa 0x161c23c84dd0af9 0x163439a87c50676)) (q (w 0xfa41448715049e 0x1d2c209841707ce 0x25f43c2878b0fbe 0x2ce42e88b6b1f8a) (w 0x243c1b9868f033a 0x197c35b888f12aa 0x29f41e281df1cae 0x4f43068e7d073a))))))))) (q (q (q (q (q (q (q (w 0x103c58485db1aba 0x10cc330826c86e7 0xcec00180f90a42 0x1cd438e85370cfe) (w 0x1c54388858d0fa2 0x1d2c20b82890dc2 0x1f6c1f383e912fa 0x4f41bc8b6b1f8a)) (q (w 0x1e140de893b110a 0xe7448385d10fbe 0x25f438280bc81f3 0x1b6c1f384130e96) (w 0x2c4c29c88211b5a 0x221409e85bd0b1a 0x17443ef87851276 0x197c1e2839d120e))) (q (q (w 0xf9c55340bd9cae 0x2f45a58ad3013a 0x241c442813d073a 0xc3c47440bd9276) (w 0x15f673e847994fa 0x9044be809d195d 0xfa42098ad30e96 0x161e0cc813d049a)) (q (w 0x2a0c347c0a111d1 0x2f2350c39d027a 0x6642c386a10afa 0x395c32f80f9032e) (w 0xe7453e83c503be 0x183473e840f1612 0xdcc48385db1aba 0xc2c07b85bc817b)))) (q (q (q (w 0x9845418d090cc2 0x4a40508a4504ce 0x77c05e86930802 0x39f41ce8a7d078a) (w 0x176c6ae813d0c1a 0x24ec442840f1612 0x1d1c5cf40bd86e6 0x1d2c4be81b7195e)) (q (w 0xf74200812902fa 0x20f434983f7032a 0xe7453e83c503be 0x176c6ae860d1cfa) (w 0x241c442840f1612 0x2f449083731276 0x1dec3ec830681ef 0x221409e809b1af2))) (q (q (w 0x17443c280bd1242 0x18341ce8373120e 0xf1473e840f1612 0x395c32f81df14fa) (w 0x176c6ae80f7032e 0x3e653e88e90112 0x14f420983e90b19 0x25f421c857d0e96)) (q (w 0x3e46578a831a12 0x2f449d8885027a 0x3dc2e887df0f0a 0x18341ce8373120e) (w 0x357473e840f1612 0x77c53e83c50bb6 0x105a07cce570cbe 0x10e43a5853d0d1a))))) (q (q (q (q (w 0x3f143ed83e912fa 0x1f7c07c837916d6 0x3dc0de85d10f0a 0x2214483893b017a) (w 0xe746ae813d06e6 0xf143068b091cfa 0x197c20785db14fa 0x23a205ec1df1cae)) (q (w 0x173c21080d313d2 0x1f442e0867f14fa 0xa4433d86e10ce6 0x197c3ea869b0d32) (w 0x3de0ef84171cae 0x4a407cc40114f9 0x197c36d837b05da 0x4cc23c817d9cae))) (q (q (w 0x25f40db81ed03de 0x105c1f383e901ee 0x248207bc1df0826 0x66666881978d1e) (w 0x19ec33985c114fa 0x26840f786990112 0x3dc3a5874f12fa 0x103c05e801f03be)) (q (w 0x1adc49d40f79cae 0x3f0c58480f712aa 0xc13640f7881e 0x34c36d871d13d2) (w 0xa441f383e90e22 0x104c20b85c908ca 0x28c43a5869706fa 0x3f14384897d1342)))) (q (q (q (w 0x2240cc400383da 0x7c53e81df03de 0xdea0ccc40f017a 0x1b6c38889e9187e) (w 0x1724232829101a6 0xc34b81330272 0x104c1f483e7082e 0x2814099833a8007)) (q (w 0x1ccc38a82891f8a 0x13dc33f87cb0f9a 0xf9c1f480030b9a 0x28c43a58413082e) (w 0x664384897d1342 0x77c72b865f0b9e 0x29f41e2840f1612 0x99c474400381ee))) (q (q (w 0x17a432d8e9481a7 0x1a5c18480f78bce 0x77c3a587d5082e 0x1704339867b1df6) (w 0x17520ccce570006 0x2540be85c70b92 0xfa447482ed061e 0xf142078b0907ce)) (q (w 0x3dc34b417d94fa 0x5f4209874f1342 0x19ec77d81df0612 0x3de72b85c10ce6) (w 0x65c0becbf11ecd 0x268434b85e91d2a 0x7bc07b84170e9e 0x6644be81b712f6)))))) (q (q (q (q (q (w 0x1ebc0ef81330272 0x3bec5848a7d0d22 0xc2e086730cf6 0x395c20780bd003e) (w 0x3dc0698fc481ef 0x29f458480031df6 0x2212001c40f03be 0xe001888f0d6e)) (q (w 0x34e207839d1611 0x29f407bc4031ab9 0x14b2001c0d30006 0x78c08e81750306) (w 0x1bc57e804103c2 0x5d6125807700d2 0x1046248cc117d1 0x95c16e827d0d9a))) (q (q (w 0xf740ba80130586 0x19e434485c11f9e 0x2f400f87af0cea 0x395c1fb8401081e) (w 0x104365417594fa 0x60e2e0866915fa 0x186a0cbc4b90081 0x8bc40281998626)) (q (w 0x65c0f081e3023a 0x1dc034818318ce 0xad41ee8c01055a 0x5d427380190362) (w 0x1ebc0ef84010252 0x395c20780bd003e 0x201200cca7d07ee 0x10b41e0844509ea)))) (q (q (q (w 0x19043a585330022 0x3a544be8acb1702 0x223c050855b03de 0x1b2c34486cd12aa) (w 0x395c53e8e9907ee 0x2b04047897e823b 0x4744908c7d100a 0x1ebc0ef84010252)) (q (w 0x34c72b80bd003e 0x6453e840f1612 0x176c6ae8e990d6e 0x122425a411d8006) (w 0x474020859b0896 0x7c35b8019001a 0x35742078e57017a 0x660018e990bb6))) (q (q (w 0x36b410b812b0185 0x15fc624859709d6 0x1d2c075837c8187 0x3f14384897d1462) (w 0x3ae095867703da 0x7bc08ec0891535 0x30c29785331596 0x54474c86910896)) (q (w 0x221449d80eb042e 0x357453e83c50032 0x34c0018b090bb6 0x103c05e801f03be) (w 0x60e34781ee8187 0x156c74a8a731719 0x105c18480f90252 0x24840c1897d0e96))))) (q (q (q (q (w 0x2f400f87af0186 0x24ec07582171cae 0x29f41e28019110a 0x103c58485db1aba) (w 0x30e0ef80d30006 0x78411781990ffd 0x1dc034806f032e 0xf7427382ad110e)) (q (w 0x100451a81750252 0x24ec07582170186 0x3a641fb8019110a 0x29f45848d5d078a) (w 0x77c06980030bb6 0x395c20780bd003e 0x3f4c2fb40039cfa 0x333200cc5c114fa))) (q (q (w 0x153c00c8dfd0b36 0x29d46ca85230a92 0x1a0450d85c10c92 0xc53e8ef914ce) (w 0x103c05e801f0f5e 0xd346a340039cae 0x35045088041093a 0x2f400f86811bfa)) (q (w 0x6541ee8e57081e 0x2bf200cca7d0006 0x170402083551802 0x19cc36586c91422) (w 0x395c20780bd003e 0xc0ca840107ba 0x2e942f8406994fa 0x19a45f480c38a66)))) (q (q (q (w 0x1042bf867b0b82 0x337c66840eb9cae 0x15fc06141759996 0x32944ed82468187) (w 0x3ac33c84e70186 0x2f400f81df0082 0x34c1ee8e57081e 0x65473e80191df2)) (q (w 0x1a433d8a7d0006 0x1d2c630865a8187 0x3bec13382f7135e 0x14aa075c0a103be) (w 0x3ac6a984430cd2 0x395c20780bd003e 0x13b410b40eb8c16 0x3ac54689ad0612))) (q (q (w 0x72c74a8641085a 0x300425c89210142 0x1b341aa82dd1e86 0x34c03486890186) (w 0x39f46ae80191df2 0x100420182ad0252 0x7c3d781df07ba 0xc0ca8e57017a)) (q (w 0x662078b0914fa 0x14cc665866917d1 0x34c15e86991df6 0x395c33d86811df2) (w 0x103c58480bd003e 0x1d3c4d0874b135e 0x39f46d88751151e 0x77c00c83df0252))))))) (q (q (q (q (q (q (w 0x1704224838480d3 0x2f400f80690ce6 0x24fc0068e57081e 0x3a642018d5d033a) (w 0xc53e801907ee 0x112421e8f6680d3 0x1a474a84c3070a 0x2f400f80150f5e)) (q (w 0xfd41f88e57081e 0x1a653e84030032 0x19cc33d86c106e9 0x34c72b81df0b82) (w 0x3322061c0191cfa 0x2a2c32a85e30c82 0x130c77c80c30bfe 0x395c05e801f0f5e))) (q (q (w 0x99c16740c3881e 0x36c40ad8a6b0e96 0x2840618e95062a 0x241c49f80691242) (w 0x100c6ae819d110a 0xc05e81df002a 0xfd41ef840f1612 0x39f41fb8e9907e2)) (q (w 0x1a60948a7d0032 0xc54050815b059d 0x3652069cdb10e96 0xe4c1ce8ef90c92) (w 0x3652075ca7d1cae 0x33420adc6491fa6 0x60e12f8f690112 0x1a6c29987a90975)))) (q (q (q (w 0x3be40c185e30bce 0x280c0ba80eb02b6 0x1ebc77d80d31242 0x2c2472b80bd003e) (w 0x24fc4838885081e 0x100c6ae819d1e22 0xc1fb8e9900d2 0x1d3c4d083f107ea)) (q (w 0x4a453e8e7d1b62 0x1a60ef801907be 0xaf42e08a671df1 0x26bc54780690b9e) (w 0x395c6d8874b0ea2 0xf7c2078b0903be 0x67449f81291cfa 0xfdc74c84031aba))) (q (q (w 0x1a60018a7d0032 0x3c4403480c31d29 0xc2018d5d033a 0xfdc74c83f107ea) (w 0x29f42008a7d0032 0x661398e108007 0x33da034cd931e69 0x237a061c4330dc6)) (q (w 0x3bb44a440d39eb2 0x1964778865481d7 0x23120adccef0c72 0x17820c1c8210256) (w 0x23620ccc5ff1d5a 0x72e42c89190352 0x77e4fe8f3703dd 0x78e27383490cf1))))) (q (q (q (q (w 0x902136c06d0375 0x1824433428986a2 0x1f0c17284668523 0xaba15aca671bfa) (w 0x229a15ec1ff03c2 0xb0e4a689511312 0x21aa167c4251201 0x195c45d42dd8c8a)) (q (w 0x23f41ce896c85db 0x35dc4354307919e 0x56c611435590c6 0x20646ff88fc82b7) (w 0x23d447788f91202 0x1fbc1d08d3486e7 0x2144435880f10ce 0x1f0a1bcc85f10c6))) (q (q (w 0x26b2172cdfd05ca 0x26b47e343858102 0x10966dc885e8843 0x20744938f151ea1) (w 0x248a21cc91f1246 0x43a232c8670142 0x1a246294479828e 0x99c6638efa8913)) (q (w 0x3dec29544c384be 0xe845748e7c89eb 0xa400183451612 0x4ac07b455b94fa) (w 0x7fc2ad81b706fa 0x85c1d08533066a 0xc1a28b090aa2 0x153c77c8a7d0052)))) (q (q (q (w 0x3de5d285b7174a 0x1042c98bb51475 0xf4c365455b8052 0x16c22bec42d0d0e) (w 0x2a8207bc0f70ab6 0xdec2adc2671652 0xe74209874b036e 0x10040f581291df2)) (q (w 0x315473e83df086a 0x10b43658c1d17ee 0xcd4270866d0cde 0xa400183451612) (w 0x7ae07b8dad14fa 0x85c62381dd1ab9 0x6dc52d87d5155a 0x24841a28b090e82))) (q (q (w 0x1704338867b087a 0x11ac53a8ef90886 0xc29681230a56 0x3dc6d6802914fa) (w 0x161e1ce8e7c886b 0xa400183451612 0x20bc474458d94fa 0x1a6420185a51aba)) (q (w 0x6dc21a8a2d0faa 0x19ec2c6837d0e7e 0x248453a86711df2 0x110c21e846b0b82) (w 0x36b41a28b09066a 0x10bc296812301ee 0x29f400181eb0a56 0x29f4001857d0052)))))) (q (q (q (q (q (w 0xf4c00141eb8052 0x2a0477d443594fa 0x130c1c0873f13ae 0xcd45d884010252) (w 0x14b409183451612 0x29f4001852b085e 0x2edc73e457d8052 0x1b34319873f151e)) (q (w 0x16342c3837c8b1b 0x100451b81291242 0x14b474a81230afa 0x19b433584990c82) (w 0x37f436586cd1df2 0xcd40f58427086a 0xa400183451612 0x7ae07b8dad14fa))) (q (q (w 0x10d62e0866f17d1 0xa40f589db0081 0x31945f8842c8933 0xc0f58041086a) (w 0xc4c3ff457d8052 0x1cb452d82f518be 0x6322c3c73f0e82 0xe041bd81230726)) (q (w 0x8ec07882170b0e 0x22405a80a91aba 0x166c25c8e9901a2 0x1264124857d092e) (w 0xd2419a8e7d0982 0xc1a28b090682 0x10407b8dad14fa 0x7ac07c81290052)))) (q (q (q (w 0x2d426188e8816b 0x2c240f58041086a 0x29f40148003068a 0x19ac76a87e4816b) (w 0x100409484c30b82 0xc1a28b0907a6 0x3a5207cca7d0052 0x85c74289ad0c82)) (q (w 0x28477c80f1073a 0x35746fe86cd0252 0xcd420183d30802 0xa400183451612) (w 0x2d407b8dad14fa 0x3e40c6c9210082 0x36b40148e7d0982 0x156c58440f981ee))) (q (q (w 0x29f40148003068a 0x3be42ab821683d7 0x1304155839d0736 0xd1458483351cfa) (w 0x36b453e80290006 0x8ee07c80b501ee 0x28141ce81b715d1 0x13040c68e7c886b)) (q (w 0x63601480f71b5a 0xcd421a8dfd1df1 0xa400183451612 0x1a047b3434594fa) (w 0x2d946248a37199a 0x63459783450a12 0x1004094823b1d2a 0x3e405a853307a6))))) (q (q (q (q (w 0x3dc6d684c11cfa 0x3e60148a7d0006 0x18c20c6c4b511dd 0x16c211dc6291e86) (w 0x2a021a2c6130a9a 0xe0221ac4af0f4e 0x3c4c49144999af6 0x232c09e88628987)) (q (w 0xa468e8a748ab7 0x21b22bec607084e 0xbec7be45878a12 0x18dc1a68b651bce) (w 0x1047008d6305be 0x29f425282930d02 0x1636014857d0082 0x7ec009817b1435))) (q (q (w 0x298c252862d141e 0x358c31b82930e36 0x4c5f7417b8d02 0xd9417c86750582) (w 0x31245b28b070c5a 0x358c0bd8e0105be 0x1a042be8a7d0c6e 0x38120bdc58d0052)) (q (w 0x96406c86111c3e 0xbe462483fc85f3 0xd96014817b14fa 0x29a458c8b651529) (w 0x29f40bd83651422 0xd9636280290d02 0x14242818b491941 0x312451d8365199a)))) (q (q (q (w 0xa4340817b14fa 0x286c1b18d6e86cb 0x29e4290457d89b2 0x371c21981310ba6) (w 0x18845bb80411e62 0x18bc4ec8f0d0b76 0x179c0bd83af076e 0x135c1b28601139e)) (q (w 0xa453e863f0afa 0x1c6c0bdcb310f42 0x59c31f8b0b14ea 0x109c014868114fa) (w 0xebe0148d4106ca 0x159472a83b90f41 0x38740bd8a748773 0xebc53e863f0d02))) (q (q (w 0x3aa20bdc0291a82 0x10244e1807302a6 0x1e044eb8e3d0252 0x4c4219851f0f0a) (w 0x362425a89d91e62 0x2ff42dd86210c46 0x14cc23485531b8e 0x273c1dc8f0d02f6)) (w 0x29f41c983870c7e 0x35041d785971c3a 0xd9421480290d02 0x2a7))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,74055672636498179599556777),(15,14362787926),(16,2312442301262406305528384630046738),(20,242),(21,1945617168411000880),(22,130568453148416927244681254),(32,133605495595214),(36,1121528264315601077),(40,1062972670852169884),(41,86871888756769),(43,71946493676246668789299004826024402958),(49,255044967790932804961032200217),(51,19647110820264355939172366),(52,837755294678491163),(57,123155906756641),(65,8855446079355061403737),(66,123705595469969),(67,61661120461090940959932552),(83,6457072074813548388382),(90,15705243863),(94,15704932439),(96,927837191354318991),(97,31435871731116696058249230),(102,67707963308071667656384545),(103,16174784685),(104,995394484165582994),(105,1008908581313396769),(107,299615645461810701747874029590),(108,136904768463029),(110,8486213898727913283599),(111,15200626059232449781792),(113,554650336165787175396706451591),(114,113812943544455),(117,1035951070201561121),(118,708186330525489717430808944659),(120,2398324455051618361358),(121,72846488039983529633177632),(123,15705317591),(124,1917143),(125,7896026205551422775430),(126,297137347494756763937762803746),(130,121506638807073),(136,8486497688185728516296),(137,12617969311017995788313),(142,118211392626703),(146,12618009843414642122777),(147,123708548259985),(148,1425454),(150,12618117929806504124441),(151,1040450275608092807),(160,118477903405421912725274630),(165,8670762414705407221850),(169,136904030257338),(173,1085496717980844212),(179,123160135016604),(180,16711950496),(182,132506252337312),(183,1616822506151526422),(186,8523413693780991590574),(187,963870386419859479),(190,74962293200719307907694799),(191,9187577554025263595719),(193,819738701105192983),(194,131953543487662),(195,15100747921),(198,111063962599488),(203,1094496219915960462),(204,1085497268072366249),(205,19647221500728248306376718),(207,711654509138894875),(208,31131869222130632009891854),(210,117570471175457090184601610),(213,1825580289944514897476308764278790),(218,102265185861787),(219,3383607),(224,36572404367797585294180384),(225,11437274089914821189654),(227,8966158069548157690003),(229,927843788423544859),(230,6383294111765278867592),(231,7600770210677578539041),(235,255039526444008785631066185753),(238,10552379826725038841878),(239,10552375365456609140750),(241,1094498968694907027),(245,128658295873575),(251,1121529914053107933),(253,121510196502728),(256,86871888822305),(259,3579078221848289452046),(264,299616552525263421529146122272),(267,15704719384),(269,85771571437601),(272,123155504037921),(282,113643491678320666228826199),(285,1058470170803470504),(288,282270278373146871828672757766),(290,74962256293718157952106630),(291,94018043199622),(292,98416089710726),(293,124804368777350),(295,14905419600110310195234),(296,92918531571846),(297,95117554827398),(298,99515601338502),(302,194621209395299),(305,14412967397604026600971711826637241687059987329807450839924758),(309,454634856505781752285016908601761049657410),(310,837756402512576655),(311,1058472916629209118),(318,819750800968704134),(319,1035929631336022183),(320,1035923583082487942),(321,1085481322133446801),(322,1035927981531652230),(324,282270278373169389826809610246),(325,10551830369978246414353),(326,932325396946477086),(328,1080987066475348001),(329,136905372663886),(336,132506923385005),(341,279794095989347741577211330592),(343,123155906789409),(344,10994736881380184383498),(345,5030631863957386563715866889134251),(346,9187573047676387098792),(347,2398328957002448101393),(348,972895730301067431),(350,67707963312575267686416417),(352,837765199746654346),(353,931005871798895180185370263648),(354,12987503189936136970272),(359,1117015863494377505),(360,212523165492200682788326650029407069528578917757329434),(361,10552375365456609140758),(362,1085496717980836013),(366,1116992773749678110),(370,136905506914477),(371,26297162157915291007500302),(372,1860102650487037974),(374,1116994974383554617),(375,71946493708433412669367604883407241247),(380,75264598469623605576048821),(381,8707921662516351344815),(382,8892371093802672767158),(387,1117024661197946937),(392,13577348635934796931113),(395,279807093454505574191325200401),(397,11806461178465904492561),(401,121510397894811),(408,131953275027600),(409,31132238202052500856758289),(411,11437247068317056942099),(413,11289920815357093109778),(415,34154552728566677006180377),(418,74962293209726507833589975),(421,837769598330101906),(422,1121528812796502220),(423,8265136759850902552728),(426,931005871429635980159749652510),(429,1013428126947156118),(430,8560329705972183711912),(432,164715609380834053906844411840907626881046),(434,136904030355642),(440,15100780697),(441,5030631862445970944682159740747808),(442,72846488039983529633185824),(444,5030631862445970836599073125040158),(449,4340945741489597362302450498011150),(450,8006855288231761682573),(455,9150422813659485626426),(472,65288746528717261354746001),(474,4665484102188652763256395961466894),(479,113812742332561),(480,11806208971939372072977),(481,136351858401432),(498,1053965470590550049),(502,247606446115881701997610811420),(503,8560262138231797121159),(505,15100797081),(519,1917111),(526,188030850195478),(528,64987289796530653948436616),(529,1117025214511497416),(530,8265069173412978876431),(538,299615645461855750389538013198),(539,12027664488512367419398),(540,41210936217151951820151936521968410656),(541,12027736550504451858438),(547,8892398125847945208020),(552,9150404799260976144438),(558,891425031574052344718489354278),(562,8855364983772758269967),(563,98968060395688),(566,1053965468710952993),(572,64987511238522682488291475),(574,1544765462204956694),(575,12175328519691929477130),(580,133605428207773),(581,8264961087019841667105),(582,13245271208861257801798),(585,136351656902713),(586,500915750973232424705161973518060919259202),(588,26297162157928486757777430),(591,1445780281935847462),(592,279803768576604364068803043350),(593,684582329947250705),(595,134156593627341),(596,15101263905),(603,12987016787981905428497),(607,710614156725252678529719926816),(608,15704268833),(609,8855473096552094556231),(610,1117015867252736089),(618,2028478670243140771177216585777168),(620,136905506963666),(621,1094506666551681237),(623,75264524660117768534352077),(625,8302003220902327795859),(629,118210990121095),(630,2398324453952106733582),(631,1117025214175879373),(633,436899197472727065),(634,8302030247448633032911),(636,9187573047122671640727),(637,931005871429744064899861381174),(638,16617236399593237087901235419493253126),(643,65289853522512868277403784),(652,8154168029843490455692),(659,2398324453952576544793),(666,968361341193633856),(676,136903762043084),(684,18777373921610477701906416211834716191),(685,8486322015906839584791),(686,1035928528602734689),(688,19647258389713345988214801),(694,74961665925842512922214550),(707,1085495068377948360),(708,16107626608),(712,123709890822301),(714,136904298463389),(720,19646778751849431402987537),(721,7626485626920758319577906935300162),(727,954876934147858567),(736,15705358563),(737,849263441162063704976221536281),(738,1121524965713928361),(747,4462429720892452689616495507144726),(749,1917087),(750,108202698242195238399959087),(751,8523413684433464967302),(754,36574175471421784959795225),(758,36574175471421784959868953),(759,36574286124867380379582496),(761,3023207),(762,121510599188622),(763,124807254859944),(764,130306960687304),(774,128654806810711),(777,1117025214578606280),(780,123709890945184),(782,279803768244540444497489870862),(783,8855279414832968810608),(791,1121529913650462902),(794,34155991763780352463994912),(797,19647258430245742634549270),(803,1121530463942975676),(805,19647221536757595215470614),(814,1080966172666748955),(817,222109201236019),(818,103366957998188231465033759),(819,1099003118413635752),(827,2398346975798534291481),(830,13872496542212319518776),(850,131957033476281),(856,1117005969499996217),(858,131953878524016),(862,1117025214511292585),(872,14351864145614343323654),(873,113809588076679),(874,14499438098204019736582),(875,14647012050793696149510),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(882,279807093454649707523289243680),(884,3547439),(885,11142342363015744405542),(886,3318025),(888,3481873),(889,1121528814138654798),(890,3318037),(891,1121529913650028701),(893,3449113),(894,3514649),(895,3547417),(897,3416349),(902,1085496717980852429),(905,14647165183078376472610),(908,3187015),(909,136905506881720),(912,3186987),(913,9187573055373639557289),(916,19647258394225192691089440),(918,3481903),(920,34155991687194967395319822),(925,36574286156372784414244886),(929,3547447),(932,5829828728713110102049),(938,3547457),(939,3252579),(941,827043686533867342118183862342),(942,34155991763778153507848224),(943,1062978719844106413),(944,3252585),(948,3187019),(951,133055336538247),(954,3514703),(956,465523393786755840861655188370248951742470),(958,11806425149670160793647),(959,3449175),(961,3514711),(964,918845937702518922),(966,7564079388915934544008),(967,1035908187906162790),(971,12987052816778589241376),(974,1080944184179867760),(975,74960116241692341310070841),(976,1121529909959033000),(978,136905372827817),(983,133605092925618),(984,3579064710499651502097),(986,12618036865563303231567),(987,113812742217867),(988,13577312604387119996945),(989,132506923507913),(990,16926990841650492131713038),(993,136905507045596),(999,972895730905047175),(1001,129757137559723),(1003,15101296729),(1004,13892698183),(1005,10551929453568162258970),(1009,571996610281023758743960379530),(1012,1062978719843991756),(1016,113812943519879),(1021,1008919575892967457),(1022,160950038534037874867708354574),(1030,708176662587380121594640662619),(1032,684627416971264024),(1033,133606502006965),(1048,34155069282443334821085215),(1052,7600761162795520892959),(1062,8855486620552029077654),(1072,10551785325185745502233),(1079,10551929459065653248025),(1081,819735405792378934),(1083,837749804301860922),(1085,80273610948672),(1087,927840490828922958),(1088,65289410679054060817121415),(1089,16175161513),(1091,80273610948698),(1093,1008886590141939808),(1094,16175169585),(1096,1044962121035997319),(1100,11806208971389213605905),(1102,12281397278),(1104,1612416774937829414),(1105,74962367014719950362837190),(1109,1008919576698273825),(1110,8966090515553747280019),(1111,123155906691105),(1114,6288141257870824840332470433357874),(1116,2150183023526277184971203076702218),(1133,8265105217604838694970),(1140,1531950),(1168,15705161806),(1198,14508844018487257410486286),(1202,8855446047466539458593),(1209,131951059410991),(1210,1040450275608019079),(1212,1085496717041303721),(1213,3383655),(1214,3383583),(1218,7637843854910089724038),(1220,9150621011627119288416),(1221,9150621011629736509529),(1222,69518842983037269615321177),(1223,851230361647308827),(1224,9150666047626010296409),(1226,6420237140058287759494),(1227,1058459725644292241),(1228,68611004897670781668360230),(1230,2941215),(1232,3449209),(1233,1445722007819452472),(1236,3088753),(1237,1094503917638443206),(1238,119311441690777),(1239,3383599),(1242,96723215973969593341706272),(1243,8966180598543021744334),(1246,279803768724178316658479456278),(1247,16644522104),(1249,12483543070),(1250,3088695),(1251,65287897906425678936473735),(1252,36573843430029008950460454),(1253,36574286196931022469922886),(1254,16107651184),(1255,15436562534),(1256,113647623771502378138214455),(1258,36574286084320138245832736),(1259,3481959),(1260,12483739702),(1261,118761685901447),(1262,36574286156377732552261664),(1263,3547423),(1264,2312420019852856447709170228224006),(1265,269902968788123804504984715298),(1266,11142297321521979711530),(1267,8966203116540420317386),(1268,11806425149669892284448),(1269,1080949679992873053),(1270,16643981371),(1271,2482463),(1272,15033909344),(1273,16107044923),(1274,15033172027),(1275,28110882973792946496987150),(1276,968386083359498375),(1277,1523819),(1279,129207381893308),(1280,1094477525801844870),(1282,11437526296992653131814),(1283,1085496717913694368),(1284,36574286196933771651383344),(1285,14508844018487257410519054),(1286,10551974489564368805902),(1287,121509860958346),(1288,16375980203),(1289,16175161576),(1290,132506923385002),(1291,123709622419609),(1293,136905506832562),(1294,19647258394216945615552526),(1295,123708548317337),(1297,15100805277),(1299,6752269527285920596103),(1300,3514721),(1302,3481935),(1303,133605830877365),(1304,3449143),(1307,127008023109834),(1308,15100805273),(1309,15101305032),(1311,36574286084320138514333728),(1312,11843201539279130247199),(1314,195611453197918226425913270294),(1316,26599578080260235488083990),(1317,3383639),(1318,3088727),(1319,10588822942266880737311),(1320,151046518514938761147261861910),(1321,15101296673),(1323,9150593984536427307062),(1324,2892119),(1325,3514655),(1328,14315123807345938333762),(1330,8634116681719883620556),(1331,136905506963634),(1332,1094504467595583658),(1333,19647258394225192422604814),(1334,3383631),(1335,279803768576604378913216659487),(1336,118211393167502),(1338,136905507012824),(1340,2941271),(1341,86748544669725463517855769),(1342,1917114),(1344,13208413754460270542886),(1345,19647110820264355939139598),(1346,1117015867454570701),(1347,14508844000472858901004302),(1348,118211795427475),(1350,132505715417264),(1351,3481969),(1353,9150675060877478756552),(1356,127007485706375),(1357,118211392684167),(1358,136351858475181),(1359,1035877396009836583),(1360,1035927975893524519),(1361,7969898772231695442056),(1362,11843318655411645177888),(1364,1693488165703065656),(1365,6862832853051513225232),(1366,13872496542762679066649),(1368,36573843362457421347078166),(1369,136349642858551),(1370,1094503917571096746),(1372,13208332681418425950255),(1373,15839232117),(1374,129207784038539),(1377,13872496541113814548536),(1378,132506923581610),(1379,74962034905761082697318552),(1382,134156593750236),(1385,19647258430258388293386262),(1386,15839494325),(1387,132506990731465),(1389,1693488158186602552),(1390,1612416766616289350),(1391,9150666051479267909830),(1393,1080959577744744497),(1395,3023191),(1396,124527476532683174983434272),(1399,8486470663288824971407),(1400,8486470663288824971398),(1401,972895730905194646),(1402,1013428127551529110),(1403,289712427268365160154757873716),(1404,1013428127551553686),(1405,3449191),(1407,118211594215559),(1409,118211393175753),(1410,123709622509772),(1412,15704965174),(1413,136904298930380),(1415,8707628864760642625600),(1416,8154433776310325674119),(1418,31435871654542306642878486),(1422,1042418959786412277015595376678),(1423,1094498966211584147),(1424,15839469781),(1425,9187564043225576104141),(1426,29319845722916825407553568),(1429,133605831188693),(1430,851283144715993232),(1431,132505715466441),(1432,136905573990569),(1433,118211594494102),(1434,6715263390866586460175),(1435,13893189647),(1437,8892393606853006991505),(1438,819738700904136727),(1439,14765433011),(1440,29319808829440772280672285),(1444,1099011915513651410),(1445,16926990841650492131688462),(1446,1117025214175748296),(1447,127008761258150),(1449,29319698144468883111936022),(1451,29319698112917294823981070),(1452,133605831123122),(1453,225328966165309991435037286414),(1455,7637843854910693818512),(1456,129207784562893),(1457,123615100291544634567647238),(1458,121510599155912),(1459,29319698112943136233275424),(1460,101250895091998261088796686),(1461,26296202859679909463449626),(1462,16926990841650492131721238),(1463,1103514415360909528),(1464,122407096840658888262115334),(1468,26599578134303431016497166),(1469,29319698112917294823981078),(1470,13577312604388730871887),(1471,26599578080272879938953242),(1472,132505916514461),(1473,13893189703),(1474,1085494518957400233),(1475,12987052816778052313120),(1476,40546382714877364928629657437309501462),(1479,8855364996965891448886),(1481,15938405764483546472462),(1482,9187559541275551695048),(1483,14362001441),(1484,16376537261),(1485,55616491349509745386070151),(1486,13893189767),(1487,11437373169657520209951),(1488,616567590146598210915469172888),(1489,289712427268365146958739079202),(1491,871610736541923756916582121486),(1492,136903761952921),(1494,932356186828955787),(1495,7896161342680993431751),(1498,1053960524197888201),(1499,111225344855148633803726895),(1501,1499200),(1502,36573843362462369485094944),(1503,136904298954967),(1505,13208413754460270772294),(1506,1085496717242679497),(1509,123709488201888),(1510,1121529913046130869),(1511,1058472370632253645),(1513,9187573055373639614631),(1514,65288783476248604570755208),(1515,132506923507916),(1517,133606502310101),(1519,132506990280809),(1520,134156258123976),(1521,279805884750272098667825020966),(1522,851278747542053002),(1523,10551893412126692425745),(1525,1094503917571219669),(1527,119311374639250),(1529,128656753656006),(1530,1035945575864393792),(1534,1099011914909532372),(1535,123708816728209),(1537,299615645461891771489036132384),(1538,72846488039968136470396960),(1539,1044962122311000233),(1540,7261706826296608980219839304622159),(1541,102265051635847),(1542,13097638680886774136866),(1543,57126209611323005865492512),(1544,26599578134303431016529945),(1547,8117414157133615882380),(1549,129207381868717),(1550,134155184070813),(1551,111229292818681574258958384),(1553,1085496717980844236),(1558,14765400237),(1559,34155991687204313848217632),(1560,132506923532469),(1562,118211594018951),(1563,1062978719844114637),(1565,29319845722916825407553565),(1566,1121529913046163637),(1568,132506990387373),(1569,129206509478086),(1570,827042477460455760500823244872),(1572,14832697501),(1573,129755795390621),(1574,136905372410025),(1580,7600878300365559554063),(1582,132506990485703),(1583,10551947455322220896270),(1585,1094504467595583690),(1586,133605831139541),(1587,133605830860978),(1588,4868332964280395761704454691864623),(1589,8264934055531237351455),(1590,968387732895309959),(1594,133605830910133),(1598,118211392708743),(1601,797232803033186448),(1603,1035947225669820618),(1604,972895730300936330),(1606,616567590700050082070049243310),(1607,851275998628765834),(1608,571996609764109550677863374870),(1610,16376365229),(1611,1589806406348177440),(1612,12987016787981637378080),(1613,1121529911972421813),(1614,1058462474557808840),(1615,8670987639222433071242),(1616,1121528264047395029),(1617,16174669997),(1618,13892935819),(1619,129207784562827),(1620,98416425255046),(1621,1302574),(1622,112736502093620529255030818),(1623,10551929453568162258958),(1624,8966135548799832473746),(1629,129206508961931),(1631,1008919576832491553),(1632,1040450824827379878),(1633,968361341193633816),(1634,129206509478030),(1635,1040455773166624934),(1636,1040449725651321031),(1638,1099001468609331356),(1639,11031603344631304355874),(1640,127008023109774),(1641,977399330801049742),(1643,128107534688406),(1646,9187577545776375971992),(1647,127008760782983),(1648,1040450275608436886),(1649,8486511180284925698087),(1651,127007485845639),(1653,1035947225669755014),(1655,129207784546474),(1656,4178636939804741314811721683304474),(1658,927828394320977935),(1659,12322888959833724805134),(1660,13577312602188029632529),(1662,255042247670909137507758366745),(1663,12617969311018801094687),(1664,279805581116675472230868787222),(1665,9150666051479267508390),(1667,8707921672960638042284),(1668,26296202859679909463449614),(1671,927828388952268815),(1673,837768498281513018),(1674,1008925627905581208),(1675,73450951463264431780536494),(1676,98967590600768),(1677,36574286124867380446691360),(1679,73450914551752541345202310),(1680,1094503917571063974),(1681,1035945567341568064),(1682,1094503917638443174),(1684,121510397894802),(1685,65289410570967669760229511),(1686,129207784399021),(1688,132506923172013),(1689,1116976276981891161),(1692,29319845682389375690997777),(1693,132506923630768),(1695,73450730012249808406995078),(1696,136905507045564),(1697,7600878270131204579382),(1698,2028466291749516073564784185065478),(1700,65289927304997659861041304),(1701,12987016787981905813536),(1702,133605831221461),(1703,13577348635934797389872),(1704,111225640025577860217970735),(1706,8892141388778314014750),(1707,133605830647955),(1710,15704768542),(1713,134156593750204),(1714,1008889889078911009),(1715,1121515618388508818),(1716,1094503917571219657),(1719,124806650757288),(1720,98967590600871),(1722,9150548930945954291766),(1723,13872496542763753201720),(1728,8782877617357913024862267493269518),(1729,13208413754460270772262),(1730,8486430102296889712670),(1731,4464580488031405129753),(1736,8486430115490425069607),(1737,85765866643483),(1738,136905507012792),(1739,963853886832238615),(1740,1008905284121591904),(1745,9150620988537844391975),(1746,12322780866295170981919),(1747,100949106358957323512569887),(1748,11437373169657520111647),(1750,15705309280),(1751,255041945144283802426570653710),(1752,11806425149670160719904),(1753,11806208974138932191257),(1754,968367938397724810),(1757,23878056036510077672480790),(1759,2398328957001978265617),(1760,86441110935733452277014553),(1761,9150688561780017922200),(1762,123708548309145),(1763,14362820694),(1764,10551749296938616569873),(1766,34348054096390127696811677979410665516806558728220),(1768,2373324208112046637570627813646370),(1769,747805852612901954708832616486),(1770,123617129618052973334986786),(1772,1040455772965273766),(1774,127007485730951),(1776,8523413693231168536719),(1778,129206509478058),(1779,1085496716705767594),(1782,1094498968627724434),(1784,16174678189),(1785,1022632166377712273343293677590),(1786,10588723865274101784601),(1790,136905506914492),(1794,1121529913650503862),(1796,1360184397399375886),(1797,122406174417886809864421391),(1798,133605428469948),(1799,16175161520),(1800,9039999101135031689382),(1801,1058472920522350799),(1803,129206173704365),(1805,15839207605),(1807,1094503917570941109),(1808,113652751966364216383176756),(1811,123709823328401),(1812,65288746582760457151651976),(1813,11142189240628413808657),(1814,11806461178467179749408),(1815,9150404801458388541468),(1817,14206428078128464511811598),(1821,2398346971400487747601),(1822,108202661326189092844003375),(1825,12987052816778924843040),(1826,1002758937318736161087940681743),(1827,1116946039942357079),(1828,26296534923593984359268377),(1829,75264635291046463315312792),(1831,279800745413397015364444094489),(1832,10551893420373096783894),(1834,136903694655641),(1835,1982698),(1839,1058470171474780360),(1841,129206375235754),(1844,1445717610041507888),(1854,1916992),(1856,9150404794861318774800),(1857,792356585258722879859044245536),(1859,927820692370874383),(1860,279807093454708262015361998880),(1862,1080949679992332315),(1864,247606446115881701447854997532),(1866,16108044400),(1868,15704752156),(1869,11806208971939774726173),(1870,1916995),(1873,12483428368),(1874,31435871654537908059422734),(1876,1523776),(1879,963870381855465495),(1881,240186664156269352916145717279),(1883,8117346603139205382289),(1884,86871888846983),(1885,134702188298408),(1886,837749804301860955),(1887,102264380407942),(1888,6863008500583537827867),(1889,66498483964537087903039633),(1890,55617266144289887205113992),(1891,8117382631936224346265),(1893,132506654679185),(1894,8264983604474263158880),(1897,134156191015117),(1899,113643491624268673533354039),(1901,113813078196363),(1902,1121530463137374361),(1905,8486322008206566809616),(1908,65288783422209257534333078),(1911,98967926169768),(1913,931005871798895159290219675704),(1916,16644915320),(1918,1094492369276207272),(1919,7600896314764337471503),(1921,75264635291042613279785112),(1925,711652310518341665),(1926,12483493912),(1928,98967590600794),(1931,9150422813660022513722),(1933,1094503917571096749),(1935,927820694115704847),(1936,8855139800492855271457),(1938,8892389113697733558444),(1940,9150593986187239162008),(1942,1058470170803527819),(1943,1094498968694874259),(1944,13825949774),(1945,8892384612848831684784),(1950,10469466140),(1951,9150512881256066572303),(1954,10551947454772330766350),(1955,36574286196933771584536624),(1956,8486466127797655748697),(1957,9150666047630171045977),(1958,9150593984536695742522),(1959,13208765039629923311714),(1962,554650336165769160998196961416),(1963,102265185378337),(1965,8892389113697934983342),(1966,129206508986507),(1968,6494015106405159256204),(1969,837753101695328313),(1971,1117025214175805640),(1972,34154552733070276633559054),(1973,1085496712611577990),(1974,9150670556728431075526),(1975,129206509101195),(1976,8523368657784717525126),(1977,13577312604388730609711),(1978,34155991687204313848086545),(1985,7600743172038122463310),(1986,74962256293707713464123530),(1988,596758430023414470365864525849),(1992,1013430876934234265),(1993,534854175943384603354314457224),(1997,118761685377159),(2005,123155906248737),(2008,1085496717645291693),(2011,71335294236807155785498762),(2012,1080977166776877137),(2018,16926990787607296603275286),(2023,1022419930287661190),(2026,6715299469140554866704),(2028,8855473083357954695207),(2029,72544035498842526474166311),(2031,75264487744115471537578184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a40988d651711 0x76478689d91d52 0xecc14f83fd03a6 0xf7c01486810f42) (w 0x5ee3628e1b0726 0x371c0bd83fb0b39 0x15942af855308e2 0xd9421484270a66)) (q (w 0x864400417b82a6 0x74e10d883f11ea 0xd6c169813d1b8d 0x276411584f91386) (w 0x7fc0b3802919ba 0x3cc46048dc683b3 0x270a10dc0290082 0x12ec203808903be))) (q (q (w 0x25f44bd81d90436 0x5a40ff84130e96 0xfec0b38ea9139e 0x179c300846b0f42) (w 0x386c0bd8a751662 0x10a401486810726 0x54c36283df06ca 0x5a6237871a82a7)) (q (w 0xa41b281531b2a 0x23f426488ee82a7 0x7662848fde82f7 0x62a10dcbcd0c5d) (w 0x8ea114c0450452 0x5bc2ea421b8436 0x42c0848a1a82df 0x88c4fa80d285a7)))) (q (q (q (w 0x286a069cea91e1a 0x104c19a874b05d2 0x3aa409880d31c92 0xe4c1d98f0d13b2) (w 0x2ea42998dfd07be 0x2cc42a48dc71616 0x1a043e18a7d0c7a 0x2b4a174c1530052)) (q (w 0x4c475480d30736 0x371c6fe83df13b2 0x14047868a1b066a 0xba46ca846f085a) (w 0x2cc45d485491616 0x1a043e18a7d0c7a 0x3cc21b2c1530052 0x4a44e18cfd190e))) (q (q (w 0xd94202840701a6 0x180c3108f0d139e 0x371c1748d951742 0x14cc5d485491616) (w 0x29f431e86811662 0xba60a980290f86 0xdac06c816905f1 0x29f431b82e90f42)) (q (w 0x54c17287c31bfa 0x5c75f40d98052 0x156a0a9c0150022 0x147428d8cff1a86) (w 0x249a0b4c51b1b0a 0x193c264891f1a9e 0x326452c87b485d3 0xd9606c89be85f3))))) (q (q (q (q (w 0xe1e6a785f31785 0x2c0a168c45f05a1 0x1b321d7c43d1db6 0x312421683b38c82) (w 0x117e1a080288773 0x2c5227ccbff1795 0x13ea28dc433027a 0x350401445539aea)) (q (w 0x157e16f82e30ab7 0x13d4334862b1769 0x28ec01480410d92 0x164c16c82df05c6) (w 0xdd41b244f5985a 0xf7444083931d52 0x3c75c803301a2 0x7e43358237130a))) (q (q (w 0x11ac7b684bb158a 0x7fc5b786550c26 0x1b2433d85970b72 0xffc2ee88bc81a3) (w 0x1aec3b888d515f6 0x3a1c5fa8b0f0962 0x23cc47888f911de 0x258c07988ca83f3)) (q (w 0x24c5ad82dc8acb 0x24e2498e811b8a 0xdd46d18f3f1d49 0x7c2b284330126) (w 0x24e32a85e70c26 0x238c77f819d1b5d 0xffc44e84071b8e 0xe7446640938126)))) (q (q (q (w 0x23944b483ff06ea 0x7fc23b847b0c5a 0xdd41ff8e2e88f7 0x11ec0498849106a) (w 0x7fc09486c90cf6 0x66c42e40938d76 0x20841ff8dc511ba 0xdd41ce83ab118a)) (q (w 0x251441e87ff1e3e 0x3cc41ff86b08337 0x66c049892706ea 0x195430985e703f2) (w 0x4a4364867b0b2e 0x1b242dc8b6f03fe 0xc84194825b01a2 0xb6416f82e30612))) (q (q (w 0x24e27a855f185a 0x62a068cbfd0051 0xa20cdc19106da 0x67c41a41f98cea) (w 0x67e6c988dd033a 0x2cc2171c6011475 0xcd4001436d8d02 0x3c3429f8c1088f7)) (q (w 0x157e32f802889eb 0x15964808db31059 0x15f631b8bdb12f1 0x175c53d857910dd) (w 0x22f410787f28b1b 0x202c2f488028b7b 0x173676088c48b8f 0x1746014836d0f41)))))) (q (q (q (q (q (w 0x17c621788a317e9 0x17ce43382051089 0xcc2266c4cd0f71 0x203a170c2e101c2) (w 0x3dc2198c86b0a7e 0x276c51b84bb00e2 0x181e21e8c9c8c07 0x384c25d84b91942)) (q (w 0x23ba304c4a50526 0xb442d441cf839e 0x202c0c3895085a3 0x85410c821d105a) (w 0x18460078d3e8433 0xa19bc137066d 0x1d7a1a0ce570682 0x10ac26f461b8c7e))) (q (q (w 0xdb41b587a08857 0x14b226fcdfd0e36 0x2d3a2a5c4e10a96 0x16fc2218d691912) (w 0x19162cc8e0c8c83 0x13f2324ca1311f9 0x54443d465788c6 0x16ec55c4661828e)) (q (w 0x320c06d85b88cdb 0x1964181854f0f4a 0x18a233fc6230c26 0x28dc25c867f0c6e) (w 0x19b445e467f942a 0x1cac1ff862915f6 0xc2416c82f30582 0x19b609482ad0cb2)))) (q (q (q (w 0x1a3670788830659 0x14cc29c871b1201 0x1c241c9877f19fe 0x21544578caf1a12) (w 0x167c04480b9015e 0x1a4e2018ea88d1f 0x2fd2350cbbb1179 0xf7419a84990d1e)) (q (w 0x4f40ca8579131e 0x126647883ff117a 0x1b6c39080050561 0xd4414782c90db2) (w 0x1cb41c0837f05ea 0x7cc384870b1462 0x2241568499000b 0x21e447b86170cbe))) (q (q (w 0x1a4c42a813d0d76 0xffc45e826711e2 0xd401b8d2111f2 0x7cc1a889e08933) (w 0x1cbc5188a5b06fe 0x99c17b81a10e56 0xb240ff8a868343 0x20dc39382b11446)) (q (w 0x23b40ce81a716e2 0x23d4002868f90f2 0x4f413381a10932 0x3aa435d83ff117a) (w 0x23dc30b865f0112 0x215400d887911da 0x23e447888f30d26 0x4a401a80371a42))))) (q (q (q (q (w 0xb9e2bd82e6800b 0x33dc25884c71a8a 0x101445e813d16d2 0x2ec3fb88ef17ea) (w 0x2244788005015a 0x23e400d887911ee 0x215401a80371a42 0x3aa2002c8f30d26)) (q (w 0x1a3c0f944998802 0x1d0435d8a5b0342 0x99c559812b06fe 0x1a8440c88f311da) (w 0x197c04484990252 0x215447c801b0c2e 0x14bc2a7835b0d26 0xdc69080050066))) (q (q (w 0x100446a41a1806a 0x1fdc47787b10352 0x1a4c42a80ad0176 0xcc297853311e6) (w 0xdc0d088f5000a 0x6741fb88368177 0xe1415e44c791e6 0x124c1b942bd80e6)) (q (w 0x3540408e0f13f2 0x1405d86930182 0xd401b8d210342 0x124c707837281ab) (w 0x3540f0822f01b6 0x20dc26382bd1bfa 0x23cc42a8195033a 0x3040d080330a5e)))) (q (q (q (w 0x1402080bb0d26 0xd401b8d2107fe 0x1cb47048e0e8183 0x7bc5ab870b02f6) (w 0x14cc34988550112 0x68447a80330a5e 0xffc45e8267000a 0xd401b8d2111f2)) (q (w 0x30606080bb0252 0x26b406ac3f713fd 0x14bc06082af00e6 0x1a4c01b81a10066) (w 0x30675480050082 0x134c6218bd711f9 0xbd416482b0857b 0x1e6c39386e905ee))) (q (q (w 0x2d5c2d681a716e2 0xffc45e8267057a 0x1fdc45786bb11aa 0x2ec09480c1015e) (w 0x14bc29981a111ea 0x185c04488f3000a 0xcc00d887911da 0x3484349885511f2)) (q (w 0x1922002c035006e 0x1cec00dc5e70bd2 0x1a0413389010926 0x22f475484010252) (w 0x32a40ab86750cf6 0x139c47c81230cc2 0x398a05dc00510f6 0x1eb437482f7055a))))))) (q (q (q (q (q (q (w 0x99c28985d9085a 0x4a408786750b76 0x100450081e3117a 0x10f42598ea907fe) (w 0x2ec2988aef085e 0x14044887b09ce 0x28544b940bb91f2 0x306038806f0152)) (q (w 0xfdc713820103dd 0x100c1ee88f510aa 0x279c337817b12e6 0x2940f988548343) (w 0x383c57789730246 0x12c4257857b0342 0xc2406088ef0082 0x1ba44ef877505ea))) (q (q (w 0x16ec2ec87ad0f56 0x1c403788f30112 0x99c55e88f90176 0x23a447c88bd0176) (w 0x2efc0ec85f88343 0x63421783871202 0x23e433f88fd12e6 0x12640948633094a)) (q (w 0x76421e818c83b3 0x10bc0d041d9894a 0x6a446a818d07fe 0x4a447988fd062e) (w 0x22bc31b87f70932 0x16ec31981d911ea 0x1c40368abd0c5a 0x126400280bf132a)))) (q (q (q (w 0x19b2036c4a510aa 0x10bc47c8de70c72 0x19d4296850b085a 0x40c298843d0212) (w 0x2402038c87b0216 0x1c447e89cb05a6 0x19ec299842f0966 0x19d429685310b76)) (q (w 0x42408581031aae 0x1b4054887b0176 0x23e424c80050112 0x1c617284de80db) (w 0x2a631b8c371845 0x23f4403820f10cd 0x4262de88508177 0x42e3fb83710945))) (q (q (w 0x82c10783710fd5 0x2d7c690410b8216 0x10b20c6c43f17e6 0x15a0d0cbeb1ad2) (w 0x219a0d4c313011e 0xa20ecc807011e 0x14342d742bd9a42 0x289c1d8803f150a)) (q (w 0x39c170832f052e 0x2bc0228187029e 0xc5e1ff80d885c3 0x1ca197c6810c8d) (w 0xcc3694385880e 0x27e43c68c6c8933 0x7fc02280af0896 0x12be20388ae8947))))) (q (q (q (q (w 0x159a1d6c3ad1d89 0xec401f811b0882 0x7340088271144e 0x128c20382af075a) (w 0x7fc25780af008a 0x15a01fc14f062e 0xf2c11f88e111ae 0x7bc3748b2505e6)) (q (w 0x53e2d4879b13be 0x7361e883c90ac1 0x1ff443542718ffa 0x1cbc5148e4311d6) (w 0x73443543b185e6 0x214a0e6c80b11d6 0x14e4592814f0792 0x3a8a0a7c3b1039a))) (q (q (w 0x9c446f41cd8626 0x103a138c85f1002 0xc5c30943b18902 0x39434643c98c6e) (w 0x341608a690846 0x18dc2028029062e 0x29a41e444a387fe 0xa421686871422)) (q (w 0x128c5ce83b10c6e 0x9c42bf814e8793 0x2240498c2d041e 0x1fc47078ea3039a) (w 0x371c25183c901ca 0x2e741d88bd70f9e 0x101475489c30252 0xa418b840707fe)))) (q (q (q (w 0x12c23a4093881e 0x28e401f40e58882 0xc543ae414f83fe 0x9c62028128839b) (w 0x22444e743c9839a 0x24c4e685e70bd2 0xfc1c244a386ca 0x128c29c83c8807f)) (q (w 0x24c4e6836513e2 0xe1601f8dc71776 0x27c41e485330f9d 0x24c4e6803f070a) (w 0x3a8a1c2c4a31d52 0x8c40c381df011e 0x30bc1d58f0d1472 0x3c320efc31506ca))) (q (q (w 0x77c0a7c20b029e 0xc5432887c913be 0x101420381291386 0x3aa404989cd070a) (w 0x53c75441df8946 0x14fc4d189e8829f 0x96408f43858756 0x12c30782a7031e)) (q (w 0x163c51d818d01ca 0x285c11881870b62 0x53c1c28f0d1472 0x371c20381291386) (w 0xc5c0078af9080a 0x3aa41b28093139a 0xec424c80290946 0x32541fe404b973a)))))) (q (q (q (q (q (w 0x14440c740e58d96 0xe4419e80e516ca 0xb84601822f0726 0x101434383170252) (w 0xe1413840e598fa 0x14e421680e51e1a 0x371c220803d0062 0x377463e84bb139e)) (q (w 0x27c42698ea3015e 0xec40ef804b007e 0x27340148499173a 0x128c75483650126) (w 0x4b4786403187fe 0x11cc395818f0efe 0x26ac12f83890dd6 0x383c21f8b4f139a))) (q (q (w 0x10b40d084d70202 0x71c1d886791b8e 0xd1c0018f1b0b7e 0x101c4e18ea906ca) (w 0x7fc51c403f87fe 0xe4c1e185e90422 0x37c44f88391139a 0xfc4e7855d0502)) (q (w 0xb64508867b0d0e 0x101409482c104ae 0xc41a383651d52 0xa415683ff01b2) (w 0x16c201fc031048e 0x27c4599804b990e 0x1afc334842d0aba 0x16fc1b280310d0e)))) (q (q (q (w 0xd1c00183ff0c7a 0x157402589f08127 0x12e1ff83650062 0x165c78682010709) (w 0x2fc09489f1024e 0x101c202855d0972 0x139c2168dc70096 0x17a4049867509ca)) (q (w 0x18b431e8637139a 0x16fc4e78ea906ca 0xfc75f83470006 0x802025c3ff0062) (w 0x13d2049c1ff1472 0xf7c2b08ea3024e 0xd9426b86690d92 0x36043d685d8817f))) (q (q (w 0x23c2178c5d04be 0x60475189850722 0x1a240908a39030e 0x24c05f8675021e) (w 0x138c0da819f1b8e 0x27c451d8bdb0b2e 0x10142ae89c30252 0x3aa41b28031080e)) (q (w 0xc2df89cf0b76 0x18841d883ff068e 0x28fa05fc3470006 0x7fc2998a171ec6) (w 0xf7c33d85b70b62 0x157436686c713e2 0x12c1d88621017e 0x3afc1a380030b7e))))) (q (q (q (q (w 0xffc75483650062 0x6847a389ce8097 0x157205fc3650a66 0x2fc2d889f10032) (w 0x5c2028129062a 0x1afc319863f139a 0x33bc5178ac50cf6 0x3aa402586730c56)) (q (w 0x3afc1a3800306ca 0xa401883ff007e 0x64653840e8033 0x27345c18386807f) (w 0x30431686330c6e 0x12141b28cbb00de 0x1014094804b939e 0xfc2df85bb0032))) (q (q (w 0x661ff840f0052 0x135c3268ae70a41 0x371c0948671062a 0x10142178e110bce) (w 0x9cc6908d25198e 0x48c2df8e1f02a6 0x18cc0148ea90032 0x103c31b89cd0c7e)) (q (w 0xe146e3403f87fe 0x3afc78681570416 0xa2c7518f5d030e 0x270c6a887c913be) (w 0x27c420284070252 0xfc4e7855d0bd2 0xc43198637139a 0x3aa41b280190246)))) (q (q (q (w 0xe1201fc40f07fe 0x16ec025406f8416 0x3c340a28ebf1bda 0xe347548dc700de) (w 0x270c20281290032 0xa42078031080e 0xffc1b289cf0bd2 0x1214652862c8097)) (q (w 0x82c1d58f8880df 0x371c0258f0d139a 0x1bc75f8157028a 0x6401884071386) (w 0xfc1ff8ea906ca 0x32a458f404b881e 0x16fc63184851d7e 0xa4207803f0096))) (q (q (w 0x6600c83ff0062 0xc62f082a71a05 0xfe23982a90c29 0x7f2025caa513d1) (w 0x32c2052c1ad014a 0xb0205fc5df0a52 0x18e4150865905f6 0x292060cde70902)) (q (w 0x5fc29540a5844e 0x208c6c3895081cb 0x10cc6e34101918e 0x47e11984f8821f) (w 0x1b32090c2031b91 0x32a093c3f50c86 0x12444f140438086 0x4b61d0837e8197)))))))) (q (q (q (q (q (q (q (w 0x11fa089c53f0225 0x1da421d8c450002 0x1254530826b0e32 0x16ac5c385410b16) (w 0x29b45478a290b5a 0x13243a587510ea6 0x1dfc3ec851e8003 0x109c5a641458e12)) (q (w 0x1bc1818c8e829f 0x18f43668c1b0c5a 0x153424084b91476 0x55e07c881d160a) (w 0x3b4a0bfc4011e19 0x6063ef86950cf6 0x10520c6c3df0d99 0x6043aa818d14a6))) (q (q (w 0x18f40bf8129062a 0x20b42f48b050a66 0x55c25280410a9e 0x153454988251032) (w 0xd120bfc54f0a8e 0x5fc41484ef0c72 0xa20bfcb050a9e 0x63624e8181936e)) (q (w 0x7fc40c8493147d 0xf5416085b7080a 0x29a41ef861b0906 0x1b342df867b0c52) (w 0x14cc5498ed30c7a 0x12940bf818d0a8e 0x2c142a7882d02ae 0x20420abc0f90a9a)))) (q (q (q (w 0x180a0bfc8ad075e 0x276c0bf418d8892 0x55c2d88a3b0082 0x121407c41578052) (w 0x1c41718a7482ff 0x6b62cb85b4831f 0x18dc3dd8b210ad5 0x16042c18a60836b)) (q (w 0x77e20180d2838f 0xa2101c8231e16 0x10f41df4227865e 0x18bc014426b885a) (w 0x80e101881884e7 0xa064058091124d 0x25244a685e90201 0xbd2080c95119c6))) (q (q (w 0x28c41308da9051e 0xa2e385872d0e12 0xa3e395877f0ef1 0x3f12150c12b02ad) (w 0x19e401442a7833a 0xb8e26b85bb05c3 0xfaa17dc9ef0241 0xa2181c7130e8a)) (q (w 0x1043e143179436 0xa861508d96865f 0x395a19ecd250051 0x4c00780031402) (w 0xd1e3088028868b 0xaba1c2c59314c9 0x20e447740938126 0xe3634180288713))))) (q (q (q (q (w 0xeae3f7820b0fd5 0xeac10f820f101d 0xebe53480288757 0xa21d8c67b1ac5) (w 0x1a1401443438686 0xf0e3448028877f 0xa21e4c6730051 0x16fc01443eb8ce2)) (q (w 0x110650080288877 0xa2239c66b0051 0x19a4014447f8cde 0x128e34080288907) (w 0xa2257c6870051 0x139401444b389c2 0x137e2738028898f 0xa21a4c3490051))) (q (q (w 0x2f6c01444e18f86 0x136e26d802889c7 0xa2272cc650051 0x2cac01444e79356) (w 0x13d65ac802889df 0xa227ccc630051 0x22b4014450b9146 0x144661e80288a1b)) (q (w 0xa2289cd4d0051 0x319c014454d94ce 0x159e6ca80288a9f 0xa22c5cc9b0051) (w 0x31d4014458f9962 0x16be6fe80288b57 0xa22dac71b0051 0x387c01445bd9a2e)))) (q (q (q (w 0x178651780288b7f 0xa22fcce050051 0x2ad40144603991a 0x18a670880288c23) (w 0xa2317cb490051 0x2f4c01446479742 0x198679780288c93 0x1dba334c7af0051)) (q (w 0x104014465f8cbe 0x19ae37b80288083 0xa2336cb1d0051 0x3bf4014466f8e46) (w 0x136626c80288ce3 0xa2339ca750051 0x65c01441f783ee 0xb961728028832f))) (q (q (w 0xa2169c2d30051 0x15f401446758f42 0x122624480288afb 0xa215ac2b50051) (w 0x78c014436d86da 0x17c62f8802883c7 0xa210dc21b0051 0x190401446458c8a)) (q (w 0x6860d080288c83 0xa2002c0050051 0x1c401440bf817e 0x152e2a5802880e3) (w 0xa2036c06d0051 0x63c01446799a3e 0x19fe4098028831f 0x1fda014c32f0051)))))) (q (q (q (q (q (w 0xe741b2432f9d02 0x383c4b6468193b2 0xec2341c309062a 0x391c49c43b187be) (w 0x305c0dd81e08d0b 0x193c07e864c8d0f 0x1a262648b6681fb 0x2762346c4271e51)) (q (w 0x122c45e468f8806 0x22f2245c68f030e 0x205434788510416 0x42634781090916) (w 0x288a1b5c36b0779 0x124c2c643bd8466 0x21440bb8597117a 0x7c40a88d30212))) (q (q (w 0x122e462868f1aea 0x16dc07b8b2d13fd 0x27642cb85b1160a 0x22ea245c3bd0916) (w 0x30722c6c6bb0802 0x1d3c4d0859715b6 0x124c44f83c113b2 0x424462858d117a)) (q (w 0xef43f9853311a6 0x1a4e02085b08b1b 0x6b2245c3710915 0x16362ca83710b1a) (w 0x38ec1d383a31d21 0x2efc0bb8dbf0b42 0x122c200889f0b2e 0x6f408488711192)))) (q (q (q (w 0x27641e2868f10a2 0x205445e83bd0fe6 0x29f21d1c58d0462 0x1b3409382db158a) (w 0x17f451d8dac85b7 0x66432c832106ba 0xe146d643a78152 0x19641d38eef158a)) (q (w 0x3be21d3c1990786 0x74c245ce7d01e6 0x3bbc56b8ac51892 0xf0c33d86590652) (w 0xe9c2cf84a30332 0xf0c0cc846705b6 0x864424419985c2 0x89475141d39202))) (q (q (w 0x100c10ccea913e2 0x37c21d3c8af05b7 0x10b21d3c3a70652 0x85410b458d8b26) (w 0x281c50f8e991cfa 0x12bc1d385970b1a 0x7fc32186cd0d92 0x36210ac6431882)) (q (w 0x87446f43a787ea 0x156a2c6c8d5106a 0x17ba2c9c3fb0c86 0x36b473e801f073a) (w 0x8542d0c37701f2 0x19ec36685970afe 0x3be432183fb0d92 0x143f845ef8b26))))) (q (q (q (q (w 0xf7469c8fcf11de 0x3cc75488f50fee 0xe541f645fd88ee 0x3a0c44c84170d76) (w 0x179c2ea87ad0eaa 0x258c4058da30caa 0x256c44d8901128a 0xebc2dd84730bfa)) (q (w 0x3bbc1dc8129158a 0x385c18483290642 0x96c1bb85ef1c1e 0x6f410a82c704ae) (w 0x165c2bf86450b26 0xfec364867b0d9a 0x2d0442943218c86 0x20d446e88df11b6))) (q (q (w 0x27721dcc377003e 0x34ec2f383fb873a 0x8541b28a7d1d52 0x3ec453e4593878a) (w 0x1b34364850f0b3a 0x190c1e2859305be 0x168477c45938642 0xb7c5ef83fa8b43)) (q (w 0x190c09386cd11d6 0x190c24543fb842a 0x33c6b145ef842a 0x17bc7d8859d095e) (w 0xfee2c9832107f6 0x143c2ce8fb11cf9 0x23541fa86cd0d92 0x164c190864307f6)))) (q (q (q (w 0xfec1d3855a87f7 0x19ec5cc43a78c86 0x7dc17243a7874e 0xf146988a7c87f7) (w 0x3aa434083748b27 0xf1410a837706ca 0x164c16f86c90cf6 0x14cc51f45938c86)) (q (w 0xbb446a867b0b62 0x190c09386c711d6 0x2aec1ba45ef87f6 0x23ac17688d5019e) (w 0x6c4cc40cf8c86 0x23e41338e7d1a5a 0x1b2433d80f30037 0x328c09480cf07ea))) (q (q (w 0x164c2f78a3b15ae 0xe9c1fd8643042a 0x1ec15845fd86ee 0x1cb40e282f70d6e) (w 0x484383870b0e06 0xb74390819d011e 0x61c6e286d90fee 0x17f4559839f072e)) (q (w 0x23cc41b88f904ce 0xb1c07988f710f2 0x328c094857f0642 0x33c1fa86c90cf6) (w 0x164c2f78a3b15ae 0xddc10a83a707f6 0xccc16e407b8c86 0x2acc0c38dc5065e))))))) (q (q (q (q (q (q (w 0x228450940f386ee 0x1d2c77c897b1a5a 0x258c6d180f30826 0x4a4067807b1202) (w 0x190c51d8ad71946 0xe9c2c985ef07f6 0x3aa203dc377042a 0x4a433d89010036)) (q (w 0x1b2451d8ad71946 0x1ec1ef855b0d9a 0x127c562401b8c86 0x179c4b18da3082e) (w 0x284c1ba83091dde 0x190c12b825b1a62 0x19ec10a801b0916 0x28ec56b8ca30252))) (q (q (w 0xf7c2ad86cd0d92 0x6e1bb864300f6 0x368c17a819d05f5 0xe742068e2f128a) (w 0xc0a067c08f06ee 0x23cc48086bb073e 0xb7406788f710f2 0x2acc0c38dc5065e)) (q (w 0x328c094801b06b2 0xb1c1bb8a3b15ae 0xf7c366855b0642 0x168200dc64300f6) (w 0x143c00d859d1f62 0x1b242ad857f0cf6 0xc8403d83df0d9a 0x1b6a00dc643042a)))) (q (q (q (w 0xdec1bf80f506ae 0x33e26785a680f7 0x11b2079c3f90cfd 0x3ce08280f30c6e) (w 0x416194807f01d1 0x5c195860b0cb5 0x312402780f3020a 0xabc0ff88af00e6)) (q (w 0x84c7078e7c802f 0x84c3dd8e7c81e7 0xd8c6b180028243 0x4840c981c586de) (w 0xcac68c83f90232 0x13c082821301e6 0x7fc15788af00e6 0x62c0a8888a81e7))) (q (q (w 0x9b2090c1d500fa 0x66c0ed81511d9a 0xcac6cc83f90232 0x4140908c6b0a32) (w 0x3cc0ff8073009e 0x166c00b842d115e 0xfba090c2af0b32 0x2f5470d81630ca6)) (q (w 0xcac6cc8e290336 0xabc0278105002e 0xcc44541db83fe 0x39c0ea807d0316) (w 0x7fc09081db18d6 0x22bc0798073009e 0x16642cd8017085a 0x1eec6d64121855e))))) (q (q (q (q (w 0x166421680f30242 0x3572079c2af0b36 0x16642cd842d0f76 0x312090c0f3055e) (w 0x1f414680a7138e 0x29e07480e703aa 0x35541fc81c517a9 0x1cc0278121014e)) (q (w 0x10b400b81ff115e 0xabc2cc859b01e6 0x3466485de802f 0x160028e7c814f) (w 0x3ce6d883151cd1 0xb5c14a835907d9 0x2edc4f48db1039a 0x2a3c3cd87550992))) (q (q (w 0x234a090cc990f2a 0x2684518869706fe 0x76e16682b0838b 0x1ee210ac57f1a95) (w 0x1d24445425b89a6 0x41c24c816284db 0x19d430741638032 0x10b40278475158a)) (q (w 0x944125825304aa 0x1edc621815f048e 0x640838c7d031a 0x58c25985290a4a) (w 0x221c2008ebc809f 0x13c4c28107016e 0x12ec0b1852902a2 0x57a027c1630a52)))) (q (q (q (w 0x41c00c804f13b6 0x58a027c1630a4a 0x16e2027c04f01f2 0x41c0b0822b17de) (w 0x16e40fa84ba816f 0x126405b85250a52 0x1c205bc019009e 0x5820b1cd2917de)) (q (w 0x58600c81070932 0x2d60b085250169 0x34a427485051599 0x3daa0fac0b5020e) (w 0x2d424281f502b2 0x4a205ac04f020e 0x1024439878f1a02 0x1e7429a8f711986))) (q (q (w 0x56400c81070246 0x2d40bf8525009e 0x95433840b582c2 0x41c242825304a2) (w 0x13c05a814d0292 0x5862ed804e816b 0x148400f40b5816a 0x135c091842f0a52)) (q (w 0xc59f834a82ff 0x10ec653824683eb 0x11540b0822b8c22 0x14a401d84e90852) (w 0xa01dc0b5020e 0x91c1258ca90c62 0x2eb20b0c0b5020e 0x94e02780b50076)))))) (q (q (q (q (q (w 0x94c0b080b90979 0xee01d80b5009e 0x3afa05ac78302fd 0x58602781070806) (w 0xee01d80b703bd 0x7d205bc04f0292 0x2dc0b041df8806 0xee01d804e816f)) (q (w 0x5346948f6f03bd 0x13c08380b70076 0x4c4096403b8032 0x81409e864a809f) (w 0x5c432b8172816f 0x148c6754107891e 0x4c635b8906825b 0x586482813d0839))) (q (q (w 0x77e59185490319 0x7d646b86bb120d 0xc2470742058802 0x9561ce841704a7) (w 0xa3621d870d0341 0x243c21d801b1e49 0xa561e282050262 0x56a17dc28d0319)) (q (w 0x235c17d843b0b56 0xa56098890f052a 0xcd412f84f51bb1 0x24541ce8b9f1b52) (w 0x10ec30188ed0e1a 0x1d0c5168da51206 0x4f420e87850f02 0x8144528295120a)))) (q (q (q (w 0x243c1bb841b0832 0x100c42b42958262 0xa560fa829505f7 0x16e4484821305f5) (w 0x2f5c48a825503fe 0x1d542528de70de6 0x17643d681f511da 0x22941338419083e)) (q (w 0xc0e14a890d040a 0xc0c4818da505f5 0x7d43d587750836 0x106420f82670bb2) (w 0xa544868205114a 0xab412982f08607 0x17643d686e90606 0x106410288a504ce))) (q (q (w 0x3a7414a890d083e 0x107c20c8ab8852b 0xdfc0f482fa8607 0xa54488831505ea) (w 0x165448441e9873a 0x23b442b80930426 0x634481432183fe 0x106c20c8da502c2)) (q (w 0xc0c4868a4b14da 0xddc2fc416192f6 0x22e21b1c131121e 0x10541ca83990596) (w 0x1ba44f28321082e 0x243418187ad0eaa 0x21f4485840306c6 0x23b418a83c5000e))))) (q (q (q (q (w 0x229409882951222 0x1d0c0f489e88607 0x2f0c3d687550dd2 0x244420f841904ce) (w 0x2822190c39d052a 0xcf436c85e706be 0x21f4485825f04c2 0x39a130c2951222)) (q (w 0xcf41ae82970536 0x193406485e70ff2 0x1cfc0448a8f0c9e 0xc541bb81e905ea) (w 0x7fc21d82951222 0xc8448683af0c66 0xc4401041e9914a 0x26bc51887bf06f6))) (q (q (w 0x1c8413081e90e56 0xb2c1d782b10c66 0x1c43e890b055a 0x244418a83c50012) (w 0xc84486839d052a 0x3ba2003c8a5121e 0xcf41ae881b0532 0x1a642f3853302d6)) (q (w 0xcd41e4867b0d2e 0xddc1bf837b0246 0x28c44d081ff0876 0x19ec5f089088013) (w 0x1a5c34d86330b4a 0x2d3c2f3864d0ca2 0x1efc004825f067a 0x244439589af1342)))) (q (q (q (w 0x206a010c43b052a 0xcd40c8837d02d6 0x14cc31783c902fe 0x1dfc34b869b0cf6) (w 0x10ec1bb89a11462 0x39c3fc416b83fe 0x5ac3e086510192 0xc42f3803f0546)) (q (w 0x22415e833d1a06 0x8417882f304be 0xa544888315000e 0xc84486843b073a) (w 0x7fc48788a5122a 0x179c01f816a800f 0x97c15e833d0062 0x1c208874f0012))) (q (q (w 0xe7414a8911062a 0x2454190890d0876 0x283a003c90f114a 0x1b3c42b82bf1f0a) (w 0xebc27c810d07ae 0x18cc31783c902c2 0x1a6c326867b0a66 0x245414a89110d2e)) (q (w 0x58417d40098876 0x1bac1568cef0342 0x242f3833d04be 0x1d444d789a1151e) (w 0x1c20b874b0e9e 0xe74190890d0876 0x23b418a8303122a 0x4c448782951222))))))))) (q (q (q (q (q (q (q (q (w 0xaf2003c55f114a 0x1c0fa400984ea 0x8621d8174800f 0x16c2003c205000d) (w 0x3bbc70740c9870a 0x10ec5c285bf158a 0x1aec1ff88d68263 0x1e4838007117e)) (q (w 0x128c03884a70a91 0x33bc54c848682c3 0x163c1b483db0476 0x139c14e83eb05c2) (w 0x10ec66f800f001a 0x144a0b5c2bd04f6 0x20340c141758876 0x26840e28a5b0d32))) (q (q (w 0x9bc178872b0e5e 0x124c20182330cf6 0xc242de832d0792 0x196415687e305b2) (w 0x14cc67785b7088e 0x19044ba842d0a16 0x13a4668835b0082 0x179c12f816b02ea)) (q (w 0x10ec66f84e7053a 0x4a4006800f0072 0x9cc15e827b04f2 0x5ae15e827b0876) (w 0x1a4a0bfcc311ae1 0xc146778cd10342 0x10ec2ef82bd0602 0x5d427441c582d6)))) (q (q (q (w 0x33bc3c480130b1e 0x100418083050c22 0x5ac21d85df057a 0xe2c170416b838a) (w 0x13d20bac2bd0876 0x5ac15e843b0716 0x71415c84e8838b 0x10ec67781a102ea)) (q (w 0x5d6009816b057a 0x5d403b85e10475 0xaf4273829d0876 0x64243417582d6) (w 0x185421383ff193e 0x9dc273829d0876 0x5d60ba82bd02d6 0xb8434f81fb0b61))) (q (q (w 0x180410d838b0792 0x5d20e2c29d0876 0x139c15e81c50262 0x1afc2d8413182d6) (w 0xebc216844301a2 0x4c421d8cef0342 0x5ac27785b082d7 0x5ae21d8cef0342)) (q (w 0x13bc35f804101a1 0x131c11540d18b62 0x10fc21684af0c5e 0x189421d80d1089a) (w 0x4c431e81a102d6 0x16c42918bae81a3 0x138c3f48181084e 0x5d621d813101a2))))) (q (q (q (q (w 0x3aa20e2c43f1939 0x7a60f88281147e 0x26843a5869d0ac9 0xa840f4870912fa) (w 0x8cc24985e704de 0x301c20489d906e2 0x14cc0ff83fd080a 0x3aec1ef83d517ca)) (q (w 0x2b542db82e10cf6 0x1b3427085b10c36 0x1fa40c081751da6 0x138c27c8077038a) (w 0x5ac098843b01a2 0x4c60d381ee81a3 0x1040b0416b812e 0x82c1cd8a4482c3))) (q (q (w 0x82c6fa8dc082eb 0x21e11c80868303 0x21a06ec0dd1b21 0x1394216408793f2) (w 0x91a0e2c63d0c46 0x14cc1a3852f088a 0x1ec1bf86990246 0x224c4ab88cf060e)) (q (w 0xbdc39589a11462 0xab423280290d06 0xc2c1878fd90abe 0x91a03dc4f91606) (w 0x13ac29681e989be 0x7d621389ad1b6a 0x137c298843d068d 0x219c03d852683f7)))) (q (q (q (w 0x3f6447e81fb02aa 0xffc3138623119e 0xaec09483c503c6 0xafc0fa88290c82) (w 0x7ee0ba88fc80f7 0x81643388291246 0xcc4678fd90976 0x4a4091815d02b2)) (q (w 0x11140fa86410576 0xce15f807b048e 0x834102811d1c65 0x20a415688670256) (w 0x14bc582894d03ea 0x1ec12384450066 0x4a47ec88cf084e 0xce15f86410576))) (q (q (w 0xca03dc0b91535 0x1f4a019c3ff0806 0x2e601981c50082 0x14b208ec3f71895) (w 0x14cc4c884831b6a 0x19ec2578d1b1cbe 0x1b244a6896d057e 0x1b342bf8a3b12ca)) (q (w 0x23f400c855b060e 0x2e41ea81c5023a 0x14242b640338066 0x16c14440b98a5a) (w 0x1f6c65783811b52 0x47600389df0e86 0x20643fb820910a9 0x17142b3415d8756)))))) (q (q (q (q (q (w 0x325c25b41c58c8e 0x160457b41f5844a 0xb9a102c0070b06 0x2845b484b10aee) (w 0x86e10f83c08413 0x10ec19e8aa90791 0xdfc19a825f0006 0x8ae51889a106fa)) (q (w 0x8ce21681a119c1 0x7a6296897503d1 0x301c15486a50311 0x1a24683846703fe) (w 0x10bc0cc89cd0566 0x3cc44ec834301fe 0xb84298862f13e2 0x109c26f81e30cc2))) (q (q (w 0x7a4346853308ee 0x12040148cef00ee 0x8cc068863d09f2 0x3fe07c843b09ca) (w 0xaf42ff82d502fd 0x91c22784e70a16 0x120424b802901fe 0x18f467784f900ee)) (q (w 0x10ec2728233084e 0x12cc296402981f2 0x7c472281ec80ef 0x15d42d440ff800e) (w 0x2a60548c3082ff 0x56a0c4c38d03f1 0x120c60e40a98152 0x121c58280870c62)))) (q (q (q (w 0x21e020800d0806 0x18f467784830d8d 0xc1c15b8807010e 0x9fc01980410c92) (w 0x14bc54d855f0052 0xbc57f803d006a 0x219c12f85890072 0x23f420081290806)) (q (w 0x139c29482e0805f 0xa742af80290876 0x1004017828504fa 0xb44209402f8b12) (w 0x1c0c3a58791082a 0x317c103870712fa 0x25344f58f5d08ca 0x15844148807030e))) (q (q (w 0x24c4228e8d0cee 0xf7409483df07ee 0x25044ab88930802 0x1c47e840310ce) (w 0x11741f38e2c807b 0x1d5c3b0871304ba 0xc3c18582b10e4a 0x1cb43a582f505ee)) (q (w 0x1c24385897d15f6 0x3d740ec408798be 0x257c7ec808708ca 0x24c20086110252) (w 0xf430f8075108a 0x154201886711fa 0x137c3ce89410066 0x162446789571126))))) (q (q (q (q (w 0x119203ac3c50c2e 0xadc04388071eba 0x24c20081291fb2 0xc1c47e861f108a) (w 0x219c4a08317007a 0x224c02a8403057e 0x185c2c488cf12ae 0xf64af8075078a)) (q (w 0x2c141ee8073181d 0x143408181470a66 0x100c6f2842d1666 0xc5c4b6830711fa) (w 0x19ec2c480330cd2 0x10ec01e879d03f2 0x21e2af807505c2 0x20a40948fd903f5))) (q (q (w 0x5540a388670802 0x21c49183470246 0xb8421d803d0f3a 0x1624467855f00ea) (w 0x29ac18480e2807b 0x201c0c3862d0936 0x11944af8fd90666 0x233c47e81811052)) (q (w 0xa431e892310ce 0x1b1c0498483186a 0x10431e8cef07ee 0x544275854b085a) (w 0x219c47e81811052 0xcc1ee840307be 0x162446784010252 0xaf203ac923007a)))) (q (q (q (w 0x4ac0ba4087889e 0x4a44fc8fd91052 0x6cc1fb840113fe 0x342c488cf10ce) (w 0x100c47e803d001e 0x248c017803d010e 0x6ca071c04100ea 0x1114216840301aa)) (q (w 0x34020866901c6 0x1d603a803d001e 0x20a4293807b10cd 0x4a457189f91fb2) (w 0x10042258c7d1bca 0x233c017803d010e 0x201a017c8fd0b12 0x6dc3a5821b18fa))) (q (q (w 0x27e4414839b06f6 0x4a40108fd91bca 0x23f446784010896 0x15242da403d866a) (w 0x1d0c1bd8393060e 0x12d421785d90f5a 0x10042dd81291fb2 0x1844796895f1bca)) (q (w 0xd2401e8249090a 0x1624467802f066a 0x219a017ce950066 0x3cb423b84031b4a) (w 0x4a47ec85d90b76 0x1cfc51689d70802 0x233c578812306fa 0x92419a89230b12))))))) (q (q (q (q (q (q (w 0x157c01780750692 0x119201ec95f1d2a 0x1cfc51684b10806 0x100423b8129116a) (w 0xc1c01e847f1e5a 0xcd4491858911fa 0x3a5403a83490492 0x11a4038896d085e)) (q (w 0x157c017804108a6 0x18f427280a6807b 0x1ee20083af0876 0x201c1848f611051) (w 0x119415b82f501e2 0x1cfc396840310ce 0x25b4183806b116a 0x9cc55e8f2d002a))) (q (q (w 0x3f6447e88cf1a5a 0x562c4807b0252 0x2d2c2a881790199 0x100c433846502be) (w 0xc1a035c8cf0246 0x179c03583930ace 0xe0439f89d70baa 0x11fc578852b0246)) (q (w 0x4a47ec80150b76 0x257c22f8335119e 0x1d41a4824900f6 0xf402084010b12) (w 0x1d41a4824900f6 0x3a542af8033005e 0x27fc21640158b12 0x20a40a884eb0a96)))) (q (q (q (w 0x233c094846501e2 0x219c03a83350b12 0x54200804111fa 0x100c74a855f005e) (w 0x157c017807507a6 0xe404340159d2a 0x112456f402f8052 0xe64e286988067)) (q (w 0x16a201ec1550051 0x253404189eb1e42 0x27cc00a88e680d7 0x16a41ab8204802b) (w 0x11644d087910d32 0x2dec5b5870912fa 0x1d609e87db16fe 0x255c47e83070426))) (q (q (w 0x81203dc96d119e 0x1a6c2d4835708c2 0x25f44d087910d32 0x7b45bd8b6d0e12) (w 0x21e26f84788107 0x2a053c0070dad 0x1c36e400b800e 0x35600386de819b)) (q (w 0x2982071c0070929 0x1c3684103800e 0x56e00386d482ab 0x168a0bac00716c5) (w 0x1c7054179800e 0x66600381a48303 0x9020d2c0070355 0x1c02b41ab800e))))) (q (q (q (q (w 0x6ce00384fc80af 0x15620ecc00706c1 0x1c26a41e9800e 0x81600382ee83f7) (w 0x20d4c0070351 0x1c0e34001800e 0x1e0038106838f 0x1e440b881bf0b51)) (q (w 0x2184384897d0df6 0x84c1cd812b0cee 0x6fe2008282820f 0x67a034c1bd00d1) (w 0x14ec031419f83ce 0x22bc085805280c7 0x40e0aa81028217 0x86e1be867d0672))) (q (q (w 0x1be31c806f0181 0x82c4a680851051 0x219c2f980bb0426 0x160c0d940bb91fa) (w 0x16a42d68463003a 0x1bf4514817302e2 0xdf45b6805b0e82 0x306095820d0f7a)) (q (w 0x16b400e81a7000d 0x5cc0f68a0d0b52 0x83437e8a5b1452 0x1bd433140078256) (w 0x5c407784ff022a 0x6aa00ec357041a 0x942c184610436 0x28342d485ad034e)))) (q (q (q (w 0x1bfc4be879b03da 0xdfc1ab801d0df2 0x1f743a08aad0d36 0x83409580c1000e) (w 0xdb442640078a8a 0x10fc17e401d8ce6 0x30621d858e804b 0x3be46a821310a5)) (q (w 0x9c22d8155038d 0x68c2b984ab095a 0x56c0a0402782d6 0x544022819a822b) (w 0x5560ad87628283 0x14b20b5c1511735 0x34aa0b8cf930a0e 0x8620b9c55502a2))) (q (q (w 0x2ac01b840306b6 0x4bc088403782b2 0x44627585511f22 0x8a40b881c901c1) (w 0xb6c02281fd001e 0x56401b8a9b0222 0x204605412f83fe 0x100c09789ad01c2)) (q (w 0x44416d804503fa 0x7fc0ac80371536 0x4461138548806f 0x3c006811f0371) (w 0x2ac20181fd01a6 0x2ae01b815903fe 0x100c751821f1d51 0x2ac01b822102ae)))))) (q (q (q (q (q (w 0xa7c16f8010806f 0x2a8a055c0e903c2 0x1fc2168011088a 0x3e6c070407f8102) (w 0x5660ff8045025f 0x22bc2d984eb0b21 0x56601b81ff02b2 0x16cc2c88047025d)) (q (w 0x7fc0ac807302ba 0x16e40394047806e 0x5ca097c03703fe 0x5662d9859103aa) (w 0x6440c5811b00fd 0x56445780450282 0x7fc023812f02a2 0x1140b84047806e))) (q (q (w 0x11c100805302a2 0x11e01b800f03fe 0xeb40b5836b03c9 0x41419580110232) (w 0x114074855702a2 0xabc4d6808103fe 0xdc0238551115e 0x11fc67783e480a7)) (q (w 0x2ac16f83910582 0x341ff81bb0d0e 0x3a40c28035001e 0x2040ff80e1015a) (w 0x1caa01ac8af055e 0x99c00282f50cda 0x237a002c0890bd2 0xa4075407f81de)))) (q (q (q (w 0x2ec01a8109000a 0x30d432f804100a6 0xc242ab82cf02a2 0x2bc056812901d2) (w 0x2040ff804501c2 0x154445782af135a 0x572002c037008e 0x1cc01ac201023e)) (q (w 0x27c2002c037000a 0x12cc29540379eae 0x11e01d852a808b 0xd1a029caf5087a) (w 0x18642db4081828e 0x9aa055c0d303fe 0x1632056c0b1198a 0x20475f80a51e7a))) (q (q (w 0x27c410e8219015a 0x152c01480f91d52 0x157c055814d000a 0x20605581ff1472) (w 0x2040ff81ad0125 0x20401b80ab0aa2 0x1f402081e08103 0x2040ff81b11eba)) (q (w 0x6bc08b808680fb 0x204002826d0882 0x1f2002c2af00e6 0xabc00288af07ee) (w 0x10b2002c0f90102 0x1544254407d887a 0x100c0028035000a 0xa8c07340058102))))) (q (q (q (q (w 0x20631e84e0806b 0x21e2978cd30a61 0x29614b82a30bc5 0x2b72055c0e31a95) (w 0x14fc4f640ad8b76 0xe0419a82e2815f 0x37ca05dc2671c7a 0x34e3ef87d50e86)) (q (w 0x23ca070c43b0151 0xe7405b40e389e6 0x2de462883d128a 0x3be1e183f91ac5) (w 0x32ba082c3270cb1 0x3543d14119949e 0x10cc10440d584ba 0x5060708a7c825f))) (q (q (w 0x34453e4147894a 0x4f40148dc682a3 0x12246b741598246 0x1224689416b9702) (w 0xa3453e41719702 0x920b9c141031a 0x196a012cc49165e 0x5c40c2c5ff064a)) (q (w 0xecc50b418b804a 0x3241ef8385046e 0xee431d80d102da 0x6fc09e818b033e) (w 0x6420588bb05da 0x235447581731b8e 0x1aec0a0855f03ce 0x12ec17f8f328283)))) (q (q (q (w 0x5ce0c68449051a 0x5040a380191231 0x12240c28f108317 0x5cc6e380b7004a) (w 0x24640f3801b0816 0x231447988dd028e 0xe22012c1410316 0x79c0e78cbf06e2)) (q (w 0x3440c38ac6816f 0x42c05b855f006e 0x51c01281ff000a 0x66436c402583ce) (w 0x14cc0c68f4c816f 0x50601289cc8217 0x4a477f89f703d1 0x21d446f84c9080a))) (q (q (w 0x3cc435d81e711c2 0x5ce4188270828f 0x51e0a3891911ba 0x7b46a580271931) (w 0x8ac38487930ee2 0xbb446f84c902b2 0x238443a88eb1176 0x5040a386bb0abe)) (q (w 0xf2c0f640279e62 0x8ac3a787091c5a 0x2514462839d02b2 0x157c0a3802711ba) (w 0x9e2af81510282 0x9a019c0330319 0x1e4c0bf41418032 0x42c0ac822b0106)))))))) (q (q (q (q (q (w 0x23ac45d82ed11be 0x3440a0802711c2 0x20e53e86bb0abe 0x7b43a783cb1c59) (w 0x371c34284bf0456 0x10ec0ac89390066 0xe744a088dd01a2 0x20c4628a7d128a)) (q (w 0x157c01280270282 0x54403f40259d52 0x1aec012855f03ce 0x9c0a88faa804f) (w 0x96012855f03ce 0x1d4c0008a290f2d 0x8ac3a740018992 0x17242e58b7c804f))) (q (q (w 0x1fe09c81f08067 0x20e11e86eb1125 0x42e28a83670695 0x32a0a0c31f03e9) (w 0x10346a7865105ae 0x32e2f483a50752 0x1a6a0a3c2310359 0x104c3a789a10fae)) (q (w 0x1af42be41518bd2 0x104441816a82b3 0x5fe53e816b8152 0x6c707832502a5) (w 0x6445d81858816 0x29f407781e702fe 0x22ec00c88d882ff 0x1d5452582550f6a)))) (q (q (q (w 0x3d34721879b0f22 0x29f42cf817f1b8e 0x5fe01289cf06ca 0x237c2cb815902e1) (w 0x9c20b8ca7d02fe 0x238400c88d903d2 0x143475f417f90ea 0x312463e8f5d0aaa)) (q (w 0x38b20c5ca7d0082 0xc643aa89a11b9a 0x352c31a879b0f26 0x10820ccc87511c2) (w 0x3d7443b81171d86 0x1340cc88d918fa 0x3b1c75b8153050e 0x205c751822f0316))) (q (q (w 0x22ec17680070282 0x1a453e819502fe 0x19742f4887511c2 0x23742ba857902e2) (w 0x944e78365033e 0x6467f88ba809b 0xbe43c888d91496 0x1346e38f4d1c86)) (q (w 0x944e783650b3e 0x15d42bc81710cba 0x1f22026c19f11ba 0x23640948cf90352) (w 0x21d44708019080a 0xf7c5478c1e80d3 0xbb420b81510ea2 0x47c3fa831f00d2))))) (q (q (q (q (w 0x944e783650bd2 0x8143bb40698b2e 0x236409483151b4e 0x21d44708019080a) (w 0x14cc0a3838e822f 0x22ec176813d0bae 0x165c0348dc7022e 0x5c432e804d11be)) (q (w 0x23742ba85790af6 0x944e78365033e 0x29f400c816a809b 0x45c0c285cc822f) (w 0x67c53e81e701de 0x640b981ca822f 0x1aec08b894103ce 0x9747a7852e823f))) (q (q (w 0x5d434d87a30a66 0x48c09c897b1342 0x38b4569874b0e9e 0x17a408f85cd0d02) (w 0x27ec2af81171282 0xf3c01289cf06ca 0x45e35d88850796 0x4a405082530ff9)) (q (w 0x79c00c84050396 0x2b4a08fca7d07a2 0x5062e68eaf0d02 0x47c0e581731281) (w 0xf2c08b81410032 0x79c02686bb079e 0x45e3c88e42809b 0x2b3436684831eb5)))) (q (q (q (w 0xca47db411f8c6e 0x53c32c8ea3090e 0x15745d3800d0996 0x3653e86370032) (w 0x16c42e98041021d 0x3d9c50987bb0bce 0x1e4400688df09c6 0x1c2c4be8afb145a)) (q (w 0x4a477f81ef0e12 0x18dc05484050b76 0x237447188eb03ce 0x3600c88d914fa) (w 0x1f243a580cb0829 0x7bc02b806712fa 0x10140948eff062a 0x79c00c800d11ce))) (q (q (w 0x238c475887511c2 0x1f4043400d93f6 0x1fd45f388d900de 0x205c2a5840b020a) (w 0x48c09580891b8e 0x25f40f681ef0fb6 0x79c31b82550e96 0x26a45be407d9176)) (w 0x1b3433d86331de6 0x23ac47385e90d96 0x10591c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53337727782238280354887999100576595997),(1,1917106),(2,1761313),(3,164713282907300581937537245383196120678425),(4,1058472919314014343),(5,1805962143481282566),(6,5030607090345487953242469999829018),(8,98967590600839),(10,16107888752),(11,1085490670330953761),(12,1695927),(13,16174653495),(14,9187559539076260094102),(15,14362787926),(16,8671010164368804855982),(18,136354945515551),(19,11843850093359666749462),(20,127008022642802),(21,1945617168411000880),(22,130568453148416927244681254),(23,1058472920454586482),(24,9150666051479267647654),(25,1657386792058101839),(26,8596943934656338837640),(27,123157785853985),(28,1400686012351053880),(29,14161666199),(30,1040449722094084210),(31,136355549880457),(32,14832820430),(33,370271081194294296269087961412092477669382),(34,118761685950662),(35,972895730905170071),(36,1121528264315601077),(37,279803768576604373966018437152),(38,9150422765826904154139),(39,11437526309087280939033),(40,1062972670852169884),(41,1013428677844263113),(43,8782530966035846037480816169443342),(49,31133418915283602346598425),(51,19647110820264355939172366),(52,41210631943863651421975587104189841439),(53,106394327572166722704310384),(54,71032878373021100350234688),(55,1085496716705767610),(56,16711909592),(57,123155906756641),(58,1349350269887736214376939605601358411091664922),(59,118761685950614),(61,337599988517125335278917836081066196328474),(62,40047760199846154017135574886396452890),(63,10551785325735635435527),(64,136904970043597),(65,11142914320168420458531),(66,123705595469969),(67,968387732626915470),(73,10604478497),(82,127006882013353),(83,1787947744971800582),(84,132506923581646),(85,33618462754481151593722803553762962172835118252064),(86,1612416774937829446),(87,1116941641694273561),(90,1932160251974828183),(91,2028377149487147582856308617043978),(92,74961665952865759953879190),(93,7261870192064704909931283600498710),(94,15704932439),(95,4685796232327918672648607372558470),(96,8671010161618616500370),(97,31435871731116696058249230),(100,1053969321498968271),(101,61146942257474661218891827075759939618),(102,1823976541990764550),(103,12987016787981905887309),(104,129208120254578),(105,113943435466711315293397014),(106,34458297014635613919461382),(107,299615645461810701747874029590),(108,2039994),(110,569514684466311547505743290383),(111,15200626059232449781792),(112,132506923622606),(113,436896996905967641),(114,75264635322574959376261330),(117,1035951070201561121),(118,708186330525489717430808944659),(119,132506923212957),(120,2398324455051618361358),(121,34156139369243294849949728),(123,15705317591),(124,1917143),(125,7896026205551422775430),(126,61146921975065661993044060364001869858),(127,1002817873374779577945752330262),(128,5030631862445970836595770831593519),(129,247613398103517339262421909510),(130,41210936217156184389086991844303650872),(131,240186966387719739778397323289),(132,12214255649),(133,4949452702198146668787649176035474),(136,136903762043068),(137,12618117929805699014681),(138,212942008510136900825406062598),(139,15200662105624071036960),(140,26296202859673312393682958),(142,71946777681972486200700469567958466566),(143,8892389110400876495022),(144,153824247165823129813666153551805991354396),(146,12618009843414642122777),(147,132505916629165),(148,1425454),(150,1035947225468428422),(151,31133197554354717831979030),(152,10551947455322220773387),(162,10589363421503380185110),(165,8670762414705407221850),(168,4564086891013086884118777821593632),(170,1472695771055865862),(171,123709487775768),(172,1117025214511456425),(173,1769933346462318598),(174,86871620321313),(176,136905372655822),(177,136903560683666),(179,123160135016604),(180,846820507706706249576388157522),(182,132506252337312),(183,31435871780642546117820438),(185,55312525567350051751329823),(187,963870386419859479),(188,930967483754975380807849967688),(189,1080977166776803392),(190,74962293200719307907694799),(192,14942074387581001416719),(193,819738701105192983),(195,15100747921),(196,136903493566642),(197,8154429256764625199249),(198,127008090284239),(199,136904701649112),(203,121510464929934),(205,7969808679346279465096),(208,129208120189132),(210,222846737750257574251306500102),(212,1072086299564918101250582765585),(213,34456525915544701768908806),(218,9150670557277314531480),(219,3383607),(224,36572404367797585294180384),(225,11437274089914821189654),(226,75264266356161138820194456),(230,279805884528870633537433624608),(233,136349911810081),(235,255039526444008785631066185753),(236,20106885910746344471045829746059583510),(237,10994750418568285085706),(238,10552379826725038841878),(239,1121528813870309583),(241,124259243876499),(244,2292159902540341516345447108853791),(245,128658295873575),(251,136905372737757),(252,16376283314),(253,247617025176164644919093821456),(257,123155503128600),(258,8782530970267713599941270992846879),(259,3579078221848289452046),(260,27506272485524495810158614),(264,299616552525263421529146122272),(266,12987503185538090393632),(267,15704719384),(268,123157785739297),(275,16711786684),(277,15533198908101577072662),(282,113643491678320666228826199),(290,74962256293718157952106630),(292,98416089710726),(293,124804368777350),(295,14905419600110310195234),(296,92918531571846),(297,16175161393),(298,96722957958226299228446752),(301,13577312604388260847633),(302,194621209395299),(305,14412967397604026600971711826637241687059987329807450839924758),(311,1058472916629209118),(312,1499182),(313,136904970092726),(325,86743637538542289527496718),(327,412439344547089440561368749610893110755334),(328,1080987066475348001),(329,136905372663886),(336,1013393482733314071),(339,225322014140726817328243908630),(341,279794095989347741577211330592),(344,10994736881380184383498),(346,1121520566794617000),(350,129208120033446),(353,931005871798895180185370263648),(354,12987503189936136970272),(359,1117015863494377505),(361,16711377043),(366,1116992773749678110),(368,15168323762),(370,16711909549),(372,911198830801286066893874798640),(374,1116994974383554617),(387,1117024661197946937),(395,16711827634),(397,11806461178465904492561),(401,121510397894811),(407,1116992772810154000),(408,9150296712869919252510),(411,11437373171306787553299),(413,11289920815357093109778),(414,129208187412646),(415,34154552728566677006180377),(416,15705006261),(418,15705006227),(420,12550824083),(421,837769598330101906),(422,1121528812796502220),(423,8265136759850902552728),(426,931005871429635980159749652510),(430,8560329705972183711912),(434,1523832),(438,16711876777),(440,15100780697),(441,5030631862445970944682159740747808),(444,5030631862445970836599073125040158),(449,4340945741489597362302450498011150),(450,1053969321499009231),(451,36574175493948582075613232),(455,9150422813659485626426),(465,123707273224246),(471,129758144553130),(472,132506922688573),(474,4665484102188652763256395961466894),(478,15100780689),(479,16712114357),(480,11806208971939372072977),(484,16376414386),(502,247606446115881701997610811420),(505,15100797081),(519,1917111),(529,1117025214511497416),(530,8265069173412978876431),(533,9187564045424532250829),(538,299615645461855750389538013198),(539,12027664488512367419398),(540,41210936217151951820151936521968410656),(541,15772475619),(544,102816350814342),(552,9150404799260976144438),(559,12550840499),(562,8855364983772758269967),(563,98968060395688),(569,16443531443),(573,1916979),(574,1544765462204956694),(575,15235440819),(582,13245271208861257801798),(585,136351656902713),(588,13892771975),(592,279803768576604364068803043350),(593,2040053),(595,134156593627341),(599,2007253),(601,14430150867),(608,15704268833),(609,8855473096552094556231),(610,1117015867252736089),(611,14295916691),(614,13577312604387052888081),(620,16711958738),(621,131957100650709),(623,14430134419),(624,16712040668),(625,15839535317),(626,15168364757),(627,129208187412678),(630,2398324453952106733582),(631,15168413909),(633,436899197472727065),(634,15168348338),(637,931005871429744064899861381174),(648,136904365793461),(653,257522661221303457866307723295),(659,2398324453952576544793),(676,136903762043084),(677,118211795427478),(678,16711958706),(679,15168086194),(681,7626800098753644282063944331755574),(685,16712040636),(687,115),(688,19647258389713345988214801),(691,16712007864),(707,1085495068377948360),(708,16107626608),(709,136903292051637),(725,15168135349),(727,16711909564),(730,16711876792),(736,15705358563),(737,849263441162063704976221536281),(739,9150620967646654177296),(744,136903694647468),(750,108202698242195238399959087),(751,8523413684433464967302),(754,36574175471421784959795225),(758,36574175471421784959868953),(760,614090803705659092327314546752),(762,121510599188622),(763,124807254859944),(764,136904970133686),(771,8670938105125499658439),(772,9187537013381474672782),(774,128654806810711),(777,1117025214578606280),(782,279803768244540444497489870862),(788,1103512216606138534),(791,134156191064274),(797,19647258430245742634549270),(817,222109201236019),(818,103366957998188231465033759),(819,1099003118413635752),(820,14430150834),(821,136904969658525),(822,127243907094936548807204902),(823,1121528264047075497),(824,117659825176744),(825,16712007896),(826,136901278662824),(827,2398346975798534291481),(828,8671010163818981802118),(831,15839232181),(832,102266795728953),(841,123709555400910),(856,1117005969499996217),(858,131953878524016),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(882,279807093454649707523289243680),(884,3547439),(885,11142342363015744405542),(886,3318025),(888,3481873),(889,1121528814138654798),(893,3449113),(912,3186987),(916,19647258394225192691089440),(918,3481903),(920,34155991687194967395319822),(929,3547447),(938,3547457),(941,827043686533867342118183862342),(954,3514703),(956,465523393786755840861655188370248951742470),(958,11806425149670160793647),(959,3449175),(975,74960116241692341310070841),(1004,13892698183),(1005,10551929453568162258970),(1021,1008919575892967457),(1030,708176662587380121594640662619),(1072,10551785325185745502233),(1087,927840490828922958),(1089,16175161513),(1094,16175169585),(1109,1008919576698273825),(1111,123155906691105),(1133,8265105217604838694970),(1140,1531950),(1168,15705161806),(1198,14508844018487257410486286),(1209,131951059410991),(1213,3383655),(1214,3383583),(1220,9150621011627119288416),(1221,9150621011629736509529),(1222,69518842983037269615321177),(1227,1058459725644292241),(1230,2941215),(1232,3449209),(1238,119311441690777),(1239,3383599),(1242,96723215973969593341706272),(1246,279803768724178316658479456278),(1249,12483543070),(1252,36573843430029008950460454),(1254,16107651184),(1255,15436562534),(1256,113647623771502378138214455),(1258,36574286084320138245832736),(1260,12483739702),(1263,3547423),(1266,11142297321521979711530),(1268,11806425149669892284448),(1272,15033909344),(1276,968386083359498375),(1277,1523819),(1282,11437526296992653131814),(1283,1085496717913694368),(1285,14508844018487257410519054),(1286,10551974489564368805902),(1287,121509860958346),(1289,16175161576),(1294,19647258394216945615552526),(1300,3514721),(1304,3449143),(1309,15101305032),(1312,11843201539279130247199),(1314,195611453197918226425913270294),(1316,26599578080260235488083990),(1317,3383639),(1318,3088727),(1320,151046518514938761147261861910),(1323,9150593984536427307062),(1325,3514655),(1335,279803768576604378913216659487),(1336,118211393167502),(1340,2941271),(1342,1917114),(1344,13208413754460270542886),(1345,19647110820264355939139598),(1346,1117015867454570701),(1347,14508844000472858901004302),(1348,118211795427475),(1350,132505715417264),(1351,3481969),(1358,136351858475181),(1359,1035877396009836583),(1360,1035927975893524519),(1365,6862832853051513225232),(1368,36573843362457421347078166),(1372,13208332681418425950255),(1377,13872496541113814548536),(1378,132506923581610),(1396,124527476532683174983434272),(1401,972895730905194646),(1402,1013428127551529110),(1404,1013428127551553686),(1405,3449191),(1410,123709622509772),(1412,15704965174),(1413,136904298930380),(1416,8154433776310325674119),(1418,31435871654542306642878486),(1426,29319845722916825407553568),(1431,132505715466441),(1434,6715263390866586460175),(1435,13893189647),(1437,8892393606853006991505),(1438,819738700904136727),(1445,16926990841650492131688462),(1447,127008761258150),(1449,29319698144468883111936022),(1451,29319698112917294823981070),(1456,129207784562893),(1461,26296202859679909463449626),(1462,16926990841650492131721238),(1468,26599578134303431016497166),(1471,26599578080272879938953242),(1479,8855364996965891448886),(1481,15938405764483546472462),(1482,9187559541275551695048),(1483,14362001441),(1487,11437373169657520209951),(1489,289712427268365146958739079202),(1492,136903761952921),(1502,36573843362462369485094944),(1506,1085496717242679497),(1511,1058472370632253645),(1515,132506923507916),(1521,279805884750272098667825020966),(1529,128656753656006),(1530,1035945575864393792),(1537,299615645461891771489036132384),(1538,72846488039968136470396960),(1542,13097638680886774136866),(1550,134155184070813),(1559,34155991687204313848217632),(1560,132506923532469),(1565,29319845722916825407553565),(1569,129206509478086),(1572,14832697501),(1574,136905372410025),(1580,7600878300365559554063),(1583,10551947455322220896270),(1588,4868332964280395761704454691864623),(1598,118211392708743),(1603,1035947225669820618),(1608,571996609764109550677863374870),(1619,129207784562827),(1621,1302574),(1622,112736502093620529255030818),(1623,10551929453568162258958),(1631,1008919576832491553),(1632,1040450824827379878),(1634,129206509478030),(1638,1099001468609331356),(1639,11031603344631304355874),(1643,128107534688406),(1649,8486511180284925698087),(1651,127007485845639),(1655,129207784546474),(1656,4178636939804741314811721683304474),(1658,927828394320977935),(1663,12617969311018801094687),(1665,9150666051479267508390),(1667,8707921672960638042284),(1671,927828388952268815),(1674,1008925627905581208),(1676,98967590600768),(1681,1035945567341568064),(1686,129207784399021),(1689,1116976276981891161),(1693,132506923630768),(1700,65289927304997659861041304),(1703,13577348635934797389872),(1704,111225640025577860217970735),(1710,15704768542),(1715,1121515618388508818),(1719,124806650757288),(1720,98967590600871),(1723,13872496542763753201720),(1729,13208413754460270772262),(1730,8486430102296889712670),(1731,4464580488031405129753),(1736,8486430115490425069607),(1740,1008905284121591904),(1745,9150620988537844391975),(1747,100949106358957323512569887),(1748,11437373169657520111647),(1750,15705309280),(1752,11806425149670160719904),(1757,23878056036510077672480790),(1759,2398328957001978265617),(1760,86441110935733452277014553),(1761,9150688561780017922200),(1763,14362820694),(1764,10551749296938616569873),(1768,2373324208112046637570627813646370),(1769,747805852612901954708832616486),(1770,123617129618052973334986786),(1776,8523413693231168536719),(1778,129206509478058),(1779,1085496716705767594),(1799,16175161520),(1808,113652751966364216383176756),(1813,11142189240628413808657),(1814,11806461178467179749408),(1817,14206428078128464511811598),(1822,108202661326189092844003375),(1825,12987052816778924843040),(1829,75264635291046463315312792),(1831,279800745413397015364444094489),(1832,10551893420373096783894),(1834,136903694655641),(1839,1058470171474780360),(1854,1916992),(1857,792356585258722879859044245536),(1860,279807093454708262015361998880),(1862,1080949679992332315),(1866,16108044400),(1868,15704752156),(1869,11806208971939774726173),(1873,12483428368),(1874,31435871654537908059422734),(1876,1523776),(1879,963870381855465495),(1881,240186664156269352916145717279),(1893,132506654679185),(1897,134156191015117),(1899,113643491624268673533354039),(1902,1121530463137374361),(1905,8486322008206566809616),(1916,16644915320),(1921,75264635291042613279785112),(1926,12483493912),(1931,9150422813660022513722),(1938,8892389113697733558444),(1944,13825949774),(1954,10551947454772330766350),(1956,8486466127797655748697),(1957,9150666047630171045977),(1958,9150593984536695742522),(1962,554650336165769160998196961416),(1966,129206508986507),(1971,1117025214175805640),(1972,34154552733070276633559054),(1974,9150670556728431075526),(1975,129206509101195),(1977,13577312604388730609711),(1978,34155991687204313848086545),(1985,7600743172038122463310),(2005,123155906248737),(2012,1080977166776877137),(2023,1022419930287661190),(2026,6715299469140554866704),(2028,8855473083357954695207),(2029,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x150c5478a290155 0x2ef43a887530a82 0x2ae26485e91c5a 0x41646c80410209) (w 0x1d66e38f4d00e9 0x167c05583df020a 0x22ec4fd88dd11c2 0x238c47588e7001a)) (q (w 0x2c142d8410591b2 0x5441ef86cd0c7a 0xe3a087ca7d0082 0x10cc5248cf1030e) (w 0x237c0878dc7027a 0x23ac0f388d9020a 0x239c00688bb11c6 0x3c5c0838006820b))) (q (q (w 0x23ac43a88e1102e 0x41e2698f74800f 0x2a245888f5d0495 0x62c2ce816709ca) (w 0x5064d6859f14fa 0x42a0a3ca710859 0x12cc25786691512 0x2cc4d68141028e)) (q (w 0x1d3a059ca7d132e 0x5064f4810b8cda 0x3a8c059812904ce 0x1d4059c5e9020e) (w 0x23ac470859f000e 0x2182003c8bb11ba 0x205c150867704c6 0x16c203ac87511c2)))) (q (q (q (w 0x154402981079476 0x1a441a8075028f 0x1c46f85e91176 0x29f403e88e7020a) (w 0x238c00682ed11d6 0x1e012855f009a 0xd4c7108cad082d 0x25f431d89a10e96)) (q (w 0x1f6c5b5813d0e12 0x239c2f480071b8e 0x3445d82ed00fa 0x21d447588e314fa) (w 0x1342af802511c2 0x1704272817c800f 0x1a65e28612801b 0x1042028637023e))) (q (q (w 0x20940c3880280eb 0x11ac309407d9292 0x2f5c03b842c820b 0x34043806f087a) (w 0x18dc0828a12801b 0x1d40b9858880ef 0x1d600c8f3114fa 0x2b605480ad1425)) (q (w 0x2bec05681731399 0x10cc53e81ef0e12 0x2b64e780191e62 0x371c05680a104e1) (w 0x6600c8f3100ea 0x13dc1f08dd11399 0x1a6c71682550d2e 0xc244d0874b0296))))) (q (q (q (q (w 0x7bc033870912fa 0x24ec442836514fa 0xc9c70740758d76 0xc7405b8b6c815b) (w 0x30bc1e383e107c6 0x24ec4428fb90156 0x2dfa055c5e90d76 0x3c346e380af0866)) (q (w 0x2ac4f88187021e 0x4a475180ad139a 0x3cc40508091012e 0x1d41b289fb14fa) (w 0x273c00c89d90d02 0x157c0268007004a 0x48c0068eae8123 0x9543a5897d03da))) (q (q (w 0x34cc069869a801b 0x276435d80b30306 0x25e1b285e90d02 0x41a055ca510c75) (w 0x25c4f88af50aa2 0x2ac0c18123139e 0x6435d89d90d02 0x344e680ab1d5e)) (q (w 0x1a0403a80890122 0x273c35d801913b2 0x940038a7d06ca 0x1a2003c04d0abe) (w 0x2bcc216400d8c6e 0x120457c4019935a 0x1c754404d8972 0x1c0f38036800f)))) (q (q (q (w 0x3a8c0428f0c806f 0x83c0f38093006e 0x1e75480070416 0xde1df83b70d51) (w 0x105a034c68b0859 0x1fa03ac399063a 0x1524038407f813a 0x36400340858102)) (q (w 0x3c9416c8e0e8123 0x9d46b84097958a 0x2ae7c18926813b 0x252a056ca850341) (w 0x90c06a40af8982 0x2de03b852e8167 0x4e40998155086d 0xd440d540d3827a))) (q (q (w 0x99c04d838106fe 0x11c00c405b80b6 0x66216843d135a 0x7c2023cb6109ca) (w 0x277c3a181ed00b6 0x28c0ad86ee81ab 0x14cc0c6898a8147 0x41e1a583c8820b)) (q (w 0xcb2087c24b0489 0xbac062412985d6 0x4e6175835c818b 0x341a0a7c2eb0bbd) (w 0xbac04b415185d6 0x2fe17580be812f 0x47a010c2eb0041 0x145cb411f85d6)))))) (q (q (q (q (q (w 0x27342f28f0c82a7 0x180403486aa82ab 0x56e00389c280d3 0x50446a41679956) (w 0x23ac2f4837705da 0x1f644e4414184ce 0x89446d8aab02d7 0x59c1338141000a)) (q (w 0x23ac46a82ed0bd2 0xddc46f88e311ce 0x19b2003c4a5000e 0xddc55089cf0bd2) (w 0x27341ce89e90e9e 0x59c75480070d76 0x17a4058816a82e3 0xddc55089cf0432))) (q (q (w 0x14e435d89cd073a 0x59c0b889f102a6 0xd94754800702b6 0x27941e682aa800f) (w 0x26bc18a82670282 0x59c4e789e90e96 0x506754839d139a 0x1d6c19b80a70ed5)) (q (w 0x1eac24687430eea 0x1aec02f809f0f5a 0x99c5f180c31502 0x5ec4778bf50bd2) (w 0x21e447c88f511fa 0xf1c502405f91aa 0x1d543a188d90efa 0x3b5c4e487df0866)))) (q (q (q (w 0x14e41ce85e904ce 0x54c02f89cf139a 0x1c0b38141000a 0x14f4081409f8c2e) (w 0x4fc04c848d0a6e 0x3a942ee89c9026e 0x262418a8433162a 0x25244a68ce31236)) (q (w 0xe7404f8889128e 0x504002815300be 0x59c003861706ee 0x14e4602400786ca) (w 0x3204cc9f100bf 0x1bc5eb80b70076 0x1bc04c801e80df 0x3aa41ce863706ee))) (q (q (w 0x48c298406f800e 0x2ae408f837f085e 0x16ec4e7804104ce 0x2660b38007012e) (w 0x17c4a48e3d1235 0x25ec0378099003e 0x9541ce874b036e 0x25c2dd863706ee)) (q (w 0xd94754800702ce 0x1de03b84ba80df 0x1bc0ad82190162 0xcac43f4099800e) (w 0x27e45587fb01de 0x1f5420883b10d31 0x38f43d6897b0eaa 0x54c00d8309013e))))) (q (q (q (q (w 0x10cc4e4409f873a 0x27c69d85e71e62 0xe7429c89cf04ce 0x27c404b85bb02a6) (w 0x1bc00381670132 0x62003c3651d52 0x2cc6c1406f8a96 0x8c02e80f511ce)) (q (w 0x70417a837f079a 0x6dc4d7826713ca 0xe7420b874b12f6 0x27a43aa802c8047) (w 0x2732016c6b50bd2 0x99c0168023062a 0x273c754839d0c2e 0x4a4655402382ce))) (q (q (w 0x19647b38a07045a 0x6c31b815909c6 0x8e0ad80070046 0x273c13383f302a9) (w 0x56c011816702a6 0x281c309402d800e 0x7fc003802d0c6e 0x1742003c3650046)) (q (w 0x212011c66b1caa 0x166c040402d8082 0x27e2011c0231752 0x36400340998896) (w 0x205c2948c90800f 0x48c0a680c11e2e 0x9bc1bb8029007a 0x1c2af843b004a)))) (q (q (q (w 0x32ac137409f91d6 0x2c62af8007004a 0x339c7b7810d04a1 0x19ec09c862f0792) (w 0x3b5c34c88d90bce 0x7c7a689a10096 0x237c4f4809f0e9e 0x9bc46a82ed11ce)) (q (w 0x2c404b8377004a 0x27e003855f0876 0xbc014803d017d 0x10bc0a7403d8876) (w 0x2de09181490a3e 0xaac1e383cd0e51 0x274419e40bf862a 0x2fc3a7825f1342))) (q (q (w 0xe744e689f113d2 0x7c21d80971d52 0x9413780b1007a 0x27c1bb80070abe) (w 0x157c00380d106ca 0xcf414d8138807b 0x35c201fc43b007e 0x6440cd8a9d0532)) (q (w 0x48c23e80b6813f 0x2fe1bb825f013e 0x64476b8a4d016d 0x2fc19e80310bce) (w 0x10ec11185390406 0xddc01f815303fe 0x2d43a040b7873a 0x5241bf80c1029e))))))) (q (q (q (q (q (q (w 0x97c04f81230286 0xf40ff802504de 0x2c421d8097007e 0x2d61bb80070abe) (w 0x5440a18629020d 0xc412c82570322 0x9413780b51a06 0x25c01f803d03fe)) (q (w 0x1c2af80b10876 0x2dc4f8403186ee 0x10ec04b802504de 0xf400280ad0162) (w 0x2d6754855f000e 0x50c08d84e90181 0xc41c981910326 0x25440e982230406))) (q (q (w 0x9bc0568ea9016a 0xf400281ff004a 0x2c421d8097007e 0x3441bb80070abe) (w 0x1ab2003c55f000e 0x1a012cba900d2 0x18cc07e400781b2 0x1e0038a7c8063)) (q (w 0x18cc514821509c1 0xf66d886e50ea6 0x156c2bf86331d11 0xf601e83df0b5e) (w 0x215442f886710b2 0x25e0ef816080d3 0x622058c5f50c11 0x1c4ec40b5898e)))) (q (q (q (w 0x2de3108c86800f 0x2fe12582490791 0x306252842b0de5 0x270a061c0db0251) (w 0x1e00384070122 0x1a048c16309b1 0x117c00340d9878a 0x3f61f8800681b7)) (q (w 0x1a081c2bf000d 0xf6400341078882 0x46e1ee8006821b 0xac208fc3f7000d) (w 0x36419d413981b2 0x50e1ff80068283 0x1a0a4c8e9000d 0xf6c003414d8806))) (q (q (w 0x5561e9800682a3 0x1a0adc3d5000d 0xfd400341618692 0x5ae288800682cf) (w 0x1a0b8c0d91ba5 0x16ac00341738b16 0x5f606c83ec82eb 0x1a0bfc0d90349)) (q (w 0x17dc00341839f9e 0x6266968006830b 0x170a0c5c0d90db5 0xd04003418d81b2) (w 0x66633380068323 0x1a0cdc1e3000d 0x49c003419f983a 0x6861a28006824f))))) (q (q (q (q (w 0x76a090c0d90241 0x36408e41a581b2 0x1e0ee8006823b 0x35202dc0d900b5) (w 0x199449340d581b2 0x295c29c886b12c6 0x3eaa06cc01f02d2 0x2472057c0af0d6e)) (q (w 0x2dac00f40338066 0x357407c8335073a 0x3be40018e7d1612 0x3e40d0809082d3) (w 0x44e0c681128123 0x1ac20d0c5c10121 0x1d0c6d4811d00fe 0x154c467407f827a))) (q (q (w 0x6ae5208412823b 0x6b6299842f0a55 0x25120d7c39d0231 0x279406e41b1901a) (w 0x37618a86eb05e6 0x13320d9c7c90195 0x4393807d034a 0x5fc5478953019a)) (q (w 0x99c132813300c2 0x2a0c03387511b22 0x8fc1ce89e91ed2 0x60a4831509da) (w 0x1861658ccf02e1 0x36c203ec0bb0a41 0xc5403a86eb00c2 0x8fc041887880c3)))) (q (q (q (w 0x20e1298a8280eb 0x46a05dc7270271 0xe8401c40cd8c46 0x3a6a01cc04f0a7e) (w 0x3f4024404f874a 0x5ec29d8b528093 0x23d45fa8819167a 0x70c40e41718a2e)) (q (w 0x11c4073417f9b22 0x6142e8866f0ad2 0x128c66680fd02ce 0x47c06686c881cf) (w 0x41c06280b501ce 0x17e40168149017e 0x3a205ac4a304e6 0x19bc1528f5500ca))) (q (q (w 0xc5c0aa8f030776 0x2d4009816302e6 0x4e25185f9005a 0xe0c463803d119d) (w 0x41c03c80891696 0x1884311811b066a 0x3c0c36481d10726 0x128c11c811f033e)) (q (w 0x5dc139814900d2 0xb4039801f02e2 0x3c0a009c0130bf2 0x2a0c50e839307be) (w 0x1a42518cf512e6 0x3c0a01ec14900e6 0xc5c4f4810d0726 0x1d2c3c8816300d6)))))) (q (q (q (q (q (w 0xb4c0c181ed12fa 0x1a42518013032a 0x5c401e82730292 0xb40bb8073003e) (w 0x18c40a40138bf2 0x2845a583b5118e 0x15fc1b6853318d2 0x3c0c36583930776)) (q (w 0x5dc0a480690946 0xcd40b98073003e 0xb418b8155062e 0x4c00781630bf2) (w 0xc8c08d4013805a 0x1b2406d81730c46 0xdb403881850776 0xf613984a30b6a))) (q (q (w 0xf40098d1517ad 0x2c2a009c143005a 0xf400980659da6 0x4e2518143005a) (w 0x52421d8443029d 0x1ae17482c2805b 0x1d3c3a889a1151e 0xb41b9831513d2)) (q (w 0x12bc319863d085a 0x52436586cd0cf6 0x57a03cc0150926 0x2d621d80290336) (w 0xc5407982e91311 0x8444c689d4818b 0x18cc363867b0586 0xf7c08f81b1018a)))) (q (q (q (w 0xc540208079018b 0x1d3c4d0874b12fa 0xdcc4f48751151e 0x124c2af8015016a) (w 0x1e60a480730026 0x1b3433d863300d5 0x25f418a80c50d96 0x2a3c3a789a10e96)) (q (w 0x124c1b989e90ea2 0xbc020814900e6 0x157c00a801300f2 0x1fc62c81f080d7) (w 0x10bc28f878513be 0x9bc33c814f04be 0x7c2af81490876 0x233c7ec811880f3))) (q (q (w 0x10e4025886708ca 0x1cc24983730202 0x394434d89268097 0x1e1452589df0faa) (w 0xaf42f3842f0a3e 0x6240088275067a 0x10ec137807902ea 0x7c0bb84c50096)) (q (w 0x124c2af814900d6 0x35ba008c0730026 0x10461881271106 0x18c47c404b8152) (w 0x215447a88ef1032 0x1ae050808280c7 0x207448c84f31235 0x634092407980d6))))) (q (q (q (q (w 0x217c4288d8510d6 0x3840318079101e 0x44025801f02ee 0x124c2af814900e6) (w 0x157c06840118026 0x23bc0eb88f880c7 0xcfa03cc855117a 0x19ec1aa8dc11b22)) (q (w 0x14cc58284fb1da6 0x26843a5897d00c6 0x52400289e90e9e 0x55c03c80410b62) (w 0x124c0088063000a 0x1b3203fc1490026 0x18dc0ac80a9030a 0x4c020807f002a))) (q (q (w 0x1e440c40418022 0x29147ed8a8280f3 0xcc405584510142 0x3164050817e80ff) (w 0xc543a58a83036e 0x3f640d7408393d2 0x20c232896d119e 0x218c601886a8107)) (q (w 0x1e403f808310ce 0xef40ae40798926 0xca411b407f8126 0x16c433f85971ade) (w 0x6d40c286590b72 0x1e431b81590152 0x10400f817700fe 0x4c0a4801100c6)))) (q (q (q (w 0xc41d740118286 0xab41658359151e 0x257450e870b047a 0x173c0508e511b76) (w 0x1c22009c149062a 0x23bc48080070456 0x1e2af826f117a 0xc544b6822b119d)) (q (w 0x2847288a830e12 0x9c4f440318292 0xc449188c1124e 0x157c1378149000e) (w 0x392c0cc82b4800f 0x3c2013c4a3038a 0x39f2018c0a108f6 0xc410b40418022))) (q (q (w 0x1044908b090292 0x103c0088d5d0022 0x1c2008c14d0022 0x128c0fb84a71616) (w 0x25444c4866c8063 0x5244638ce31292 0x128c032803c8083 0x85c19a8e4e80c7)) (q (w 0x212032c0bd1d2a 0x151456140718162 0x1f7c03884931202 0x23e447a812b01aa) (w 0x215440c806d117a 0x5242af81430042 0x310c6b340718022 0xec26f801d0a46)))))))) (q (q (q (q (q (q (q (w 0x760a481430042 0xc5c0aa81111a91 0x41200ec143003a 0x12d203cc6991aee) (w 0x10b4363843d0c42 0x33340ad8de50b3a 0x50c0d880790cf6 0x2240cb40838cd2)) (q (w 0x188c31382f30d9a 0x20c08f811b055a 0x283446940858292 0xd5403c8089105a) (w 0x10f433d803b010e 0x8472f83c905c2 0x1e633481430292 0xde46e48fd503d9))) (q (q (w 0x2140ca818318fa 0x8400a80790106 0x1e600e81490286 0x1b2c05c849902bd) (w 0x5840a1847308fe 0x96c2e38f728107 0x18ac083863318fa 0x5540a88083194e)) (q (w 0x1d2c4d7897d00f2 0x843a780411342 0x744da8751151e 0x52400a83150286) (w 0x74249801500e2 0x1a6a038c0110286 0x35c01d87df035a 0x4ac02680d50bd2)))) (q (q (q (w 0x1b445e88f91202 0x50c0a4802110aa 0x181c25d40218abe 0x14c216404d8972) (w 0xbcc1568de5160a 0x14e0a4804d0112 0x12cc33485471a91 0x27a43a589af00a6)) (q (w 0x1c40ab8021062a 0x52400a801d0926 0x23d200ec0110286 0x8642a881901c6) (w 0x219a029c143003e 0x2241c98b7913d2 0x11bc3aa84bb0ace 0x3c2b48785025a))) (q (q (w 0x135c0b185010a3a 0x50c0bb801f0292 0x2dc2ad400f8a66 0xf4007831702aa) (w 0x440a185f904e6 0x53a007c01d00a6 0x397c21f8b4f013a 0x10ec2a784f50312)) (q (w 0x2a7a01ec1430292 0x4742d4837f0ade 0x292c4d08a290a3a 0x1d2c3a78753036e) (w 0x52c6c34071803e 0x25b44af8fd909e6 0xc2443388cf1052 0x40403889b513d2))))) (q (q (q (q (w 0x1c62628177003e 0x41c233844d0011 0xf40ba8ca70312 0x124c03840098876) (w 0x50c0a48053001e 0x3e00e80110012 0x23f447c85ed1201 0x198a01ec819117a)) (q (w 0x13c454180ed0302 0x275443188250a3a 0xdfc6d182671e92 0x1bec03a811d06fa) (w 0x26bc0db8a4b1342 0x27a43a5874f12fa 0x124c01e8177062a 0x22425d4071803e))) (q (q (w 0x3f6408981af085e 0x219c467882912da 0x3c031803d00e2 0x50c0a4801d003e) (w 0x3e00880090abe 0xd342ad815b1bcd 0xec66b401d8c6e 0x18dc3098a13001a)) (q (w 0x149a006c009003a 0x301418488d31b46 0x21aa00ec6371c1e 0xee31b885f00be) (w 0xec00e8c051059 0x7c31b84c50042 0x165c11b401d8926 0x5b42d886131676)))) (q (q (q (w 0x3406081b5003a 0x524004800f0c6e 0x3e4007c0110286 0x18e0aa8226803b) (w 0x330468a834f1729 0x9c1dd829906da 0x1e602480110286 0x63c58580630c19)) (q (w 0x7400f869100f2 0x234a031c00f0286 0x205446788c703b2 0x1942af81491192) (w 0x5240bb801f0042 0x50c00e8063001e 0x109c21f8bf28043 0x8426d80c90ad6))) (q (q (w 0x74007801100c6 0x13640b081628043 0x8400785c10a9a 0xd7c5d14063803a) (w 0xc2c1878cff09e2 0x6ac29f818d0072 0x224c4b68fd90a4e 0x219c467882912ae)) (q (w 0x18c249803d00e2 0x7400f81490042 0xc5a010c55f0286 0x161c28085af02aa) (w 0xc42fd8b2f0ad2 0x84252801d0526 0x7402940398022 0x13cc76587fe807b)))))) (q (q (q (q (q (w 0x64410b8dad08ce 0x5246df801b017a 0x231427988c680a7 0x35740a18053102a) (w 0x5dc00f800f007a 0x7401c84930042 0x294061403d8286 0x14e21f8a8d0976)) (q (w 0x1404365815503f1 0x49c029856b1b86 0xf40b683850192 0x7400781490072) (w 0xeea01cc0210022 0xc40b58027189a 0x1704010801d0286 0x3be2013c00f0072))) (q (q (w 0x2c242af82170226 0xe40138f6d085e 0x3c00e801f0042 0x1ca007c0110286) (w 0x3e0a6800f00fe 0x46537857b16ad 0x17440c2863f0ab5 0x760078e5506da)) (q (w 0x10944a68315150d 0x8642f88f519c6 0x257c657899d1571 0x9e43384650986) (w 0x97416483951819 0xa2c7198dbb148a 0x255c013813d195e 0x119444989231fb2)))) (q (q (q (w 0x5242af886711fa 0x1eb4518807c804f 0x32bc06a87090f0a 0x343c47788f917ea) (w 0xc609e855f0292 0xe63a5839500c1 0x6dc01ec05b0fb5 0x4f42af814912fa)) (q (w 0xc54592802080a7 0x5240138031027a 0x7a44674021803e 0x232445e88c71182) (w 0x156c1ef802110e2 0x20431e80690afe 0x14cc2ab8ba9179e 0x3c0a48273003a))) (q (q (w 0xf2010c5f90c2e 0x1cac3978a3114b6 0xc609e855f0292 0xf64de85710c39) (w 0x157c0a480290246 0x4f429c84a08053 0x343c4778029003e 0x22f42af826f0292)) (q (w 0x23f448088f30012 0x33ba014c02111ea 0xb4087842d0206 0x10ec017819b09ca) (w 0xe74009402d8abe 0x9bc09e80070d62 0xb400f80090abe 0x2e3c10381208027))))) (q (q (q (q (w 0x23044628c5914ae 0x4c43888c9118e 0xa42af826f0292 0x4e010802d0012) (w 0x233c183813d000d 0x24016801f0026 0x1e2af826f0042 0x48c29785330021)) (q (w 0x5ec21a842f007a 0x1ba008cd0f11de 0x1eb406a8123198a 0x11c03685bb0baa) (w 0x99c2f4800f0022 0x460a4855f11f2 0x1e6c67f856f1c85 0x4f429c80d50f0a))) (q (q (w 0x23cc0088013803e 0x22f447a890111f2 0x8400381490abe 0x368c6dd89268023) (w 0x6dc6c8837e8053 0x27a4541874b0142 0xa618a8029073a 0x10bc4d680450031)) (q (w 0x1eb404485d9198a 0x258c6d180d5150e 0xb62af800f0292 0xcd466286690031) (w 0x1d2c04481b706fa 0xb41ce89e91506 0x3c01480470b76 0x7a2016c149062a)))) (q (q (q (w 0x28426482051726 0x226c4a88945124e 0x2017c31512b6 0x60a489190142) (w 0x19c6c8857503d1 0x2a3c01983151ed2 0x2ea019c9e90ea2 0x401980950302)) (q (w 0x1d406e82e9059a 0x1d444d78041151e 0xe744f4874b0e9e 0x60a48315005e) (w 0x12ec06980890261 0x17642ea842f0bd6 0x1cac3978afb14b6 0x226c6d1894513ca))) (q (q (w 0xbca017c4a512c6 0x27a43a589af166e 0x1204156802f073a 0x11c03785bb1bca) (w 0xb409181330002 0x1c0108617001e 0x60a48011062a 0x3acc02980310071)) (q (w 0x226c6d18951150e 0x52418a895b12c6 0x15d4721402d827a 0x28a43ed8949127a) (w 0x1d2c3a9897d00a6 0xb41ce89e91506 0x185c000801f027a 0x4418a8021000e))))))) (q (q (q (q (q (q (w 0x81401540018292 0x21c418a88c1171e 0x6cc50e402b9192 0xb618a80571506) (w 0x12bc5448f5d017d 0x6600780990032 0x2cc017c2d7070d 0x68c127842f164a)) (q (w 0x7b407f84bb0aea 0x300c0a283a9074a 0x331400c801f14ae 0x22404d8b35012a) (w 0xc5430b855f005a 0x231c46488710292 0x9a408a401991a6 0x1eb40d381a30baa))) (q (q (w 0x5940a480571416 0x224026402d801e 0x16ec6f282ad005a 0x145c023854b00de) (w 0x232c4648871001e 0x16040bc402d8246 0xc63cd87df1c86 0x2cc127842f005d)) (q (w 0x22404a81810976 0xc43aa80571b62 0xea41d284d1099e 0x4d409d8c03039a) (w 0x64016801f14ae 0x232c46985e90056 0x21c446488c7118a 0x157c00883150002)))) (q (q (q (w 0x8400381490c2e 0x99c2f4810a8003 0xb74431886b13d2 0x84000885510a2) (w 0x45a000c149000e 0x1ec08c857500a6 0xc1c4af8fd9003e 0x25b47a58941129a)) (q (w 0x157c4338015119e 0x8400380010292 0x220c0c240018286 0x1e31b82730ab6) (w 0x822008c00901c1 0x12c00f8d23027a 0x4447988bd11de 0x4a00ac1490002))) (q (q (w 0x23e44798015001a 0x52445e88f51202 0x400380110abe 0x249c09e812e8027) (w 0x5244698963128a 0x44003804b003e 0x1ac02f891a802b 0x6631b813d073a)) (q (w 0x1e146d3857701b1 0x7c12980570eee 0x232443880070096 0x316446088cb118e) (w 0x5400c88c50292 0x440a4804b003e 0x2a1c0448076802b 0x234c6d1813d111a))))) (q (q (q (q (w 0x17c67140198c6e 0x9543a581b71b52 0x5f2010c637073a 0xea41d2879f058e) (w 0x15fc6028883164a 0x20cc077811f0d9a 0x232443880070c6e 0xf7c02884228057)) (q (w 0xac0de85851876 0x231446380110c6e 0x2234003800d14ae 0x3400f80190042) (w 0x18dc0a48013002a 0x4600080070022 0xec00f800d0095 0x1c008885505ba))) (q (q (w 0x9ca000c1430002 0x1e0078563003a 0x4a432c400d8002 0x61c0a4863702b2) (w 0xa40134011801e 0x42009c13d0292 0x383c4b940118036 0x1c2c39682f50612)) (q (w 0xdc4047883718be 0x3c0a481870fee 0x22f447c88f304ce 0x42af80d10292) (w 0x3c2a88692802b 0x7c00880128033 0x157c06886170032 0x4600a800d0002)))) (q (q (q (w 0x1b343168055141d 0x233c39086370272 0xc6c15680cb0db2 0xf7c1f48e2b0782) (w 0x61c741804f0fe6 0x25f4547872d0e96 0x23044198c5f0e16 0x234c1d188cb18b2)) (q (w 0x4443888c9118a 0x34430b800f0292 0x5400680010abe 0x4e0a3800e8023) (w 0x2a0c543839d1b45 0xcbc15387ec8033 0x6200ec7ff1dc6 0x4f400e808f0626))) (q (q (w 0x61c1b88013003e 0x157c068800f0292 0x400680150022 0x115c02c80428023) (w 0x1c8421182690272 0x1b6446782f50dda 0x32c378872d049e 0x1c2c1f483e70752)) (q (w 0x15840338a0b0f92 0x2cd418981a91e8a 0x3c0b281870fe6 0x234c46488710c2e) (w 0x20cc0ce81491196 0x5400888c50746 0x42af800d01a2 0x5041268138801b)))))) (q (q (q (q (q (w 0x2c05387350e4a 0xdfc046808b01ea 0x26bc0db82f513ca 0x21ac1e081c10e96) (w 0x1fbc189800705ba 0x430b800f030e 0x218c13388551096 0x34428855f04de)) (q (w 0x3a000c1430292 0x181427340078046 0x3eac104842f0be2 0x6240ba8cbf1a32) (w 0x52421d800901c2 0x4f40498007000a 0x7ca005c00102a6 0x1eb40c589df0346))) (q (q (w 0x1e8c12e85d502de 0x361cb839f1baa 0x8d40bc84f119fd 0x133c39589a10efe) (w 0xc3439882f509a2 0x17a4558855f001a 0x4f429c814904ce 0x175453c8cfe801b)) (q (w 0x1e8c0c0825d09ba 0xe7c2af8dd5049e 0x5241338ab1072e 0x15bc0674011827a) (w 0x292c5148cff0ef2 0x4e09e87bf0f8e 0xb34248828f13c9 0xc340098d4f0ca2)))) (q (q (q (w 0x3404d80950022 0x52429c813d0bd2 0x18dc00b86cc801b 0x3ac0068faa8023) (w 0x21e447b88f50016 0x1c16781530c2e 0x24c08f80110522 0x378401a400b8002)) (q (w 0x64a006c43b067a 0x9d414c809f01f6 0x6240ba8d99001a 0x10ec00480ad007e) (w 0x140ff800f0292 0x47c0088007115e 0x7ea002c0010126 0x2a3c6a886510922))) (q (q (w 0x146c218873f0a6e 0x262458a837f1562 0x251c00280eb19c6 0x2c109839d062a) (w 0x42445780c7027a 0xa4400382cf02a6 0x4049811f0022 0x17405140058292)) (q (w 0x10cc37482f513ca 0x27243ef813f026e 0x99c2f48ed71562 0x218c16e83150a72) (w 0x212c42a826f10be 0xb3c0088291000a 0x24c0a4811f000e 0x42445780c70abe))))) (q (q (q (q (w 0x50c1b8800102a6 0x600780010126 0x6dc74680df1cf9 0x7c19a8b9f16d6) (w 0x13bc28180e5062e 0xe4c3008c49085a 0x12745d480250ce6 0x19d417281670ab6)) (q (w 0x3c02484a31dba 0x19c2002c0010292 0x128c04b801b1dba 0x1400785fb006e) (w 0x458480010342 0x140008d5c800b 0x1e0008e7c800b 0x6dc51482c515d1))) (q (q (w 0xcd45cf85390e82 0xc6d6839d003e 0x40038ef901f2 0x35740008b09000a) (w 0x420740038002 0x405740038006 0x158c0c740038006 0x36fc3ff4005801e)) (q (w 0x7c1ce813d033a 0x3be40b48b091d32 0x40a4800701ee 0xc002800f030e) (w 0x261b8800e800b 0x3be400e808f035d 0x2c24048801f027a 0x170400380f703d6)))) (q (w 0x5240c38009000a 0x35740018001001e 0xdc404940058002 0x103c002800f0006) (w 0x14d0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h59 h61 h95 h96 h97 h104 h109 h114 h123 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3909,(R u1 Z8 1),(R u1 Z8 1)⟩,Z778,(R u127 (R u95 Z1594 95) 127),Z2681⟩,⟨⟨Z288,Z3995,Z288,Z288⟩,Z966,Z1881,(R u126 Z2992 126)⟩,⟨⟨(R u65 Z441 65),(R Z4077 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1166 95),(R u98 Z2145 98),Z3445⟩,⟨Z603,(R (R Z1367 u31 31) u59 59),Z2330,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3930 u109 109),(R u1 Z91 1),(R u1 Z91 1)⟩,Z795,(R u34 Z1720 34),Z2732⟩,⟨⟨Z320,Z4018,Z320,Z320⟩,(R u82 Z1008 82),(R u98 Z1950 98),Z3112⟩,⟨⟨(R Z511 u66 66),Z4109,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1212,(R (R Z2196 u47 47) u59 59),Z3517⟩,⟨Z630,Z1404,Z2446,Z3773⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3955,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R u1 Z838 1) 18),Z1779,(R u126 Z2793 126)⟩,⟨⟨Z350,Z4038,Z350,Z350⟩,Z1070,Z2014,(R u126 Z3221 126)⟩,⟨⟨Z536,(R Z4129 u109 109),Z536,Z536⟩,Z1268,Z2235,Z3578⟩,⟨Z693,(R Z1445 u96 96),(R (R Z2537 u97 97) u114 114),Z3828⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3973,(R u1 Z211 1),(R u1 Z211 1)⟩,Z922,(R u34 Z1811 34),(R u61 Z2917 61)⟩,⟨⟨(R Z401 u104 104),Z4057,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1114 82),Z2093,Z3328⟩,⟨⟨Z562,Z4155,Z562,Z562⟩,(R u18 Z1308 18),Z2267,Z3642⟩,⟨Z721,Z1501,(R (R Z2642 u119 119) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3915,(R u1 Z16 1),(R u1 Z16 1)⟩,Z782,(R u127 (R u95 Z1599 95) 127),Z2691⟩,⟨⟨Z300,Z3999,Z300,Z300⟩,(R u18 Z971 18),(R (R Z1903 u97 97) u109 109),(R u126 Z2998 126)⟩,⟨⟨(R u65 Z449 65),Z4085,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1182,(R u98 Z2154 98),Z3463⟩,⟨Z612,(R u95 Z1372 95),Z2342,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3936,(R u1 Z102 1),(R u1 Z102 1)⟩,Z808,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z330,Z4023,Z330,Z330⟩,(R u82 Z1012 82),Z1965,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z517,(R Z4114 u109 109),Z517,Z517⟩,Z1224,Z2211,Z3536⟩,⟨Z634,Z1412,(R (R Z2458 u47 47) u64 64),Z3789⟩⟩,⟨⟨⟨Z175,Z3959,Z175,Z175⟩,(R u82 (R u65 Z864 65) 82),Z1789,Z2878⟩,⟨⟨Z362,Z4042,Z362,Z362⟩,(R u18 Z1077 18),Z2019,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z543,Z4135,Z543,Z543⟩,Z1280,Z2252,Z3613⟩,⟨Z702,(R u61 Z1456 61),(R u34 (R u18 Z2557 18) 34),Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3978,(R u65 Z226 65),(R u65 Z226 65)⟩,Z936,(R u98 Z1827 98),Z2946⟩,⟨⟨(R Z405 u104 104),Z4062,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1126,(R (R Z2112 u97 97) u109 109),Z3339⟩,⟨⟨Z571,Z4160,Z571,Z571⟩,(R u82 Z1323 82),Z2271,Z3661⟩,⟨Z729,Z1514,Z2652,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,Z786,(R (R Z1628 u31 31) u64 64),(R Z2696 u114 114)⟩,⟨⟨Z309,Z4008,Z309,Z309⟩,(R u18 Z983 18),(R u34 Z1917 34),Z3071⟩,⟨⟨Z471,Z4095,Z471,Z471⟩,Z1189,(R u98 Z2161 98),Z3488⟩,⟨Z616,(R Z1391 u123 123),Z2368,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,Z816,Z1754,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z335,Z4028,Z335,Z335⟩,Z1048,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,(R Z1232 u96 96),(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨Z652,Z1428,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3795⟩⟩,⟨⟨⟨Z186,Z3964,Z186,Z186⟩,(R u82 Z901 82),(R Z1794 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z380,Z4047,Z380,Z380⟩,(R u18 Z1088 18),Z2028,Z3317⟩,⟨⟨Z547,Z4139,Z547,Z547⟩,(R u18 Z1290 18),Z2256,Z3617⟩,⟨Z712,(R u61 Z1467 61),Z2604,Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3983,(R u65 Z233 65),(R u65 Z233 65)⟩,Z951,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z415 1),(R Z4068 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3395⟩,⟨Z588,(R u82 Z1332 82),(R u61 Z2284 61),Z3683⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 Z1533 126),Z2664,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3925 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z791,(R u34 (R u1 Z1663 1) 34),(R u61 Z2705 61)⟩,⟨⟨Z316,Z4012,Z316,Z316⟩,(R u82 Z998 82),(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z497,(R Z4104 u109 109),Z497,Z497⟩,Z1197,Z2174,Z3495⟩,⟨Z620,Z1399,(R u126 Z2374 126),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z826 u96 96),Z1769,Z2782⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,Z1059,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z529,(R Z4124 u109 109),Z529,Z529⟩,Z1251,Z2229,Z3561⟩,⟨(R Z669 u109 109),Z1440,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3816⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3969,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z907 82),(R u34 Z1800 34),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z385,Z4053,Z385,Z385⟩,(R u82 Z1103 82),Z2065,Z3323⟩,⟨⟨Z556,Z4147,Z556,Z556⟩,(R u18 Z1299 18),Z2261,Z3632⟩,⟨Z717,Z1479,(R (R Z2620 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨Z244,(R Z3987 u96 96),Z244,Z244⟩,Z962,Z1854,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),(R Z4073 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1157 95),(R u34 Z2132 34),Z3432⟩,⟨Z595,Z1349,(R u61 Z2295 61),Z3691⟩,⟨(R u95 Z758 95),(R u126 Z1545 126),Z2673,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3912,(R u1 Z9 1),(R u1 Z9 1)⟩,Z779,(R u127 (R u95 Z1595 95) 127),Z2682⟩,⟨⟨(R Z295 u66 66),Z3996,(R Z295 u66 66),(R Z295 u66 66)⟩,Z967,Z1888,Z2994⟩,⟨⟨(R u65 Z443 65),Z4079,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1169 95),(R u98 Z2148 98),Z3452⟩,⟨Z604,(R u95 Z1368 95),Z2331,Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3931,(R u1 Z99 1),(R u1 Z99 1)⟩,Z796,(R u34 Z1723 34),Z2733⟩,⟨⟨Z322,(R Z4019 u96 96),Z322,Z322⟩,(R u82 Z1009 82),(R Z1955 u104 104),Z3113⟩,⟨⟨Z512,Z4110,Z512,Z512⟩,Z1214,Z2198,Z3519⟩,⟨Z631,Z1406,Z2448,Z3774⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3956,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 (R u1 Z840 1) 18),Z1780,(R u126 Z2794 126)⟩,⟨⟨Z351,Z4039,Z351,Z351⟩,Z1072,Z2016,(R u126 Z3222 126)⟩,⟨⟨Z539,(R Z4130 u109 109),Z539,Z539⟩,Z1271,Z2240,Z3579⟩,⟨Z694,(R Z1446 u96 96),(R (R Z2538 u97 97) u114 114),Z3829⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3975,(R u1 Z213 1),(R u1 Z213 1)⟩,Z926,(R u34 Z1812 34),(R u61 Z2919 61)⟩,⟨⟨(R Z402 u104 104),Z4059,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1115 82),Z2094,Z3333⟩,⟨⟨Z564,Z4156,Z564,Z564⟩,(R u82 Z1316 82),Z2268,Z3644⟩,⟨Z722,Z1502,(R (R Z2645 u119 119) u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3916,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z783,(R (R u95 Z1600 95) u96 96),Z2692⟩,⟨⟨Z303,Z4000,Z303,Z303⟩,(R u18 Z972 18),Z1905,(R u126 Z3003 126)⟩,⟨⟨(R u65 Z450 65),Z4087,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1184,(R u98 Z2157 98),Z3464⟩,⟨Z613,(R u95 Z1378 95),Z2344,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3937,(R u1 Z104 1),(R u1 Z104 1)⟩,Z810,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z331,(R Z4024 u109 109),Z331,Z331⟩,Z1021,(R (R Z1979 u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z518,Z4115,Z518,Z518⟩,Z1227,(R (R Z2217 u111 111) u123 123),Z3539⟩,⟨Z643,Z1413,(R (R Z2459 u47 47) u64 64),Z3791⟩⟩,⟨⟨⟨Z176,Z3961,Z176,Z176⟩,(R u82 (R u65 Z866 65) 82),Z1790,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z374,Z4044,Z374,Z374⟩,(R u18 Z1081 18),Z2020,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z544,Z4136,Z544,Z544⟩,Z1282,Z2253,Z3614⟩,⟨Z704,(R u61 Z1457 61),(R u34 (R u18 Z2560 18) 34),Z3842⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3979,(R u65 Z227 65),(R u65 Z227 65)⟩,Z938,(R u98 Z1828 98),Z2947⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,Z1129,(R (R Z2115 u97 97) u109 109),Z3351⟩,⟨⟨Z572,Z4162,Z572,Z572⟩,(R u82 Z1325 82),Z2273,Z3665⟩,⟨(R Z746 u47 47),(R Z1522 u62 62),Z2653,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3922,(R u65 Z28 65),(R u65 Z28 65)⟩,Z787,(R (R Z1629 u31 31) u64 64),(R Z2697 u114 114)⟩,⟨⟨Z310,Z4009,Z310,Z310⟩,(R u18 Z984 18),(R u34 Z1918 34),Z3091⟩,⟨⟨(R Z483 u2 2),Z4097,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1190,(R u98 Z2163 98),Z3489⟩,⟨Z617,Z1394,(R u126 Z2369 126),Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z818,Z1763,Z2753⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,Z1053,Z1997,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,(R Z1233 u96 96),Z2223,Z3553⟩,⟨(R Z666 u109 109),Z1429,(R (R Z2483 u104 104) u111 111),Z3800⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3965,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z902 82),(R Z1795 u97 97),Z2898⟩,⟨⟨Z381,Z4048,Z381,Z381⟩,(R u18 Z1089 18),Z2031,Z3318⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,(R u18 Z1293 18),Z2257,Z3618⟩,⟨Z713,(R u95 Z1474 95),(R (R Z2615 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3984,(R u65 Z237 65),(R u65 Z237 65)⟩,Z952,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),(R (R Z4069 u96 96) u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2126 34),Z3397⟩,⟨Z590,(R u82 Z1334 82),Z2285,Z3684⟩,⟨(R (R Z750 u31 31) u47 47),Z1534,Z2665,Z3901⟩⟩⟩,⟨⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z792,(R u34 (R u1 Z1666 1) 34),(R u61 Z2708 61)⟩,⟨⟨Z317,Z4013,Z317,Z317⟩,(R u82 Z999 82),(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z498,Z4105,Z498,Z498⟩,Z1199,(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨Z621,Z1400,(R u126 Z2375 126),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z827 u96 96),Z1770,Z2783⟩,⟨⟨Z345,Z4034,Z345,Z345⟩,Z1064,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z530,(R Z4125 u109 109),Z530,Z530⟩,Z1260,Z2230,Z3572⟩,⟨(R Z670 u109 109),(R Z1441 u96 96),Z2488,Z3817⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3970,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z910 82),(R u34 Z1801 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z387,Z4054,Z387,Z387⟩,(R u82 Z1107 82),Z2076,Z3324⟩,⟨⟨Z557,Z4149,Z557,Z557⟩,(R u18 Z1302 18),Z2262,Z3635⟩,⟨Z718,(R u95 Z1484 95),Z2623,Z3862⟩⟩,⟨⟨⟨Z249,(R Z3988 u96 96),Z249,Z249⟩,Z963,Z1866,Z2965⟩,⟨⟨(R u65 Z434 65),(R Z4074 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1158,(R u34 Z2134 34),Z3434⟩,⟨Z597,(R (R Z1363 u31 31) u59 59),(R u61 Z2296 61),Z3706⟩,⟨(R u95 Z767 95),(R u126 Z1546 126),Z2678,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3913,(R u1 Z12 1),(R u1 Z12 1)⟩,Z780,(R u127 (R u95 Z1597 95) 127),Z2683⟩,⟨⟨(R Z296 u66 66),(R Z3997 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,Z969,Z1894,Z2995⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1172 95),(R u98 Z2151 98),Z3460⟩,⟨Z606,Z1369,Z2333,Z3724⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,Z797,(R u34 (R Z1729 u2 2) 34),Z2736⟩,⟨⟨Z328,Z4020,Z328,Z328⟩,(R u82 Z1010 82),Z1958,Z3117⟩,⟨⟨Z513,Z4111,Z513,Z513⟩,Z1215,Z2200,Z3521⟩,⟨Z632,Z1407,Z2453,Z3784⟩⟩,⟨⟨⟨Z172,Z3957,Z172,Z172⟩,(R u82 (R u65 Z859 65) 82),Z1781,(R Z2802 u114 114)⟩,⟨⟨Z352,(R Z4040 u109 109),Z352,Z352⟩,Z1074,Z2017,(R u126 Z3223 126)⟩,⟨⟨Z541,(R Z4131 u109 109),Z541,Z541⟩,Z1274,Z2242,Z3601⟩,⟨Z695,Z1447,(R (R Z2539 u97 97) u114 114),Z3830⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3976,(R u65 Z221 65),(R u65 Z221 65)⟩,Z934,(R u34 Z1813 34),(R u61 Z2930 61)⟩,⟨⟨(R Z403 u104 104),Z4060,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1120 82),Z2100,Z3335⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R u82 Z1319 82),Z2269,Z3649⟩,⟨Z723,Z1503,(R (R Z2646 u119 119) u123 123),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,Z784,Z1617,Z2693⟩,⟨⟨Z306,Z4006,Z306,Z306⟩,(R u18 Z973 18),(R u34 Z1911 34),(R u126 Z3004 126)⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1186,(R u98 Z2158 98),Z3465⟩,⟨Z614,(R u95 Z1379 95),(R Z2354 u62 62),Z3745⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,Z812,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z332,Z4025,Z332,Z332⟩,Z1023,(R (R Z1982 u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,(R Z1229 u96 96),(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨Z646,Z1423,(R (R Z2460 u47 47) u64 64),Z3792⟩⟩,⟨⟨⟨Z184,Z3962,Z184,Z184⟩,(R u18 Z894 18),Z1791,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z377,Z4045,Z377,Z377⟩,(R u18 Z1083 18),Z2021,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z545,Z4137,Z545,Z545⟩,Z1285,Z2254,Z3615⟩,⟨Z706,(R u61 Z1465 61),(R u34 (R u18 Z2561 18) 34),Z3847⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3981,(R u65 Z231 65),(R u65 Z231 65)⟩,Z940,(R u98 Z1829 98),Z2948⟩,⟨⟨(R u1 Z411 1),(R Z4065 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1135,Z2117,Z3357⟩,⟨⟨Z575,Z4163,Z575,Z575⟩,(R u82 Z1328 82),Z2275,Z3670⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1525 u62 62),Z2654,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3923,(R u65 Z29 65),(R u65 Z29 65)⟩,Z789,(R (R Z1630 u31 31) u64 64),(R Z2699 u114 114)⟩,⟨⟨Z314,Z4010,Z314,Z314⟩,(R u18 Z985 18),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4099,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1191,Z2166,Z3491⟩,⟨Z618,Z1395,Z2370,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z821,Z1765,(R Z2778 u62 62)⟩,⟨⟨Z341,Z4030,Z341,Z341⟩,Z1057,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,Z1235,Z2224,Z3559⟩,⟨(R Z667 u109 109),Z1430,(R (R Z2484 u111 111) u128 128),Z3810⟩⟩,⟨⟨⟨Z194,(R Z3966 u96 96),Z194,Z194⟩,(R u82 Z903 82),(R Z1796 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z382,(R Z4050 u96 96),Z382,Z382⟩,(R u18 Z1093 18),Z2033,Z3319⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,(R u18 Z1296 18),Z2258,Z3619⟩,⟨Z715,(R u95 Z1475 95),(R (R Z2616 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3985,(R u65 Z238 65),(R u65 Z238 65)⟩,Z953,(R Z1850 u104 104),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),(R Z4070 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z3418⟩,⟨Z592,Z1337,(R u61 Z2286 61),Z3686⟩,⟨Z755,(R u126 Z1535 126),Z2670,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3928,(R u1 Z89 1),(R u1 Z89 1)⟩,Z793,(R u34 (R u1 Z1668 1) 34),(R u61 Z2709 61)⟩,⟨⟨Z318,Z4014,Z318,Z318⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R Z3097 u64 64)⟩,⟨⟨(R Z509 u66 66),Z4106,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1200,(R (R Z2193 u47 47) u59 59),Z3500⟩,⟨Z622,Z1401,(R Z2377 u109 109),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3951 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z833 1) 18),Z1777,(R u126 Z2787 126)⟩,⟨⟨Z346,(R Z4035 u96 96),Z346,Z346⟩,Z1065,(R (R Z2010 u111 111) u119 119),(R (R u61 Z3149 61) u62 62)⟩,⟨⟨Z531,(R Z4127 u109 109),Z531,Z531⟩,Z1265,Z2231,Z3575⟩,⟨Z671,(R Z1442 u96 96),Z2513,Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3971 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1802 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z391,(R Z4055 u109 109),Z391,Z391⟩,(R u82 Z1109 82),Z2077,Z3325⟩,⟨⟨Z558,Z4153,Z558,Z558⟩,(R u18 Z1303 18),Z2265,Z3639⟩,⟨Z719,(R Z1498 u125 125),Z2630,Z3863⟩⟩,⟨⟨⟨Z275,Z3989,Z275,Z275⟩,Z964,Z1867,Z2968⟩,⟨⟨(R u65 Z437 65),(R Z4075 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1160 95),(R u34 Z2135 34),Z3437⟩,⟨Z598,(R (R Z1364 u31 31) u59 59),(R Z2298 u47 47),Z3716⟩,⟨(R Z772 u111 111),(R Z1547 u96 96),Z2679,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3914,(R u1 Z14 1),(R u1 Z14 1)⟩,Z781,(R u127 (R u95 Z1598 95) 127),Z2690⟩,⟨⟨(R Z298 u66 66),(R Z3998 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,Z970,(R (R Z1900 u97 97) u109 109),(R u126 Z2997 126)⟩,⟨⟨(R u65 Z447 65),(R Z4083 u109 109),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1178 u119 119),(R u98 Z2152 98),Z3462⟩,⟨Z610,Z1370,Z2338,Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3935,(R u1 Z101 1),(R u1 Z101 1)⟩,Z805,(R u98 Z1735 98),Z2745⟩,⟨⟨Z329,Z4022,Z329,Z329⟩,(R u82 Z1011 82),Z1959,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z515,Z4112,Z515,Z515⟩,Z1218,Z2205,Z3524⟩,⟨Z633,Z1411,(R (R Z2456 u47 47) u64 64),Z3787⟩⟩,⟨⟨⟨Z174,Z3958,Z174,Z174⟩,(R u82 (R u65 Z862 65) 82),Z1782,Z2859⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1076,Z2018,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z542,Z4133,Z542,Z542⟩,Z1277,Z2250,Z3602⟩,⟨Z701,(R u61 Z1454 61),(R u34 (R u18 Z2551 18) 34),Z3831⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3977,(R u65 Z225 65),(R u65 Z225 65)⟩,Z935,(R u34 Z1814 34),(R u61 Z2931 61)⟩,⟨⟨(R Z404 u104 104),Z4061,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1121 82),Z2106,Z3337⟩,⟨⟨Z569,Z4159,Z569,Z569⟩,(R u82 Z1322 82),Z2270,Z3651⟩,⟨Z724,Z1512,Z2647,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,Z785,Z1623,(R Z2695 u114 114)⟩,⟨⟨Z308,Z4007,Z308,Z308⟩,(R u18 Z981 18),(R u34 Z1916 34),(R Z3015 u114 114)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1187,(R u98 Z2160 98),Z3467⟩,⟨Z615,(R u95 Z1384 95),(R u126 Z2367 126),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,Z814,Z1746,(R Z2751 u125 125)⟩,⟨⟨Z333,Z4026,Z333,Z333⟩,Z1025,(R (R Z1983 u47 47) u55 55),(R Z3123 u128 128)⟩,⟨⟨Z521,Z4118,Z521,Z521⟩,(R Z1230 u96 96),(R (R Z2221 u111 111) u123 123),Z3542⟩,⟨Z650,Z1424,Z2474,Z3794⟩⟩,⟨⟨⟨Z185,Z3963,Z185,Z185⟩,(R u18 (R Z900 u2 2) 18),Z1792,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z378,Z4046,Z378,Z378⟩,(R u18 Z1087 18),Z2025,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,Z1288,Z2255,Z3616⟩,⟨Z711,(R u61 Z1466 61),Z2594,Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3982,(R u65 Z232 65),(R u65 Z232 65)⟩,Z950,(R u98 Z1839 98),Z2958⟩,⟨⟨(R u1 Z414 1),(R Z4067 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1141,(R u34 Z2119 34),Z3384⟩,⟨⟨Z586,Z4165,Z586,Z586⟩,(R u82 Z1329 82),(R u61 Z2282 61),Z3680⟩,⟨(R (R Z748 u31 31) u47 47),Z1532,Z2655,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,Z790,(R (R Z1631 u31 31) u64 64),Z2700⟩,⟨⟨Z315,Z4011,Z315,Z315⟩,(R u82 Z997 82),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,Z1192,Z2170,Z3493⟩,⟨Z619,Z1398,(R u126 Z2371 126),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3946 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z824 u96 96),Z1768,(R u126 Z2781 126)⟩,⟨⟨Z342,Z4031,Z342,Z342⟩,Z1058,(R (R Z2006 u104 104) u111 111),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,Z1247,Z2226,Z3560⟩,⟨(R Z668 u109 109),Z1436,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3813⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3967,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z906 82),Z1799,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z384,Z4051,Z384,Z384⟩,(R u18 Z1094 18),Z2064,Z3321⟩,⟨⟨Z554,Z4145,Z554,Z554⟩,(R u18 Z1297 18),Z2259,Z3620⟩,⟨Z716,Z1478,(R (R Z2619 u55 55) u59 59),Z3860⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3986,(R u65 Z239 65),(R u65 Z239 65)⟩,Z961,Z1852,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z423 1),(R Z4071 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z3424⟩,⟨Z594,Z1341,(R u61 Z2293 61),Z3688⟩,⟨(R u95 Z756 95),(R u126 Z1536 126),Z2671,(R Z3903 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3929,(R u1 Z90 1),(R u1 Z90 1)⟩,Z794,(R u34 (R u1 Z1669 1) 34),(R u61 Z2720 61)⟩,⟨⟨Z319,Z4017,Z319,Z319⟩,(R u82 Z1007 82),(R u98 Z1949 98),Z3111⟩,⟨⟨(R Z510 u66 66),Z4108,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3506⟩,⟨Z628,Z1403,Z2435,Z3769⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,(R u18 (R u1 Z836 1) 18),Z1778,(R u126 Z2788 126)⟩,⟨⟨Z347,Z4036,Z347,Z347⟩,Z1069,Z2013,(R u126 Z3220 126)⟩,⟨⟨Z532,(R Z4128 u109 109),Z532,Z532⟩,Z1267,Z2233,Z3577⟩,⟨Z690,(R Z1443 u96 96),Z2525,Z3826⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3972,(R u1 Z207 1),(R u1 Z207 1)⟩,Z917,(R u34 Z1810 34),Z2912⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,(R u82 Z1113 82),Z2089,Z3327⟩,⟨⟨Z559,Z4154,Z559,Z559⟩,(R u18 Z1306 18),Z2266,Z3641⟩,⟨Z720,Z1500,(R (R Z2641 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,Z965,Z1877,(R Z2990 u62 62)⟩,⟨⟨(R u65 Z440 65),(R Z4076 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1163 95),(R u34 Z2137 34),Z3439⟩,⟨Z599,(R (R Z1366 u31 31) u59 59),Z2329,Z3719⟩,⟨Z777,(R u127 (R u95 Z1592 95) 127),Z2680,(R Z3908 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
