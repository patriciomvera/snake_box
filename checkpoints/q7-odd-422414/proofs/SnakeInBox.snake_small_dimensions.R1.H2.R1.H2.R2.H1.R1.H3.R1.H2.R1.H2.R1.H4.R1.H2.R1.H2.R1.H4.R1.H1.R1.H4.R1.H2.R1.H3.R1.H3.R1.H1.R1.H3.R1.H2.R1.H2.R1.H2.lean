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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704809578) (lf 90119) (lf 90119)) (lf 1400995) (lf 14564270279) (lf 136905641320661)) (node (node (lf 43432789811215) (lf 16241279043) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 102158438020455122562727954) (lf 3244315)) (node (lf 17044108140563) (lf 4094107701) (lf 9150593986187843240088) (lf 3375457)) (node (lf 102814874558611) (lf 1548349) (lf 108807751488355205353373736) (lf 10939990040))) (node (node (node (lf 2617368583) (lf 128654538260526) (lf 2617368583) (lf 2617368583)) (lf 56628540203047) (lf 113263389532298) (lf 136904835801273)) (node (node (lf 113810124955787) (lf 133055269191766) (lf 113810124955787) (lf 113810124955787)) (lf 1433647) (lf 14295916693) (lf 3244331)) (node (lf 87421443301511) (lf 1396146674501730326) (lf 53332555767837) (lf 3228009)) (node (lf 8117414157133615939732) (lf 1532079) (lf 7315742795) (lf 10940022812))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 1384489) (lf 183623744012302) (lf 15906611389)) (node (node (lf 10805715087) (lf 15704342629) (lf 10805715087) (lf 10805715087)) (lf 62125695688721) (lf 118761685926086) (lf 3522871)) (node (lf 1253401) (lf 66524279136297) (lf 123709890961569) (lf 3342709)) (node (lf 53328528793629) (lf 696393) (lf 132507057873069) (lf 95668115193886))) (node (node (node (lf 11476787339) (lf 737344) (lf 11476787339) (lf 11476787339)) (lf 15637881001) (lf 16175079629) (lf 3449251)) (node (lf 12013707411) (lf 63225610002451) (lf 119311441764505) (lf 3342663)) (node (lf 7969822190145161576584) (lf 1116994424628740248) (lf 1612345848116297798) (lf 95667175669776)) (node (lf 88521357631633) (lf 127008023060679) (lf 1990771) (lf 12214255651)))) (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 1908937) (lf 16712114389)) (node (node (lf 25840603750407) (lf 123159127523406) (lf 25840603750407) (lf 25840603750407)) (lf 4094042157) (lf 133605092909203) (lf 3490079)) (node (lf 47832447000599) (lf 12685058227) (lf 6241869899) (lf 3514795)) (node (lf 837756402579759242) (lf 35738221977629) (lf 136904835915977) (lf 10201071640))) (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 1679563) (lf 136904768684216)) (node (node (lf 6420178585566483398790) (lf 15435874394) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360113478899384334) (lf 16443482325) (lf 3457327)) (node (lf 118207768879239) (lf 101717107957911) (lf 15101305037) (lf 3309933)) (node (lf 1302559) (lf 1433759) (lf 130307900334251) (lf 10469507100))) (node (node (node (lf 900812294115631238) (lf 117660227125306) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825606697) (lf 13893165199) (lf 15839494332)) (node (node (lf 6493974569610265067656) (lf 128658296356966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 118211594469526) (lf 3440961)) (node (lf 84628054252200188107210772) (lf 35737953443865) (lf 1859683) (lf 3449251)) (node (lf 35736342749201) (lf 1745097) (lf 16175177901) (lf 10603749406))) (node (node (node (lf 13624500363) (lf 15704342592) (lf 13624500363) (lf 13624500363)) (lf 90068884532266470469812234) (lf 15101141137) (lf 3178761)) (node (lf 14161207443) (lf 133603213615283) (lf 136903762043081) (lf 3440975)) (node (lf 17044376608779) (lf 4094124083) (lf 128108608643271) (lf 9664225296)) (node (lf 123705863954577) (lf 127007486173319) (lf 7718199347) (lf 524323)))) (node (node (node (node (lf 1204363) (lf 11677466670) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 15638012041) (lf 2039929)) (node (node (lf 87420906365067) (lf 133054732320846) (lf 87420906365067) (lf 87420906365067)) (lf 7315234829) (lf 1744981) (lf 3227941)) (node (lf 30238650327047) (lf 12416622741) (lf 6107586587) (lf 3309923)) (node (lf 51131384569877) (lf 12685107381) (lf 136905372803241) (lf 10201284632))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 1941709) (lf 942139)) (node (node (lf 1187857) (lf 16643981402) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 1540279456911474758) (lf 3162419)) (node (lf 118208171532423) (lf 12282290327) (lf 14832738461) (lf 3441009)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 129758144512170) (lf 123155772080156))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 11879653543) (lf 16174932173) (lf 3187075)) (node (node (lf 5570207763) (lf 131957099724906) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 53332287348761) (lf 3547567)) (node (lf 119307817394327) (lf 136901614297269) (lf 133056343859362) (lf 3187075)) (node (lf 53328528777241) (lf 56630687948871) (lf 202317723697256) (lf 123155906297886))) (node (node (node (lf 95118293082253) (lf 13825065027) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 1008919579920498832) (lf 3457297)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 123709622493337) (lf 3342675)) (node (lf 32437673615379) (lf 3959840795) (lf 127008761233574) (lf 123154966773776)) (node (lf 123705863905425) (lf 1035945575462789254) (lf 133605898215603) (lf 14362001443)))) (node (node (node (node (lf 1105927) (lf 11677679662) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 50033081278475) (lf 1693419988130136120)) (node (node (lf 96216999387271) (lf 14362124374) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 7852433429) (lf 3211559)) (node (lf 84023517546404981246148614) (lf 1499191) (lf 53332555817045) (lf 3457383)) (node (lf 121506840682637) (lf 12685058205) (lf 1117020816129196200) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 15906480269) (lf 1702423338423107642)) (node (node (lf 79724190736521) (lf 131956428636256) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622121) (lf 119311441748167) (lf 3359031)) (node (lf 7896026205551489900690) (lf 66524279136309) (lf 193520556802136) (lf 3539313)) (node (lf 1318945) (lf 581699) (lf 1941613) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 136351925076026) (lf 9597722763) (lf 9597722763)) (lf 12416589993) (lf 13893181585) (lf 3285391)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 1080961229026328744) (lf 66526963769417) (lf 3342661)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 893029) (lf 83572547584016)) (node (lf 35736342700049) (lf 98531217821732469624815622) (lf 16175177961) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 827459) (lf 1171471) (lf 1171471)) (lf 129205167022219) (lf 50033618231379) (lf 3293461)) (node (lf 117108525703317) (lf 3825639475) (lf 136904298930329) (lf 3490135)) (node (lf 50031738740763) (lf 103916399648939) (lf 66527500755017) (lf 133050571571216)) (node (lf 352291) (lf 7047159881) (lf 133605831098546) (lf 15033172003))))) (node (node (node (node (node (lf 155655) (lf 16107044899) (lf 155655) (lf 155655)) (lf 1466531) (lf 15638012103) (lf 136905641320629)) (node (node (lf 43433863553039) (lf 16643981379) (lf 43433863553039) (lf 43433863553039)) (lf 3288703019) (lf 133605092925651) (lf 3359007)) (node (lf 30238650343447) (lf 7852204085) (lf 9150593986187843141784) (lf 3440993)) (node (lf 102814874558603) (lf 35738222026805) (lf 136905372803303) (lf 95667712540696))) (node (node (node (lf 4764852231) (lf 131953073193006) (lf 4764852231) (lf 4764852231)) (lf 56628003266567) (lf 128656552321162) (lf 136905574121688)) (node (node (lf 113811198697611) (lf 136353804124246) (lf 113811198697611) (lf 113811198697611)) (lf 26941189316623) (lf 14832836821) (lf 3309867)) (node (lf 100615985504407) (lf 1396146124410372118) (lf 53332555702301) (lf 3309929)) (node (lf 8117414157133615939724) (lf 1532063) (lf 7315742763) (lf 95667980976156))) (node (node (node (lf 92919001391241) (lf 12482773050) (lf 92919001391241) (lf 92919001391241)) (lf 3288670247) (lf 1504245711217672206) (lf 16376496348)) (node (node (lf 9731940489) (lf 16107044965) (lf 9731940489) (lf 9731940489)) (lf 62126769446957) (lf 972895731106496662) (lf 3277117)) (node (lf 31338296188951) (lf 66524279136281) (lf 15101304993) (lf 3252619)) (node (lf 18144022437905) (lf 696397) (lf 15906726093) (lf 100066161770526))) (node (node (node (lf 13624270987) (lf 15033172032) (lf 13624270987) (lf 13624270987)) (lf 15637749897) (lf 15101173905) (lf 3482023)) (node (lf 14161191059) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3162443)) (node (lf 7969822190145161560200) (lf 1116994424628641944) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 123705863954589) (lf 118210990497927) (lf 7852679267) (lf 12215148598)))) (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 1646729) (lf 16712114357)) (node (node (lf 43432789794823) (lf 126457662455886) (lf 43432789794823) (lf 43432789794823)) (lf 7315267629) (lf 117661972979858) (lf 3522847)) (node (lf 30238650327059) (lf 12148170901) (lf 51133398212635) (lf 3539297)) (node (lf 837755303000948874) (lf 35738221912093) (lf 136904835915945) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 12214337590) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 14832738507) (lf 1121530463204868280)) (node (node (lf 7600842271574581174410) (lf 15704342618) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1360112928808026126) (lf 14832803989) (lf 3506479)) (node (lf 118209782161559) (lf 12416639143) (lf 123709890863261) (lf 3342701)) (node (lf 18144022421519) (lf 102266796621982) (lf 130307900137643) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 12482986042) (lf 1138699) (lf 1138699)) (lf 7046832169) (lf 113813078204559) (lf 134156258083004)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 1777753) (lf 3473729)) (node (lf 88520954929301) (lf 66524816023593) (lf 106994141370980030466244642) (lf 3473785)) (node (lf 53328528793617) (lf 1745101) (lf 15906480301) (lf 113260301500446))) (node (node (node (lf 7453250302387237781643) (lf 16107044928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082665643) (lf 16174882961) (lf 3211529)) (node (lf 12013756563) (lf 133602810945683) (lf 119311441666201) (lf 3457359)) (node (lf 32437673631771) (lf 4094124075) (lf 127558852821190) (lf 113259361976336)) (node (lf 88521223381137) (lf 127008023044231) (lf 134706483716307) (lf 1335360)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 1663051) (lf 66527500640313)) (node (node (lf 96216999387275) (lf 136353267253326) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 7852433491) (lf 3260709)) (node (lf 47830836371463) (lf 16443187381) (lf 6107521051) (lf 3342691)) (node (lf 86322065875085) (lf 103916399599773) (lf 132506789159081) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 12214550582) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 1679501) (lf 876635)) (node (node (lf 82208726765350394861289480) (lf 15033213024) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1450033) (lf 1540279456911474710) (lf 3277107)) (node (lf 118209782210711) (lf 828762948696850582) (lf 1008927826794610844) (lf 3457393)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 129758144315562) (lf 126454307012636))) (node (node (node (lf 2885804043) (lf 128655343566906) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 13893214353) (lf 3195139)) (node (node (lf 1812127763) (lf 133056611369066) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 66526426882121) (lf 3178821)) (node (lf 101715094462601) (lf 101717107875993) (lf 133056612294818) (lf 3219847)) (node (lf 35736342732817) (lf 56630151012359) (lf 1657386792527921200) (lf 126454441230366))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 129204227498123) (lf 1080977173958426768) (lf 3490065)) (node (lf 10182981059645553156114) (lf 6863008549520194945170) (lf 136903762026649) (lf 3359063)) (node (lf 50029859659795) (lf 3959775259) (lf 1908841) (lf 126453501706256)) (node (lf 725166411895472272) (lf 1646665) (lf 134156727894226) (lf 14362632278)))) (node (node (node (node (lf 1543577607) (lf 123156980039726) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 99740291233316286277107722) (lf 1693419987324829752)) (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 15906250925) (lf 14564368595) (lf 3326247)) (node (lf 87421443301523) (lf 31339772698647) (lf 53332555817037) (lf 3506535)) (node (lf 121508719730837) (lf 12684992669) (lf 1117024664621220008) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 128655075131446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322024707362447522) (lf 1695823) (lf 16443613405)) (node (node (lf 9731956877) (lf 133055940280416) (lf 9731956877) (lf 9731956877)) (lf 62125695688745) (lf 119311441748119) (lf 3424567)) (node (lf 7896026202252887867526) (lf 35737953558569) (lf 1585320401323098144) (lf 3178869)) (node (lf 18144022470681) (lf 614467) (lf 13429720636300764741676) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 548928) (lf 10403029131) (lf 10403029131)) (lf 11879653513) (lf 16175079631) (lf 3293443)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 1080961229026328720) (lf 66526963769369) (lf 3162439)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 958565) (lf 85771570872336)) (node (lf 53328528744465) (lf 118211393167559) (lf 16175177905) (lf 136350046027806))) (node (node (node (lf 25839664226315) (lf 15435874371) (lf 25839664226315) (lf 25839664226315)) (lf 6862972516324592599178) (lf 47834460741651) (lf 3211543)) (node (lf 954862087250813074) (lf 4094074931) (lf 136903761928345) (lf 3539287)) (node (lf 85232590957988797898440714) (lf 103916399648923) (lf 66528037642281) (lf 136349106503696)) (node (lf 417827) (lf 5973286921) (lf 2007157) (lf 15033720928))))) (node (node (node (node (node (lf 548875) (lf 16107462768) (lf 548875) (lf 548875)) (lf 1859747) (lf 13490512009) (lf 16443662549)) (node (node (lf 25840603750411) (lf 117661569302606) (lf 25840603750411) (lf 25840603750411)) (lf 4094009387) (lf 118211795902611) (lf 3440927)) (node (lf 47830836387863) (lf 7852236853) (lf 9150593986187708924056) (lf 3473761)) (node (lf 711654513434574986) (lf 35738222026797) (lf 132506789404873) (lf 100065759117336))) (node (node (node (lf 2617434119) (lf 133052584837166) (lf 2617434119) (lf 2617434119)) (lf 88858040197222780681601030) (lf 1679437) (lf 136905574121656)) (node (node (lf 113810124955783) (lf 15033172058) (lf 113810124955783) (lf 113810124955783)) (lf 1360113478899417126) (lf 16443449557) (lf 3359023)) (node (lf 118208171548823) (lf 12416639155) (lf 15101305045) (lf 3342697)) (node (lf 8117414155484147122316) (lf 1499311) (lf 7181262891) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 3825541159) (lf 13893198023) (lf 16376496316)) (node (node (lf 11879456909) (lf 16241279077) (lf 11879456909) (lf 11879456909)) (lf 35737416572945) (lf 118761685926038) (lf 3350935)) (node (lf 48930482233367) (lf 35737953542169) (lf 15101272225) (lf 3375481)) (node (lf 35736342749209) (lf 11953940565911115726914) (lf 15906726061) (lf 102265185058846))) (node (node (node (lf 11476885643) (lf 827456) (lf 11476885643) (lf 11476885643)) (lf 8560118009301034123400) (lf 16174915729) (lf 3514795)) (node (lf 10403111059) (lf 133602945179827) (lf 136904298930391) (lf 3342667)) (node (lf 1269787) (lf 1116994424494424216) (lf 1612345848116068390) (lf 102264245534736)) (node (lf 88521357598865) (lf 127008023109831) (lf 7852679219) (lf 12482723875)))) (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 15638143177) (lf 16443416757)) (node (node (lf 43433863667727) (lf 128656685744206) (lf 43433863667727) (lf 43433863667727)) (lf 4094009357) (lf 133055135768722) (lf 3178789)) (node (lf 47830836371475) (lf 16443154611) (lf 6241869851) (lf 3162467)) (node (lf 837756402512576650) (lf 11658617006051033448476) (lf 128108608430249) (lf 113259898847256))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 15906480331) (lf 942187)) (node (node (lf 7600842271574581174406) (lf 16107044954) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11879702699) (lf 9003002018649834406036) (lf 3522863)) (node (lf 118208171532435) (lf 12282388647) (lf 15101304989) (lf 3285391)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 129207851638955) (lf 117658213859356))) (node (node (node (lf 1812045835) (lf 123157785346106) (lf 1812045835) (lf 1812045835)) (lf 3825541129) (lf 113813011087502) (lf 134156258083004)) (node (node (lf 1812111379) (lf 133056342933606) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 66526426882133) (lf 3506497)) (node (lf 101715094462613) (lf 66524816023577) (lf 133606435250403) (lf 3506553)) (node (lf 53330676293663) (lf 14228750536) (lf 1080994218401956012) (lf 117658348077086))) (node (node (node (lf 42333143965709) (lf 16241279040) (lf 42333143965709) (lf 42333143965709)) (lf 129204361732267) (lf 16175079569) (lf 3293449)) (node (lf 14161240211) (lf 133603213631667) (lf 136903762043033) (lf 3490127)) (node (lf 50029859676187) (lf 4094124059) (lf 127558852821158) (lf 117657408552976)) (node (lf 123705863938201) (lf 963883583378350214) (lf 134706483716275) (lf 548899)))) (node (node (node (node (lf 1335443) (lf 113261375242286) (lf 1335443) (lf 1335443)) (lf 1482925) (lf 50033081294923) (lf 1693419988130267224)) (node (node (lf 113809185431691) (lf 14362034262) (lf 113809185431691) (lf 113809185431691)) (lf 12684992683) (lf 6241853525) (lf 3309861)) (node (lf 47832447049751) (lf 16443220149) (lf 12765561280206010400794) (lf 3359079)) (node (lf 121506572230805) (lf 12685107373) (lf 136904835670185) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 15906611405) (lf 876603)) (node (node (lf 10035244966473436872716) (lf 126458870415456) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 35737416622125) (lf 1540279456911376406) (lf 3309875)) (node (lf 118209782145159) (lf 1515577) (lf 1843297) (lf 3482023)) (node (lf 10805829783) (lf 1441187618913386528) (lf 1062978719843958954) (lf 128653330300956))) (node (node (node (lf 5033287691) (lf 131953878499386) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 15101190345) (lf 3227907)) (node (node (lf 3422740499) (lf 136355146301546) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 66526426882073) (lf 3227973)) (node (lf 119307817394325) (lf 136901614297257) (lf 827491) (lf 3342715)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 202317723697200) (lf 128653464518686))) (node (node (node (lf 918828891648401546) (lf 737347) (lf 918828891648401546) (lf 918828891648401546)) (lf 129205167055019) (lf 1080987069563076752) (lf 3522833)) (node (lf 86321931657363) (lf 8929043885775664726162) (lf 136904298930377) (lf 3424599)) (node (lf 32437673615371) (lf 12685107379) (lf 66528037642343) (lf 128652524994576)) (node (lf 1008894837821505688) (lf 5973286983) (lf 134156727894194) (lf 737315)))) (node (node (node (node (lf 2617319431) (lf 11677769774) (lf 2617319431) (lf 2617319431)) (lf 56628540153895) (lf 129206509478091) (lf 136905641238713)) (node (node (lf 113810124972175) (lf 128657222615126) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 14832804051) (lf 3162411)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 53332555816989) (lf 3539303)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 1925227) (lf 136349643374616))) (node (node (node (lf 9740205152083657170950) (lf 131953610063926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8486285992611741450374) (lf 183623744045126) (lf 16443613373)) (node (node (lf 88520417992841) (lf 136354475212896) (lf 88520417992841) (lf 88520417992841)) (lf 35737416622097) (lf 119311441649815) (lf 3473719)) (node (lf 7896026205551489900678) (lf 35737953558553) (lf 193520556802080) (lf 3277173)) (node (lf 18144022470673) (lf 680003) (lf 16175177963) (lf 10603487262))) (node (node (node (lf 11476770955) (lf 13825065024) (lf 11476770955) (lf 11476770955)) (lf 15637815465) (lf 15101190289) (lf 3326211)) (node (lf 10134659219) (lf 1080961229026295952) (lf 123709622509781) (lf 3211591)) (node (lf 7969822190145161576596) (lf 833265998702641304) (lf 1892455) (lf 86871082516496)) (node (lf 53330676293657) (lf 127007486189767) (lf 16175145137) (lf 11677319203))) (node (node (node (lf 25839664226311) (lf 15704342595) (lf 25839664226311) (lf 25839664226311)) (lf 8633859947400709554314) (lf 63228026216531) (lf 3424537)) (node (lf 954862087519248530) (lf 3557187605) (lf 9150593986187843240136) (lf 3539291)) (node (lf 87421711769739) (lf 12550824107) (lf 108807456308923179341512744) (lf 85772107743256)) (node (lf 811043) (lf 7047028745) (lf 13724904574675183108148) (lf 15436374118))))) (node (node (node (node (node (lf 548883) (lf 16241279011) (lf 548883) (lf 548883)) (lf 434221) (lf 1777865) (lf 16443662517)) (node (node (lf 43432789794827) (lf 13825163342) (lf 43432789794827) (lf 43432789794827)) (lf 7315234859) (lf 133604958691475) (lf 3473695)) (node (lf 47830433718279) (lf 12416622771) (lf 6241869907) (lf 3490145)) (node (lf 837756402579759250) (lf 35738222026781) (lf 132506789404841) (lf 102264782405656))) (node (node (node (lf 4765048839) (lf 136351119769646) (lf 4765048839) (lf 4765048839)) (lf 88859811084653856798556166) (lf 7315628109) (lf 136905573990584)) (node (node (lf 113811198697607) (lf 827482) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899417102) (lf 14564368533) (lf 3440943)) (node (lf 100615582834823) (lf 101717107957927) (lf 123709890928797) (lf 3244397)) (node (lf 8117414157133615890572) (lf 1499295) (lf 130307900334283) (lf 102265050841116))) (node (node (node (lf 900803498022609030) (lf 113262180548666) (lf 900803498022609030) (lf 900803498022609030)) (lf 2751782921) (lf 13893197967) (lf 16376365244)) (node (node (lf 11879587985) (lf 16643981413) (lf 11879587985) (lf 11879587985)) (lf 62126769446953) (lf 118761685827734) (lf 3375425)) (node (lf 48932092846103) (lf 66524816023605) (lf 123709823844512) (lf 3424633)) (node (lf 53328528793625) (lf 1679561) (lf 16175177933) (lf 10603724830))) (node (node (node (lf 13624369291) (lf 15435874368) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 16175079625) (lf 3547567)) (node (lf 12013723795) (lf 102816485367955) (lf 123709622509721) (lf 3359055)) (node (lf 17044376608787) (lf 1531963) (lf 1612345298024710182) (lf 9664200720)) (node (lf 123705863954585) (lf 118211393151111) (lf 7718330419) (lf 12483584058)))) (node (node (node (node (lf 1335431) (lf 102266258800686) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 14564270217) (lf 1117027414004367540)) (node (node (lf 81605370651179753903570950) (lf 131955220676686) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7315365933) (lf 133055269986450) (lf 3195173)) (node (lf 47832446984211) (lf 12685090997) (lf 6107586635) (lf 3228003)) (node (lf 1286173) (lf 103916399665309) (lf 136905372803273) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 113261912113206) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 1810637) (lf 942171)) (node (node (lf 7600842271574514024582) (lf 16241279066) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11745452199) (lf 1761367) (lf 3244337)) (node (lf 118209782145171) (lf 12282388631) (lf 14832803997) (lf 3375473)) (node (lf 1288047087694594062) (lf 35737953509409) (lf 129758144512202) (lf 10469720092))) (node (node (node (lf 2885787659) (lf 12483076154) (lf 2885787659) (lf 2885787659)) (lf 7046897705) (lf 15101190349) (lf 3162371)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 97318524493969) (lf 66526963769431) (lf 3522881)) (node (lf 119307280507029) (lf 101717107974297) (lf 128658297348258) (lf 3539321)) (node (lf 35736342732825) (lf 1630279) (lf 1974385) (lf 10603937822))) (node (node (node (lf 86321394720907) (lf 16643981376) (lf 86321394720907) (lf 86321394720907)) (lf 102815948431499) (lf 1080987069697327304) (lf 3211535)) (node (lf 14161436819) (lf 133602945163411) (lf 136904298930389) (lf 3539279)) (node (lf 50031738724379) (lf 3959840811) (lf 127558852591782) (lf 9664413712)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 134706483585203) (lf 13825761358)))) (node (node (node (node (lf 89070240874630) (lf 117659421818926) (lf 89070240874630) (lf 89070240874630)) (lf 98967590600866) (lf 58829979639883) (lf 1693419988130267192)) (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 7852466261) (lf 3326245)) (node (lf 47832446984199) (lf 9002857885867424759956) (lf 1810525) (lf 3424615)) (node (lf 121506572230797) (lf 12685107357) (lf 1080992019110232232) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 12214640694) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 14832738445) (lf 745531)) (node (node (lf 10035244966473436872712) (lf 128657893703776) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 62125695688749) (lf 1540278906820018198) (lf 3326259)) (node (lf 6715326495144419672198) (lf 35737953558581) (lf 53332555800609) (lf 3506545)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 129207784521898) (lf 131951865233436))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 16174932169) (lf 3260675)) (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 66526963769429) (lf 3293509)) (node (lf 119309428007061) (lf 136901614297241) (lf 860261) (lf 3383707)) (node (lf 53330676293661) (lf 98531217785703672605851654) (lf 202317723664432) (lf 131951999451166))) (node (node (node (lf 918828892453707914) (lf 15033172035) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204361715851) (lf 1728595) (lf 3277077)) (node (lf 99516339658901) (lf 1482805) (lf 123709622395033) (lf 3473751)) (node (lf 50029859659787) (lf 12685107371) (lf 62129454243913) (lf 131951059927056)) (node (lf 319523) (lf 7047028807) (lf 134156727763122) (lf 1335386)))) (node (node (node (node (lf 1543626759) (lf 126455514972206) (lf 1543626759) (lf 1543626759)) (lf 30239724199943) (lf 129206509461643) (lf 136905641107641)) (node (node (lf 96217938911371) (lf 131955757547606) (lf 96217938911371) (lf 96217938911371)) (lf 8707709976289488486540) (lf 16443416787) (lf 3195179)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 51133398229021) (lf 3211625)) (node (lf 8117288054694580748428) (lf 1532087) (lf 7315742819) (lf 86871887822876))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 8486322024707295297670) (lf 183623744045070) (lf 16443482301)) (node (node (lf 9731956873) (lf 15435874405) (lf 9731956873) (lf 9731956873)) (lf 62126769446959) (lf 118211661586583) (lf 3506487)) (node (lf 7896026205551422750854) (lf 66524816023607) (lf 193520556769312) (lf 3309941)) (node (lf 35736342749213) (lf 811075) (lf 132507057873101) (lf 10940039198))) (node (node (node (lf 10403045515) (lf 14362001472) (lf 10403045515) (lf 10403045515)) (lf 12416524425) (lf 16174932113) (lf 3350935)) (node (lf 10403094675) (lf 1466419) (lf 136903762043093) (lf 3293511)) (node (lf 7969822186296669536392) (lf 1116994424628740264) (lf 57731273252903) (lf 10939924496)) (node (lf 53330676293649) (lf 113812943986823) (lf 132506990739632) (lf 11678277678))) (node (node (node (lf 25840603766799) (lf 16107044931) (lf 25840603766799) (lf 25840603766799)) (lf 8633913990596238000266) (lf 50033618214931) (lf 3522841)) (node (lf 1237015) (lf 7852171315) (lf 8265118743802991411352) (lf 3318163)) (node (lf 102815008792731) (lf 846779546229620890) (lf 108807751456828358694338600) (lf 86871619387416)) (node (lf 1368227) (lf 1646791) (lf 16712114419) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204246ec5590b75 0x1d9a46fc2c10592 0x237e46f8761057e 0x1132470c4070799) (w 0x237c2eb48e387fe 0x239e03f82a691cb 0x1a0a474c7570e29 0x23b636388eb8eae)) (q (w 0x23c61db88ef835a 0x1c5c479c7490d4d 0x22d42ba88bc91eb 0x23e626d879491ef) (w 0x1d5c36348fb8aea 0x22e426d879891fb 0x5e40d648ff91b2 0x240e03080a89203))) (q (q (w 0xedc367c6670d9d 0x1c5c3a48684920b 0x233c47c88b4920f 0xedc33286cc91f3) (w 0x1d243a349098d12 0x185c486c6c91217 0x1d1c3a48730921f 0x244e0bc884c9223)) (q (w 0x15aa48ac4070a09 0x13ac1e649178a9a 0x246e3ab86a49233 0x24763a387490e05) (w 0x248630c891f8a7e 0x1852491c1cd0a7d 0x23ac38049258aea 0x2162494c1b1124f)))) (q (q (q (w 0x1f12495c8b10c6e 0x24be3e7892d8c6e 0x1862498c7570e89 0x1c023a3c6610e8e) (w 0x23a43a249338eae 0x22b431b8854926b 0x22a431b8850926f 0x186448683b69273)) (q (w 0x24f633187189277 0x1ae2352c8fd0d49 0x95c2cd48fd9262 0x24fe21488e09263) (w 0xf324a0c7570e5d 0x1a2a4a1c45308b2 0x1d0c39349458cce 0x8242dd86910e4f))) (q (q (w 0x16ec39386d4928f 0x1c2433945bb878a 0x1b5611082a48ce7 0x1eda393c2bf076d) (w 0x22c24a4c8ad0a3a 0x1cd4343494b8c6e 0x18dc426494d8d52 0x254631b88ac929f)) (q (w 0x6ba4a9c6371149 0x4a426349558a1a 0x18cc31a884a92af 0x256e0bc81ae92b3) (w 0x23924aec93f0899 0x7243b848e58aea 0x184c2eb495f839a 0x1c0439783b70a7e))))) (q (q (q (q (w 0xbc400b46138d8e 0xf9445449618406 0x1d443584963912a 0x259619f831c8d63) (w 0xaee15d857b0ba5 0x15ee1ff8407098d 0x259e2e889410e29 0xf324b4c9110ba5)) (q (w 0x25ae1ff83ef08a2 0x6c24b6c94d035d 0xbca4b7c1c70206 0xa5c3224971860e) (w 0x126c49f4973852a 0x25d62768628927f 0x6c24bbc5ff0bed 0x210a4bcc3b511da))) (q (q (w 0x163c311497b872e 0x25fe3f9801692fb 0x1c1a4c0c35302b1 0x261636689838e12) (w 0x1cd437549878a7a 0x262e38486ec9313 0x198435d498d8d56 0x2646493853c931f)) (q (w 0x60c3fbc7f7002d 0xed24c9c84b0302 0x1fac00b4995930e 0x1fee3fd80168fd7) (w 0xf323f3c7e7002d 0x265e294852508aa 0x113c1e649998a8e 0x267627b84f11337)))) (q (q (q (w 0x14941e6499f9332 0x138448c49a18a52 0x268e4cf88869233 0xaa4354c6630d51) (w 0xcd419049a58d96 0x6240088186934f 0x6263ab86b8830f 0x1b1a4d4c90d0c31)) (q (w 0x26b619089ab8312 0x1a2419086650d7d 0x26c63a486f4935f 0x26d625a89b38d0a) (w 0x1d144dbc7570de5 0x1a0e4a086829373 0x190a4ddc98f0d09 0xf3430789bd8862))) (q (q (w 0x175c3338738937f 0x270e35382a89383 0x1ab23f1c7e3002d 0x26c437446678cce) (w 0x228a4e2c441096a 0x271e42f8831067e 0x20d441884cf1081 0x272e4db87009393)) (q (w 0x22f24e6c6650d11 0x273e41a8863067e 0x1a2415486650d55 0xb8c32c86b28ccb) (w 0x1fcc10b46598d26 0x1fce36983c48d13 0x197e104865f0d2d 0x1c0234bc5ff0c4d)))))) (q (q (q (q (q (w 0xed24e8c2a91236 0x27c40a49d3930a 0x17fc2fa409f8142 0x275e2a685b093ab) (w 0x1b9a4ecc9a50769 0x277638089db8eae 0x20f44efc4671341 0x278e2ff862293c3)) (q (w 0x15ba4f2c9890d0d 0x1bda4f3c22b0b0e 0x23cc35d49e9927a 0x26d40d846bb8552) (w 0x214c31b88aa91e7 0x1d2437449eb92b2 0x1f344e287ca93db 0x27be2ba8564938b))) (q (q (w 0x22124f8c9090361 0x1bd437584b50882 0x1a1434386610cc6 0x5a330c9c50362) (w 0x1fbc00b46f58fbe 0xaa44a681b08fdf 0x138424284c4938b 0x8f60ff823c890b)) (q (w 0x16662ef84090b31 0x154a4f9c6630e65 0x209a4fac0670b66 0x16ca4fbc817099e) (w 0x186a4fcc295053a 0xd824fdc5d11222 0xeda1b0c3630426 0x8541af4363857a)))) (q (q (q (w 0x94c11d49fd8422 0x27fe11088a88477 0x1d443274a019066 0x824004868d1407) (w 0x281e2b98616940b 0xed2504c4db0c31 0x22505c2a70d4a 0xfc2327c6510c9e)) (q (w 0x23f430d465187fe 0x19442264a0d8642 0x283e1c083b28ca3 0x284619e833f0f39) (w 0x284e406833f1021 0x186250ac4570799 0xd0c5044a178686 0x286611085669413))) (q (q (w 0x1af22a8c2050aa1 0x18c2db4a1b8cc6 0x26ac4b24a1d80c2 0xcfc1db4a1f876e) (w 0x288e2ba861a9443 0x1b9a512c5bd0b61 0x198c36549419282 0x289e1db86638e66)) (q (w 0x17ec514c3810c8d 0x28b62de86429457 0xc7a517c33f0f8d 0x28ce1d98a319356) (w 0x192238cca1b0e31 0x17ec30c4a1b8952 0x1b8e3a886e2946b 0x1dda51bc6090c8d))))) (q (q (q (q (w 0xafc51cc823057a 0x237c51c4a3b8542 0x28f64db872e9473 0xf3251fc34310dd) (w 0x132426283db09ba 0x131420083ee9483 0xf6c2634a438992 0x1c5a523c4e3148b)) (q (w 0xf942264a498e92 0xd401c84c89497 0x293e25183cc949b 0x10bc528c57b098a) (w 0x24fe49f84c694a7 0xf3252ac4a50799 0x132252bc4dd09c6 0x13d41e64a5987ce))) (q (q (w 0x297620083cc94b7 0xf321b2c21106c9 0x135430c4a5f893a 0xb7410882da94c3) (w 0xb760da854685b7 0xd72531c1890e5d 0x9842cb4a65860e 0x266a533c6230c4e)) (q (w 0x2704356445588aa 0x1e063c080168d5b 0x175a4cdc98f063d 0x280c36949c18e62) (w 0x5a501c3c50012 0x119c1e6420b8416 0x29ae20483cc94d3 0x151a536c5490be9)))) (q (q (q (w 0x12943214a6f880e 0x203419e878294e3 0x274e4e9853a94e7 0x239453ac7090e6d) (w 0x24644ab46ed8dda 0x29de25485f292af 0x29e62ca84e90c45 0x29ee24e83cd0916)) (q (w 0x29f631182610c4d 0x29fe26484010989 0x2034540c07f0ec5 0x145c2fd86469507) (w 0x196632c8208950b 0x1912543c2ff0bca 0x26cc2594a8986ee 0x249c29d4a8b835a))) (q (q (w 0x6b2547c1ad151b 0x10645014a91820a 0x15342f94a93882a 0xc7c4dd81b0952b) (w 0xc3c14e8216952f 0x2a663138a7d0c86 0x2a6e18685ef0c1d 0x11ca4d4c9a90765)) (q (w 0xf2c1e4854703de 0x15cc2fd8614953b 0x14fa54fc56b0be6 0x2a8e25a8aa19396) (w 0x280e23f84791405 0x13de27b84f10799 0x29a252dc4ef14b5 0x249c29f4a6988c2))))))) (q (q (q (q (q (q (w 0x6b2552c1af124f 0x247c30d4aa782d6 0x132248fc57509b6 0x170c2d74aa987ca) (w 0x29d43834aab883a 0x2ab631b880e94eb 0x10f2557c1cd1021 0x2042558c53f13ba)) (q (w 0x144425b4ab383be 0x1cd434386f70366 0x26ec18f4ab58dd6 0x204255cc1ad156f) (w 0x170410b4abb83ae 0x29f45338307157b 0x16f44114abf8c4e 0x6b428884b29583))) (q (q (w 0x1d5c34586f31587 0x1a2e38587010da2 0x2b1e29f8ac5822a 0x6b2564c9270359) (w 0x2b2e08a89b5936a 0x8f2566c2ed1559 0x152c2b04acf84a2 0x18142f94ad18e22)) (q (w 0x1e8a56ac5a715a7 0x191c56bc51d072e 0x2b6e0ee881095b3 0x14ea56cc51715b1) (w 0x2abc3e04ac5958a 0x1b6636c83c4955f 0x50c0dc815d0f05 0x2b761cf8aac8287)))) (q (q (q (w 0x299a56fc12b0f05 0x2af61748a7d157a 0x25c43134ae18fbe 0x17dc26280e7157a) (w 0x186a55ec60109be 0x208c2ba8561126a 0x24cc35c4ae3903e 0xf3c2de8ae28d73)) (q (w 0x1132499c3430992 0x5c09b8ae58142 0x1e0c49980e7097a 0x20343ef84cb09c2) (w 0x18142f985490bee 0x24ce39785d0897b 0x15d44b3c9670ac1 0x207c2dc882315cf))) (q (q (w 0x12f426083cf0b7a 0x209c30285f30a92 0x206456e87df157a 0x2af6509831e897b) (w 0x2ab40e38ad91589 0xe8c5564ac58f82 0x13cc3c18ac515bb 0x188a562c6010996)) (q (w 0x2b145338ae98bb2 0x2b164068601102e 0x2bae277845b14cd 0x11d42ec83250c49) (w 0x2b141778017012a 0x18042fb8aeb1036 0xfc422683cb0fbe 0x1cd435e831e958b))))) (q (q (q (q (w 0x5643998115066a 0x30405f85d10f82 0x208c23a8575013a 0x14d42dc85bd103e) (w 0x27c09f40bf85be 0x27e3ef80e7002e 0x2b1a060c9611559 0x30404a87610396)) (q (w 0xd8413240c18f82 0x176c05f8217008e 0x38417585c10bb2 0x28404e801708ea) (w 0x203411f809f0182 0x209c40b843b0fbe 0x17dc56689f70a6a 0xfc422686050796))) (q (q (w 0x45455e4047958a 0x205c56e880d0f82 0x18142fb8acd05be 0x174439987350d7a) (w 0x206c22d88230aea 0x12f45628827008e 0x11e40c881f0b72 0x2b0404ec57513f5)) (q (w 0x1e0c2dc880d0686 0x137c2fb8827159a 0x130426584a509c2 0x132c533409f903e) (w 0x4240ee8aa2817f 0x13cc5708aac8183 0x20341e880c10f06 0x204405f881f0c02)))) (q (q (q (w 0x2fe56685bd0c02 0x2fc40d84ef157d 0x2fe3ef86010bee 0x2b0225ec7090df1) (w 0x16e41e886f995ce 0x17cc2a486f893f7 0x1be62dc83d10c0a 0x209a55ec27912c1)) (q (w 0x27c40b80bf0df2 0x2064023881507de 0x1742023cad5103e 0x15d4492809f9222) (w 0x1b0205fc81f1046 0xdc26246c18da2 0x4d426446f98982 0x2b9c1a183cf101a))) (q (q (w 0x137c3c18827013a 0x27637c84cb09c2 0x13cc40880c10f05 0x209a060c5bd14ce) (w 0x11341e780c115ce 0xf2c2dc84750136 0x206c2de8823103e 0x27ec06088269223)) (q (w 0x2034488881507a2 0x17dc566881b103e 0x17cc2a4809d102e 0x11c2de88230c0a) (w 0x2ab2060c5b9103e 0x2684323891186ea 0x132c53389f693f7 0x17dc4fd881b0182)))))) (q (q (q (q (q (w 0x18142f98549013a 0x16e402385bd1046 0x11e56a8819103e 0x2762e88a750a71) (w 0x2b4a060c6c10645 0x1302023c0470a9a 0xf3255fc6f907de 0x11e0238ac18b86)) (q (w 0x299a562c4e514cd 0x170c1e6849b093e 0x28f42584ac7808e 0x2b561e88acd8ba2) (w 0x14fc19a80ff0285 0x1bdc382861b0966 0x174439987350e96 0x128424d881713ee))) (q (q (w 0x15d42e183cd0906 0x16e44118ac7104e 0x206c40f804708ee 0x4540d641438b7a) (w 0x296c24f8ae895c3 0x11c56385bf079a 0x1d443694ac78286 0xed2369c3c50e1a)) (q (w 0x6e41c0881111be 0x1b2c22e89990c8e 0x15d42e887330e6a 0x1b4a575c5b91046) (w 0x12c420a854b09a6 0x20541e8843d12ce 0x1d5c37b86e715d6 0x1744399872f0e6a)))) (q (q (q (w 0x127c24e8819102e 0xf3424884830936 0x204c41185750b86 0x16742f0881d0fba) (w 0x50c02384770b72 0x16f440f8ac7104e 0x2b1e2ba85608287 0x162c2b682530c51)) (q (w 0x2bb619285f495d7 0x162c577c22f0ad9 0x180c17285f495e3 0x127454c864695e7) (w 0x170c2ff83cd0936 0xbca54cc7df008e 0xfb257ac22f157a 0x15b401c8017083e))) (q (q (w 0xa5c2cd85b70ad6 0xfa411c4af78422 0x85c2b5856d05ca 0xfa457a4af98b36) (w 0x84c2a6856b0ada 0x1d5c380853895eb 0xf3c2588afb8de6 0x2be457a82570ae2)) (q (w 0x2bf62a685b70fbe 0x15ac2b6803907d9 0x2c0604e857315ff 0x5c11883e90ae1) (w 0x2be457e8b03883e 0x208c23b85b91602 0x127c2fa89f7102e 0x2b04243848315ee))))) (q (q (q (q (w 0x50c2a68a99008e 0x6e429f4afd8fbe 0x1743ab819f0e02 0x12c400b86f300ca) (w 0x95c2b883cf07d2 0x2c0c2a685b715ea 0x12c257ac54d15f2 0x1ccc1e787350dee)) (q (w 0x166c12b85d10ae2 0x1e8c57a8aff0ae6 0x17d457b8afd0a3a 0x127c24e881713ee) (w 0x2b0424384830942 0x11c23b85b90fbe 0x2a6441181430a9a 0x15ac49885708e67))) (q (q (w 0x1cce39988188fbf 0x2b0424f89fb0be9 0x1534399881b008e 0x188a023c8190286) (w 0x16f402341438b06 0x1cce2ff8642808f 0x2b42498c9f90739 0x280c32d85770dfe)) (q (w 0x106423f801f0012 0x10f422084b1096a 0x1d5c38d86e70de6 0x14e438387010e12) (w 0x95c2cb49fb87a2 0x2a6657d84b49407 0x1304264812b0a09 0xf1636b83c495a3)))) (q (q (q (w 0x1b5e29c85090879 0x1d5c3a487010dd2 0x270238ac7150e2e 0x248c4084af58516) (w 0xa2c2dd4af78e02 0x175c26c84d70b77 0x204c3978af70ba2 0x1e0a57bc575103a)) (q (w 0x132c26d84c5023e 0x19241bb8aac95f3 0x10a421785b315f7 0x14f257ec3cd008e) (w 0x204580c43f13ba 0x142421f4b038396 0x2a4a583c53d160b 0x15e4012847f08f2))) (q (q (w 0x15842b3843d0962 0x1d5c38d86e70de6 0x2a6438387010e12 0x6ba373c3d10a72) (w 0x110437587350d0e 0x2bf440c46eb8102 0x1c1e48886448de7 0x1bca384c115063d)) (q (w 0x3e425646f38c0a 0x17dc02387068eaf 0x1082379c8190de6 0x1c1e2d885af00d2) (w 0x244640f8ac71045 0x2044509834d15bd 0x186c48683b29527 0x1c5e4f6871695bf)))))))) (q (q (q (q (q (q (q (w 0x190a4f6c911087a 0x2c263028afd8a4a 0x190a585c5730bbd 0xf4421e4b0d9342) (w 0x2c461f284c0961f 0x12c2589c46311c9 0x2040d74b159372 0x2c661e78440962f)) (q (w 0x153a58dc33d076d 0x7fc11c454f840a 0x8fe0ff823e8473 0xbd22a9c2050aa5) (w 0x80413d42f58406 0x9fe100827e84f7 0xbca13ec20104f9 0x80c4b842f38406))) (q (q (w 0x8ee0ff823a92e3 0x17f22bec5570af9 0xee41ec45fd8ab6 0x106e1dd841a87b3) (w 0x15fa134c1f904d1 0x155c2c0457f8aae 0xb8e0fd82e28b03 0x1202112c1f70449)) (q (w 0x7dc1134481877a 0xf5e1dc83d6844f 0x152a1eac3b907a9 0x47c242454b83fa) (w 0x2a161c08a84890b 0x2a1a54ec5271539 0x8144fa4a878ab6 0x1b9e26786e693eb)))) (q (q (q (w 0x2232dc65b0011 0x194c004465d8cba 0x195632a80088ca7 0x822004c6570011) (w 0x1a3c10446578d1a 0x1a3e34882088d1b 0x822348c6930411 0x1d5431c42098d2a)) (q (w 0x19f63a4867c8c73 0x19d2338c7350ce1 0x1b4433f46758da2 0x1a4e3a8870c8cff) (w 0x1a7234ac7510db5 0x1d4c34f469d8ea2 0x194e3a986528d3f 0x1c3a346c7530d19))) (q (q (w 0x1d0c39046d18e86 0x19563a186548db7 0x22347c7430d1d 0x1cb434840098e5a) (w 0x19b637f866c8d23 0x1b7a33cc6ff0cf1 0x1bfc32d46df8dfe 0xf1637f83c48cb7)) (q (w 0x1ada34dc6c50d35 0x1b1432e46b78d8a 0x7fe0ff80168cbb 0x5a107c20f002d) (w 0x80400b4205840a 0x80e10180168403 0x5a106c20d002d 0x1ff400b46c58f7e))))) (q (q (q (q (w 0x1c3640480168dff 0x5a387c805002d 0x200400b47218f42 0x5e3af80168e5b) (w 0x85a007c00f042d 0x5410b40138026 0x15541df854a802b 0x152e24f8a9a842f)) (q (w 0x27d239ac1fb150d 0x127c586406580ca 0x1d0e3798047079a 0x19223a4c0471619) (w 0x10ac57d475186ee 0x1d242f585af0b62 0x1d0e3798743008e 0x1d2626984cd0789))) (q (q (w 0x24923a1c7431031 0xca44b84753962a 0x208431988188653 0x80a3a1c7430eab) (w 0xed23afc013001e 0x198c2ea47a18d9e 0x1ad23fec3b50f7f 0x26e425948018cb6)) (q (w 0x5b457048058c32 0x27d624e8a769013 0x29de2fa849f0bf1 0x1732543c6331041) (w 0x2bf454dc647053a 0x2c561e787de95f7 0x175258ec6010285 0x3bc2454b1f93e6)))) (q (q (q (w 0x2c8e030827c9643 0x2c961db890d0c35 0x4c00a800f0de9 0x29b616f8a6c964f) (w 0x26a2594c3eb0de9 0x13bc58e4b2b8702 0x20160848804963b 0x2cb6412862f1031)) (q (w 0x23b41d94b2f8e86 0x17444a0843c9663 0x2cce4f988e49283 0x191a59ac1ad0f81) (w 0x3fc2634b37872e 0x2cee2dc86489673 0x201259ec5b90ba1 0x16f438348058686))) (q (q (w 0xecc5158618967f 0x1b3c5a1c7451683 0x15f25a2c6fb136e 0x190a38fc68d0e3e) (w 0x2d1e3048a9b9536 0x2d261db86630bad 0x183a5a5c3150c91 0xcc2644b4d862a)) (q (w 0x190c5a68648969f 0x2d460eb89d2969b 0x2d4e2f5842f1459 0x2d5628b8ad70c91) (w 0x153413c8b290fbd 0x1bcc244804713ae 0x1c1c21485ae9653 0xf625acc04716af)))))) (q (q (q (q (q (w 0xecc4084b5b8046 0x2d7e09284c496bb 0x2d8629785310799 0x120c3ab4b638c92) (w 0x128c53847578c0a 0x2d960ee83b294e3 0x131c26080e90919 0xf842c2856a96cf)) (q (w 0x2dae1f0856a96d3 0x2da25b6c3c70e0d 0x10242ef4b6f8a9a 0x2dce09284c696e3) (w 0x2d6e21f8b5b0879 0x10f25bac54d0b5d 0x1c1c20983c7162a 0x2c5621d854d0b5e))) (q (q (w 0x2dde30d83030bf9 0x2de630284830be5 0x17d25bbcb770c29 0x7c32e4b7b8c0e) (w 0x2df6220843d00aa 0x12d406b84810de2 0x15420d40d78962 0x2cd202ac441087a)) (q (w 0x16ea240c0ff024a 0x15d42e885d7084e 0x1bc632f87248b77 0xecc59ac9850a75) (w 0x1545be86e496ff 0x2df6209843e8dcb 0x245a56dcadb0f05 0x12c42e883cf0ae6)))) (q (q (q (w 0x1c0438289b713e6 0xf3c23b8a9e9703 0x1c0c25a84b31216 0x7344918b45022a) (w 0xe8c4088a130f82 0x2a7e2a6839f101a 0x2e0e2b884030ad9 0x2e1614b806904f9)) (q (w 0x207a5c3c38716a1 0x2a7c2a48b898dce 0x20742de8b550e0e 0x206421d87dd1026) (w 0x24745bb4b8b878e 0x18bc28384790a72 0x192c56b853888f3 0x26c42fd85b90e06))) (q (q (w 0x11e4258875315aa 0x158410b86930e76 0x207c1e885750e2a 0x1bcc5c58823153e) (w 0x18bc4128637101e 0x11e640c86331042 0x26c44c487030dad 0x203a325c4b10dee)) (q (w 0x18bc4128637153e 0x206441386331042 0x207a36bc81713ee 0x11dc32586d707a2) (w 0x27dc40b882708f2 0x2db45ac44799032 0x1b5e2de8a2d0bd6 0x1c1c2a4854d1711))))) (q (q (q (q (w 0x1f74409881d0b7a 0x17ca38ac8190876 0x1d4e2a68b150c76 0x207c4fd8415161d) (w 0x14e438089db0ea6 0x1bcc1e387151046 0x209c3ee8813103a 0x18bc41289f7102e)) (q (w 0x145c40c86331042 0x10ac383471588f2 0x192a3a9c54d16ea 0x16f43a9881f07a2) (w 0x208431788250876 0x2e024fdc8190c66 0xf4440f87530b72 0x27ec41185390c96))) (q (q (w 0x205c21d871508ee 0x2084317882513ee 0x11e428b88190c66 0x1c561f584c688f3) (w 0xf324fdc30905e9 0x130254fc95707c6 0xf0c5bb4ad587fe 0x197c395874111ba)) (q (w 0x186c14582490606 0x27cc48585d7124a 0x14e404e87050e06 0x26440d6428b8aea) (w 0x1cae2038ad48607 0x24964068343063d 0x2742d0859f13d9 0x15d43ee881d0516)))) (q (q (q (w 0x2dda04ec823103e 0xf14398873f1216 0xa2c28d85190b76 0x1054369459f8aea) (w 0x15d45738941042e 0x250648783b28da7 0x1e8c4088a130382 0x19242fd8381072e)) (q (w 0x1cac37949ed8c86 0xa2a56bc8251042 0x18bc3ee881d16aa 0x2b9e31b880f0c66) (w 0x49409589ed0f81 0x23745248af4961f 0xf3c36988dd9222 0x1ca410b8b0f098e))) (q (q (w 0x136c1e287830e22 0x2b9c26584d909ae 0xf3440f84250aea 0x204c40e8b29008e) (w 0x2b5c36b88230906 0x18cc410882708f2 0x18dc407862f104a 0x17d2488c43b1032)) (q (w 0x2c9c573c60705d2 0x245c383858d0b8a 0x2bd61e3854d07c2 0xecc30b8a850a79) (w 0x1b3c4088a93039a 0x242c39b89830e72 0x14dc2404a858e62 0xe5c0d145378a1a))))))) (q (q (q (q (q (q (w 0x1e8c3b0818300de 0x14f40dc8abb0396 0x1cdc4a289830a6e 0x203c2dc85d10e72) (w 0x27b409287c10c6e 0x49409586f50f82 0x18dc40784c712ae 0x206431788250912)) (q (w 0x14de26d87830996 0x16e432185eb0e0d 0x135c29b83cf0da6 0x2bd440f85750b3e) (w 0x208c48883c707e6 0x204c40e8ad70dae 0x11e4413843b0fba 0x18bc4128637101e))) (q (q (w 0x14de40c86331042 0x2d642418b530799 0x17ac322459f8de6 0x14cc38383970daf) (w 0x167c1e383c90e56 0x23ac240459f8b7a 0x1f0457b816d0382 0x1e8c2638783024a)) (q (w 0x109429884cb09b6 0x120c40f83cd0516 0x1f7440e86f31652 0x145c4128821104e) (w 0x2a1459e44819046 0x60c1bf85f10e0e 0x255c3e086f504f2 0x131c3c18489024a)))) (q (q (q (w 0xa2c26584db0982 0x14cc40f83970aea 0x12041e383c915ea 0x206441387dd103a) (w 0x20842cf88230a2e 0x2372145c535104a 0xf143888729042e 0x136426b84250da6)) (q (w 0x207c04e83cd0aea 0x20743798b290906 0x18dc40788271026 0x18bc41286331042) (w 0x17b438344259046 0x9e40c1837f0c8a 0x122457c4481872e 0x1b4c2dc84810dea))) (q (q (w 0x14cc40f809d09ae 0xf241f98af507c6 0xa2c1e78425078e 0x204c40e859f1046) (w 0x203c29a88270876 0x209431988210c6e 0x145c23c88190c5e 0x1b1c1db409d8a6e)) (q (w 0x109636b87068517 0x2d9a23cc3d10961 0x1d0a240c3c907c2 0x27440d8b2d08ce) (w 0x167e1cf8a128a6f 0x74c39c86cf076e 0x1d8440888e511be 0x11a41ff8917103e))))) (q (q (q (q (w 0x29bc29687a30812 0x892369c8230e86 0x1a6c1638109020e 0x1c4c1db84b50aca) (w 0x85c36789b711d2 0x186c571874f0e8a 0x207c2ba81cf069a 0x1b4c41041079046)) (q (w 0x209c31b8633101e 0x27440d8b2d1032 0x135408342258a6e 0x1a6e1ca8b26820f) (w 0x2042369ca2b0765 0x79c3d18783020e 0x1bb4220410783c6 0xf4408387c10102))) (q (q (w 0x209c2ce8917103e 0x14dc41182250bc2 0x11a43b083ff0812 0x27440d8b2d0e86) (w 0x41e40c86331042 0x2040d88b330d0d 0x245c40f8add0f82 0x18cc3b080ff1042)) (q (w 0x102423483ff0af6 0x209c08388171032 0x2cb404e881b0e86 0x14dc41182250372) (w 0x41e32f8740813b 0x1fca112c1310e29 0x131a02ac0550dc6 0xe411c453787c6)))) (q (q (q (w 0x1bb62e386428daf 0x1b5e2b686d70ad5 0xf3237ac5bf0b5d 0x15aa26fc4e909be) (w 0x16245b547298b12 0x15ac2008afe8fbb 0x13ec27983cc91bb 0x128c21788e09223)) (q (w 0x284e1878b2693db 0x28ae2e283950c91 0x2a1630583910c8d 0x208a549c699044d) (w 0x2aee2b9858f0ba2 0x189a56bc5730ac9 0xe6c3244add86a2 0xd543144ae38b8a))) (q (q (w 0x177c12c862895eb 0x58257bc5bd0b22 0xf245974af98086 0x2c56084880c961f) (w 0x2ca61cc839b164d 0x145c28e8ae30f45 0x237425c86f295c7 0x237648b854d0802)) (q (w 0x1b5a56ec60315b9 0x1d4c3994b2f95d6 0x1e8a599c589008e 0x145c28e86471652) (w 0x2d4e4c2853e9653 0x14f25acc29d0c8d 0x40c0d64b6b94ea 0x180c17485f69703)))))) (q (q (q (q (q (w 0xecc1cf8a729713 0x1b3c31b880f1022 0x1e8c0e8853b0e16 0x206428b85310702) (w 0x170c3c187330c8a 0x132c40d84df09da 0x29ce596809d0bfe 0x1bdc2a4893d0ac1)) (q (w 0xf4407784b10bea 0x207c23b849b0916 0x15cc2068b330de6 0x205c2ff84cb0876) (w 0x1e0c1768b149717 0x11dc37985f709f6 0x192c40785071532 0x207c1e884cb0c6e))) (q (q (w 0x206c21d8b8b11ba 0x205c596809d0bfe 0x2064543881914e6 0x2c9c1ac8ada8c97) (w 0x29ce03880c891bb 0x1ccc32283970a65 0x23745b54a998bfe 0x2a642dc85c50ba2)) (q (w 0x2ccc53383c70792 0x18cc31b8821101e 0x189c53e881b1032 0x173c2ff86230ae6) (w 0x274596864b0876 0x2b6e2e4864491bb 0x16f4322830f0d35 0x18cc31b8821101e)))) (q (q (q (w 0x17fc3138a7d1032 0x1a6e04e8b2d0c96 0x20861e685c70e65 0x1a6e46e869b1045) (w 0x1ccc323829d1425 0x29f4313869b0a2e 0x274596864b0bfe 0x17cc59085f48c97)) (q (w 0x1f762a687dc8d37 0x188a46ec6930cad 0x13d4509c5ff0812 0x192c04e8b2d0e86) (w 0x13d612e8596813b 0x9ea325c41d0799 0x18245334743852e 0x2d1c1e64b158792))) (q (q (w 0x2cce53a85d49643 0x2d1e1e685c31699 0x14ea37ac41d0de9 0xf24299491d923a) (w 0xb0c163865e969b 0x2e3608a81b09717 0x2dd25c7c3db0de5 0x2de402383cd083a)) (q (w 0x188a3eec54d0fba 0x16e402384e91576 0x10742448a7a9577 0xdd42d98b270bee) (w 0x19145448391072a 0x203c55d85ff0e66 0x20542ff88190c6e 0x7345614a7b813a))))) (q (q (q (q (w 0x204440687c1022a 0x18dc407839f0746 0x2aee40b88191513 0x25144db89f314f6) (w 0x14e438587010e0a 0x206c59688270eaa 0x2abe1d18aae94f7 0x1f7a561c42b149d)) (q (w 0xf942a689170812 0x18445c8c755164f 0x27440a8b2d14f6 0x25144db8a889727) (w 0x14e440b870b0e02 0x2a2640d8b931032 0x18dc30d859f101d 0x2ab22cfc7031216))) (q (q (w 0x167c29d8aad955e 0x2064411881f0aea 0x167e40d8a7b1512 0x29ee244812f0989) (w 0x1302544c6010be5 0x12743994aaf971e 0x1f7454a80470d36 0x2e3e2ff85890a9a)) (q (w 0x20545c7840914cd 0x2cb42ff8623013a 0x1d54413859f0996 0x18445c889f6971f) (w 0x2daa5c8c09d102a 0x250c3b088e503be 0x205455784831022 0x9c1ea4811813a)))) (q (q (q (w 0x20443aa40278ac6 0x18444fb8b91103e 0x208c2cf84cb171e 0x28522cfcb2d1036) (w 0x364327475588a2 0x29c41e648118cae 0x1c2a472c5bd080e 0xcd45ae4a15920a)) (q (w 0x17641c086cf0c4a 0x1ccc323870b1566 0x117c4f685390ec2 0x27440a85ff0996) (w 0x28b424e86f2955f 0x2d742a789f496bb 0x114457483cd0e66 0x17fc311858f0286))) (q (q (w 0x2cb440d8827155e 0x2abe04e88150b3e 0x1bce1e684830de5 0x2d761e383cb09f9) (w 0x2e3e58884830ea9 0x1e0a5c8c30905e5 0x246407f832f124a 0x153c16f8b111552)) (q (w 0x120c5bc86c10bee 0xf34379870b0c0a 0x27440a84510a7a 0x1c2c4a28aba8de7) (w 0x27dc29d8701136e 0x1d82379c6110de6 0x20543798ab308be 0x167c5578457013a))))))))) (q (q (q (q (q (q (q (q (w 0x2cb440d809d102a 0x1bce2158a5e8b3f 0x15ba3b0c4cf0a7d 0x1232492c23707d2) (w 0x3a45884a5f8936 0x9ea557c3e5098e 0x2d542d785b1083e 0x16ea559c5bd15c6)) (q (w 0x10343ef4abb89b2 0xd6c3144ae38ad6 0xf743944b938b16 0x2e5621883cc8e53) (w 0x2c9a013c0270ac1 0x45454545618fba 0xe7c1d1880d0f82 0x141c2868637101e))) (q (q (w 0x1ccc39480468f83 0x1f0440b47298a9a 0x20542a68ab30ac2 0x206c40c859f013a) (w 0x2fc41347c1965a 0x17ec2ff85b90b7a 0x18dc4078ad916aa 0x1f04596859f1036)) (q (w 0x2fe40c8a871032 0x2a1c394856113ed 0x167c28b8b2d017e 0x206404e88151036) (w 0x17fc53e8b288ac3 0x27dc5c785608e53 0x2cb440c84cb0e52 0x205440d80bf0b3e)))) (q (q (q (w 0x23a40134561813a 0x133c55d82170e5e 0x208c319857509b2 0x207c59685e1013a) (w 0x13643f986950d26 0x146c28c881d1026 0x1d5c3aa859f1036 0x27dc26d85610f06)) (q (w 0x27440a8729104e 0x14743d18b2d0a2e 0x132c40d859f1032 0x29d42eb4027817e) (w 0x2dca2b0c53f017f 0x11f4258459f9232 0x206c556802688fb 0x122426040279032))) (q (q (w 0x26845a3469387b6 0x205458784548e53 0x189a013c027013a 0x40c54b409d8c16) (w 0x1e8e30386448f07 0x14fa3e0c6c10641 0x15343ef47dd9666 0x203e4e786168fbf)) (q (w 0x206e01a80e903fd 0x9a240ec3e7098d 0x20ca40fc6570d3a 0x131a413c8290c6e) (w 0xd3442049f789ce 0x276c58c84c6950f 0x2ace2a685b6955b 0x131c55dc49b12b9))))) (q (q (q (q (w 0x20ca56cca5907ce 0x2dfa587c83b0c66 0xa9a58cc4db069a 0x5d432e4b278d4a) (w 0x7344154b2982e2 0x14ac29383cc965b 0xad415c82089667 0x5400987e2968f)) (q (w 0x2dce292864896ab 0x17ca5aac00f16a9 0x15345bfc4a50936 0x2e5e051844c971f) (w 0x191a5ccc49b0915 0x272c4914b9b8612 0x23ce08288f2973b 0x17f2115c22b0ad9))) (q (q (w 0x277421f4107820e 0x14041e4850293bb 0xe5c0c081a08a03 0xafc2ba8b248a07) (w 0x186c49a8564964b 0xa6414d8648926b 0x2e860b681ae973f 0x1cfe17f873f0bf9)) (q (w 0x131a5d1c30d05e9 0x283240dc4c11036 0x15ac2b885730432 0x1c6638c8566974b) (w 0x11c2356c6ad0551 0x26b41db44718852 0x297e52f84c6935b 0x80a5d3c1310ff5)))) (q (q (q (w 0xc341794ba981ce 0x2eb62fc85f31757 0x26b25d7c2851409 0x95c11c49ad867a) (w 0x1e425d8c56b0ae2 0x126c2634bb383ba 0x2ec25dac3e714b2 0x1d0c2d74bb787c2)) (q (w 0x10342b747438b6e 0x1e3c09687809773 0x2eee1f285708f03 0x2ec25dec3e10799) (w 0x10d42994bbf87ca 0x1d925e0c6470c8a 0x1a7432b4bc38582 0x2c6e15f8b1a978b))) (q (q (w 0xf94525893f1551 0x126c25c895c927f 0x1a9635282a4978f 0x15561df85551409) (w 0x131a5e4c9630add 0xc725e5c40d0806 0xaa25e6c6c70312 0xcc2b84bcf8106)) (q (w 0xf842634bd18062 0x2c008813a97a7 0x2f5e11088b497ab 0x2cbc12984a50c49) (w 0x11525ecc56d0dae 0xf745dc4bdb8a4e 0x2f7626f869a9773 0xc242da837905e5)))))) (q (q (q (q (q (w 0x170c32186450856 0x17d42f980ef17ba 0x19122dacb7f0bfe 0xc1c3af85c5072a) (w 0x16d43138a7d12e2 0x17fc2fa85f301de 0x16c421685b68b6b 0x1d9437587c4885b)) (q (w 0x2343ae4bdd908e 0x1fc3b54bdf8106 0x11025efcbdf0f96 0x2f5c41a4be187a2) (w 0x27764ee853e97af 0x23ca5f1c2bf13e1 0x4542594be587a2 0xafc11089ac97cf))) (q (q (w 0x1f1c0e5876697d3 0x40c4f84beb90c6 0x2fbe08a8a9697db 0x1f1a5f8c1d70f3d) (w 0x1c325f9c85d011a 0x1f9a386c013001e 0x1c025fac013001e 0x545fa4aad955a)) (q (w 0x3c00986c497eb 0x543f54bf7802a 0x18625fcc00f0026 0xc9c1af4bfb923a) (w 0xfb25fec253060e 0x15342b84bff9706 0x219c1e8885e9803 0x30162a6856c9807)))) (q (q (q (w 0x183a603c49d0915 0x2d64321460f9436 0x2d662e285b09437 0x136c3c84c0984da) (w 0x76c48f4c0b9162 0x213428e87a6981b 0x30462de85de981f 0x69a20bc417087d)) (q (w 0x290a609c52b0866 0x17fc3224c158912 0x30661e8882e982f 0x1de064843300ed) (w 0x191432384350b99 0x136c0ed87dc9837 0x131437c81368fbb 0x118c23483cc983b))) (q (q (w 0x10242ec846e983f 0x2684299446f8862 0x30862548b61085e 0x1894313840d1405) (w 0xfec00e803c9407 0xfee12c85de803b 0xafc611c5750ba5 0x164c1ff856a984b)) (q (w 0x309e2f685508ad7 0x30a63ec862f0f9d 0x28b2615ca770799 0x19225a5c5bd1696) (w 0x177a610c6451842 0x18cc3ea4c2d8b06 0x182c1c88644985f 0x30be61787ce9863))))) (q (q (q (q (w 0x1f62619cc310b7a 0x29f43ea85ff0c5a 0x30de4f68c3595ee 0x1f3a61cc62d0fa9) (w 0x1b344c1853b0a3a 0x1dfc3cf81dd0766 0xd6c1c083970f8e 0x16443128647066a)) (q (w 0x16f461c4c3b8996 0x260c29f4c398fb2 0xed415985de987b 0xe041cb879f03ae) (w 0x2fc45a94c3f8c92 0x30e43248c3f072e 0x30dc61d85ff0996 0x296a5f8c7c70b22))) (q (q (w 0x30d45f887d108c2 0x19125f8cc3317ee 0x2fc44974c338b7a 0x30d623583cc97e3) (w 0x12345b3800d07dd 0x30de1cc8646891b 0x2bb62a68aed0b69 0x1884130840d0b35)) (q (w 0x103420089168c43 0x10742e18b749873 0x16dc55e892c9877 0x121c3e786c5083e) (w 0x1b5a496c54d14ee 0x9b6108826d0b36 0x30ec1e6892d15a5 0x24b62a683e907ba)))) (q (q (q (w 0x24bc1bc87530c91 0x122a1bcc5ab125a 0x1b1255ec3ed001a 0x2af2569c3eb0912) (w 0x17e453b8ad316da 0x15342d5806906f2 0x26341544379925a 0x2c5bc83ec957b)) (q (w 0x10b41ff83cd0842 0xde6496854d06f2 0x2dd4560854d16f1 0x13545664ad386f2) (w 0x11dc250815f0efe 0x1f5c2cd85f304c2 0x2b045c785bd0c0a 0xfb42b9802d006e))) (q (q (w 0x153456987cd15fe 0x16e43ed892d079e 0x2dea1bcc37916ea 0xffc1bc43ed85ca) (w 0x201626a880486f3 0x2fdc2e2897313ad 0x16d42fa82e515e2 0xb961bc854d0bfe)) (q (w 0x9cc5d883ed17ed 0x15c412b800b04ee 0x9ce17289170a9a 0xba4362823504f5) (w 0x181c2f985f501de 0xb942a68571042a 0x145c324423584e6 0x2fdc138892e84e7))))))) (q (q (q (q (q (q (w 0x15342b88257046a 0x24ba11ac2e5122e 0x2fdc30385f505d2 0x245c2b882570b8a) (w 0x153411a85b105ca 0xb9619884c6846b 0xcc65b0839b0c99 0xde642c84d50f0d)) (q (w 0x193642084d50f09 0x1e4a496c4090b35 0x22f2566c4cf09aa 0x2b36566879d09a2) (w 0x2b4e44b84db0f1d 0x2bc61e483cb08e5 0x2b4e5668ad31145 0x2bfe2608403157d))) (q (q (w 0x2eaa024c40b0091 0x13142f980e7065e 0x2db653b8b7f0906 0x238a11ac2350fb1) (w 0x2e025d5c3c70846 0xe9c3e24b818376 0x77c3e84bf7873e 0x13da4afc95f0eba)) (q (w 0x170c3244c139826 0x2a0c229882e9877 0x58a61fc80d011a 0x2344174c4181ee) (w 0x191c30683cc9887 0x10c452a460d8862 0x101c4f68c210c8e 0x24441ac8c4094ab)))) (q (q (q (w 0xf1c1e584fe988b 0x257e4af8bea988f 0x1d7a00ec2470039 0x179439f4247802a) (w 0x1d5e27087568e7f 0x2b22aac1fd0aa9 0x4f2055c0ab0016 0x1d5a056c139001a)) (q (w 0x77458c41398a5e 0x173614b85cc827b 0x9fa3abc02f169d 0x9fe2d58069052e) (w 0x166a3afc4290841 0x9ea58cc56d1706 0x2d3e2d885af00d2 0x1892378c6f10afd))) (q (q (w 0x15d446d4315862a 0x2ffc2b848cd919a 0x2c20f865097d7 0x247648e861a8ca3) (w 0x3c00980150409 0x312600a81fe97ff 0x165a361c6910d85 0x19344184c4b8812)) (q (w 0x313e2ba8616989b 0x31460b481670cb9 0x12da307c60f0c89 0x15d42b14c5387a2) (w 0x315e1e887ca98ab 0x283206bc3d101ad 0x31661a184d50212 0x160c5978bd914b9))))) (q (q (q (q (w 0x2cbe1ae862694bb 0x1e0625781310f01 0x54009800f0e59 0x54007820097b3) (w 0x4c00787ee98b7 0x88441747ef802a 0x23d41544c5d9116 0x5ae0b587ae91eb)) (q (w 0x18924adc1af12b6 0x5e40b54c5f8bfe 0x3186041889082d7 0x318e318862d10a5) (w 0x319608a81030f1d 0x4c00a800f0ff5 0x5bc0bc879e98cf 0x31a60b687a682df))) (q (q (w 0x31943c281051061 0x70c0e3877098d7 0x1c3600a870c98db 0x1fc637c2211389) (w 0x1d9442887c50206 0x263421f4c718f0e 0x19945d0498d854e 0x210411088ce8ccb)) (q (w 0x14f4046892898e7 0x31d604684429253 0x4541904c7787a2 0xafc5138c2498f3) (w 0x185c2f18562944f 0x158c2fd8a6c8bc7 0x263c524861712ca 0x18cc4524a6d9216)))) (q (q (q (w 0x18bc4524c7b916e 0x9c45ac4c7d9176 0x31fe15f83b496b3 0x320619e81c50765) (w 0x320e08f81290401 0x275a642c08d1389 0x6fc5f14c878b72 0xaf403f89f097c7)) (q (w 0x1ade35b87409913 0x28ee51d88df10d5 0x13da645c25905b1 0xd6c3f7452b8a56) (w 0x28c458d4c8d86b2 0x39c2624a31867a 0xd9610a8364991f 0x6ba648c6371129))) (q (q (w 0x1fc3e64c9380fe 0x2d963678b64992b 0x185a64bc62f1129 0x325c450496992d2) (w 0x2e2e5c58740992f 0x14c1344c998bfa 0x14fa64dc2a50552 0xafc40b4c9d89b2)) (q (w 0x32466488848993f 0x32861a083390cbd 0xf32651c18112fd 0xd4c5ff4ca59706) (w 0x32a62658922994f 0x193a655cbd117d5 0x10742d9417582ea 0x1a22657c5bf195b)))))) (q (q (q (q (q (w 0x149c60f4cb180e2 0x118c27b85278a8e 0x225c3b687ad1967 0x6e40e681c9037e) (w 0x175a65ac1c50f1e 0x29dc2454cb78592 0x2c745344cb98bf2 0x32f6088864e9977)) (q (w 0xeda65fc5871821 0x16e41394cc1930e 0x27cc4c185d50a7a 0x281a661c6cb0d9a) (w 0xdc40d64a078bf6 0xda44cd4cc591d6 0x32024cdc1ad0d0a 0xc7a663c8eb0d8e))) (q (q (w 0x29542a34cc5998a 0x332e2fd8a2c9993 0x307a666c4a50c8d 0x191a667c54709e2) (w 0x1bd452e4cd18bfe 0x160252ec54d122e 0xfde2b1856707ee 0x32f20b8c17102e9)) (q (w 0x8845e741758216 0x2f3e2e383cc8b03 0x16d265ec6090ea9 0x22744508cd38a9a) (w 0x3094531896499ab 0x21432d4a638442 0x18143234cd78112 0x15343028ca499b3)))) (q (q (q (w 0x337663587cc99b7 0xa9a66fc9a10a8d 0x15345f54ce1929a 0xa4c14d85b297d7) (w 0x30d62328c3499c7 0x339616b82d50d11 0x339e189830f0c89 0x1a5c62f840d09e9)) (q (w 0x2bbe1308aee89eb 0x336a674c54d07d9 0x125c2fe4cdb8b86 0x28da675c6170c36) (w 0x296c2a34a3796c2 0x7c60f88cce99db 0x333e15e8083054d 0xb8a677c33f0765))) (q (q (w 0xaf451048019002 0x26ee4dd8c789443 0x5ee32a868102f5 0x1a060d8894d0555) (w 0x6ba4a6c07f1389 0x164441e48ed91da 0xef425b4b5596aa 0x3640bd43bd8772)) (q (w 0x7ec06c880099e3 0xb1616283b683f7 0x200608a8ab715c1 0x2a2a1c6c6c30719) (w 0x1fc4bc46c38a0e 0x33ce1e88a18956f 0x30b267ac5f10b69 0x2ada67bc29d0532))))) (q (q (q (q (w 0x133c29d4ab7857a 0x33ee26788b099f3 0x33f619e81091465 0x1894251840d09fd) (w 0x4245184cff8c4e 0x310e62187c29a03 0x2a1e5088a870f09 0x28fe5088a3f0f11)) (q (w 0x12bc63581090efd 0x341604681b09a07 0x316a52ec58314b9 0xd643134c5b8026) (w 0x18b44574d078c16 0x18bc4364d099156 0x20fc669883a9a17 0x32b62e18cac9a1b))) (q (q (w 0x2a36404851d1519 0x343e317863311a5 0x192e560864b0b5d 0x319a684cd0f1a11) (w 0x2272687c3950722 0x342c4304d118c66 0x344e31987b49a17 0x224268ac633116d)) (q (w 0x1c3268bc88d0c5a 0x18bc448462d8c5a 0x18cc4464d19910e 0x18cc434488d910e) (w 0x282a68ec8611a37 0x1d8a68fc2bd0106 0xaf4690c77b067e 0x1a1a691c3b50766)))) (q (q (q (w 0xafc2ea4d25963e 0x17425b5cb6b1a4f 0x14f253ac53d14ea 0x34a615f80bf817e) (w 0x34ae3db816d1159 0x34b629e89850e4d 0xe32582c6ef1609 0x34be1808285048a)) (q (w 0x10fa698c2850719 0x25144ed81af0a26 0x14f438587011a67 0x2c144a289549a6b) (w 0x22b431988d092ab 0x148c29086d89a6f 0x34e668987ae8a43 0x21f269dc3890765))) (q (q (w 0x229269ec8750c66 0x18dc3b7494f929e 0x88455e8be09a7f 0x350606d8734957b) (w 0x350e421863710c1 0x35162ad85570c29 0x18a26a3c2510bbd 0x4544194d498b06)) (q (w 0x93432b4d4b912a 0x26ac63c4d4d8c9e 0x1b0e28686c29357 0x3436319862f1a19) (w 0xeda6a7c4531221 0x34c26a8c1cd1356 0x14ea6a9c3370676 0x33c2345c68b0d86)))))))) (q (q (q (q (q (q (q (w 0x1ee2361c089010a 0x60c6514cf18a3a 0x355603881a29947 0x6326abc05702f5) (w 0x1f9a6acc00b001a 0x20a26adc7f70c6e 0x18243134d5d82f2 0x35561cd8d549abf)) (q (w 0x6826b0c0f702b1 0xf326b1c0f70732 0xd4c57c4d658272 0x46633d811886a7) (w 0x19ee2e2839b182d 0x2be60eb81df0eb5 0x35e4ed89b701ad 0x359e19f84cf0c35))) (q (q (w 0x3082688cd111129 0x35a660885bd0812 0x1a226b5c9ed033d 0xcfc449438f871e) (w 0xcd46964d6d905e 0x17ec51689ea9adf 0x162c3124d719352 0xe645fa4d7386b6)) (q (w 0x75c3d54d758736 0xa6e14d80c89aef 0x91a6bcc25502c1 0x15e45bb4d7b872a) (w 0x2dde0e087a88af3 0x234a6bec29318b5 0x318e63188570c6a 0x214442a8c4f10b1)))) (q (q (q (w 0x14744c88ba09aff 0x235431988b09b03 0x232431988a89b07 0x32e61238cb89b0b) (w 0x361e423808d0f89 0x2a325e1cbc310a9 0x45441f4a8d8382 0x362e67f86469b13)) (q (w 0x215e317863710ad 0x36360e681c70f11 0x215c4258631115d 0x7340ee877e9b1f) (w 0x1e4431b87869b23 0x1e44317879a9b27 0x414268868a9b2b 0x545ff8cb88d17))) (q (q (w 0x4c00787f69973 0xf444654d97802a 0x366e26d88589b33 0x2dd204ec3510139) (w 0x1e1a6cecab3052e 0x2345d04d9b9b36 0x72c0ed877e9b3f 0x1d740e387589b43)) (q (w 0x7443db4da19b42 0x91c4ea41d18f32 0x2dfc2ca84fe9b47 0x2d3a6d2cc5f0d2e) (w 0x2345f24da78b7a 0x36a62c8826497cb 0x2772282c3cb0a09 0xe040d049dd811a))))) (q (q (q (q (w 0x2c4424f8b669b57 0xf942634dad87ca 0x36c613c85b69b5f 0x31226d9c57b1841) (w 0x221a624c013001e 0x6b40468d8702f2 0x18dc4434db58362 0x17fc5014db7908e)) (q (w 0x36e61f2895c9407 0x212a607cc0f1095 0x36f63d38dbb82da 0x36fe2ba82c10bad) (w 0x1eba6e0c2c10ac1 0xa9a6e1caa71202 0x134444f496d92da 0x18dc3d74dc58f32))) (q (q (w 0x1dec04188929b8f 0x318663087789b93 0x1e0251dc2a11475 0xc646814781824a) (w 0x35d61cb8d749a07 0x1bc257dc52515f5 0x7ac65946f18aae 0x2ade0e48ab69967)) (q (w 0x2bea644c1c91911 0x7046c04afb8c0a 0x1d5c0198a5e8383 0x297e61188ac8eaf) (w 0x1f4a6c0c29718b5 0x34fc3b24c5798ae 0x372e0de8ba09a7f 0x1de445787b900fe)))) (q (q (q (w 0x13c45344dcd8fb2 0x26844df4dcf8a8e 0x374607485f8937f 0x1e5a1dec3bd10e5) (w 0x21326e9c89d09aa 0x1e52424c849099e 0x21326eac89b09aa 0x2ce248ec859123a)) (q (w 0x297c4584b39879e 0x375e4d0864894bf 0x2152341c683162d 0x133c45c4dd98c62) (w 0x21626edc8d9113e 0x72c29f4ddd9092 0x37861e78ac69bbf 0x378e6c68d910f8d))) (q (q (w 0x1e1a0edc1db0ecd 0x32426f2c84303ba 0x379e07f812b096a 0x6c26f4c0950ca1) (w 0xafc046861311d6 0x11044ed86129bd7 0x1a941da4ded811a 0x2c941a68d928d4b)) (q (w 0x366c31b8c0a9bdf 0x9c6a189391bde 0x37a44f54df1873e 0x37ac6db8df39a7e) (w 0x24e42ba8dc1125e 0x4ac6488d43099e 0x9c07f8df10246 0xafc2b04123873e)))))) (q (q (q (q (q (w 0x16ba6f5c5751b83 0x23a456385491582 0xf3c20f83db0c26 0x37b46db4ac193d6) (w 0x363c49784831582 0x324426284c7079e 0xafc6f584cb099e 0xe9c0138d431272)) (q (w 0x24ba091c39f0246 0x350c560c1cd074e 0x76e0ed87889bdb 0x48e1cf8ded0245) (w 0x9a6f6c39f1a85 0x29ec6ad4deb9bd6 0x132c2678c911b1e 0x48c1cf89391bd6))) (q (q (w 0xe7c6f68ac11bda 0x29ee5bb87c68247 0x132c26784c51921 0x2dde1cf89369583) (w 0x19446db41238246 0x6c425a807907a2 0x1c2c3808945136e 0x17da6f5c93913d6)) (q (w 0x7343cf4df18906 0x1f2a53dca7b03ae 0x1f4a6fac85d039a 0x1b126fbc867039a) (w 0x24ba6fcc7eb039a 0x48a6fdcd43039a 0xe7c42c4123874a 0x48e09188b10c6e)))) (q (q (q (w 0xb1236cc51b0db1 0x15e43f942c58696 0x44c086864f0e76 0x351442287e517ee) (w 0x35161a38b468af3 0x37f610282011449 0x36da42bc39f10ad 0x1c4410b87550dce)) (q (w 0x37ac089810d0cb6 0x192430285170a76 0x24e4319862f0c8a 0x18dc3f28845109e) (w 0x1b9e02589eb0b7a 0x4341d9865b1a89 0x1c2c6f586cf0226 0x3516025853b13a6))) (q (q (w 0x196c3a78b470f41 0xd1c089810d0af2 0x143428d8d711516 0x351428b85070a32) (w 0x18bc02586e70702 0x1f94422884f1272 0xe94013863717ee 0xccc5678c108227)) (q (w 0x186430a83350ae6 0x145c29d87031216 0x16f432286490bf6 0x95c13083328af3) (w 0x16f460885990dcf 0x369c6738ca68f43 0x1e8456782990666 0x356c177811d0af2))))) (q (q (q (q (w 0x32443458d930226 0x2fdc1d285bd1a86 0x44e31b812313d6 0xd346c9812b1b65) (w 0x14ec381890b0c32 0x191432485fb0a2e 0xe722bcc9eb0b7a 0x84c10884651aca)) (q (w 0xaf42cc8b711a7e 0x4f44e98d930566 0xe044f585bd1a86 0xccc56787a09517) (w 0x309c567c12b0f43 0xcd41a68da71b26 0x303c5168d710736 0x15e41c08a8b0a2e))) (q (q (w 0x18dc6a185350226 0x48c4f583a5004e 0x131c241896a8227 0x366c560c12b1582) (w 0xe7c08984cb1bba 0x48c29a863710ae 0x215e1cf8d8e8227 0x224042810d1409)) (q (w 0xedc4b681ad0696 0x1c2c15986cf128a 0x145c5b0853b16e2 0xe141c186490f5e) (w 0xe041b5836d070e 0x4363fa88a710ea 0xd3409e85171ae1 0xbbc08e86e6827b)))) (q (q (q (w 0xacc6ad8c110b32 0x9c2de89d31a8a 0x27ac1d3892f074a 0x48c09e8d931922) (w 0x1a144d88de68dcf 0x37cc6db8db507a2 0x324449780ff156e 0x289414a8da6968f)) (q (w 0x4745a38d5a97ef 0xcd45fb8c270f42 0x145c51686491ae2 0x43409e8d930dce) (w 0x229c43a88611922 0x16f442588a90fea 0xe9c49783a5004e 0x2b3a086c12313d6))) (q (q (w 0x35c46c98c27066a 0x2fdc28b813d145a 0x4342bc8a8b0702 0x27ac1d2802710c2) (w 0x2b04648410d8246 0x43426584cf1816 0x48c0898857073e 0x44e1868b9a821b)) (q (w 0x476200840502bd 0x1082091cc0310b9 0x7743ac413d888e 0xe7c6fd440583be) (w 0xf32086c10d074e 0x7543b345798936 0x308a0eacaf90f52 0x7143c646e79676))))))) (q (q (q (q (q (q (w 0x1d5e00687568f43 0x2b061e385c31619 0x2b12567c6051be1 0x120c5204ac58c02) (w 0x17e2520c44f08aa 0x56a57cc2ef0912 0xafc4d24b3b8942 0x8145dd4b478e4e)) (q (w 0x2e6e1f28aaf1036 0x2c42607c2bf0ba5 0xb245a44c278906 0x33766818cdc994f) (w 0x116c2278afb08a9 0x35162dc8a269a07 0x1e326b2c22112c9 0x7643ad4d7189aa))) (q (q (w 0x35944654db3839e 0x7643cc4d65907a 0x82c58c4db58eee 0xf8c2614de783fe) (w 0x208e6b288228987 0x189c53e8a650be9 0x1d9465b885494cb 0x1d8c65b883c9bd7)) (q (w 0x37ce0f385469be3 0xec26ffca571331 0xc4407e4e018cc6 0x1e9a07ec15b02c2) (w 0x20aa701c787039e 0xbc2634e05947e 0x6fc3ad4e078066 0x31b43e84e098392)))) (q (q (q (w 0x2222636cda10f26 0x7344344da19bea 0x7344304df5916e 0x21740ef876a9c17) (w 0x382c3e74e0d9112 0x37d66fa87d49c17 0x383e3e781bf0f5d 0x1ea43c481bb0f8d)) (q (w 0x1df60e2877c8377 0x2ea25d9cbb310c1 0xd0c5d24e118262 0x320408188ee974b) (w 0x2c060418b009903 0x10143c981d90ee1 0x384e70588a4880b 0x365a4c8c991162d))) (q (q (w 0x2bd270ac2d705aa 0x39c1944af58b22 0x188c2b485f28653 0x71c08189289c2f) (w 0x385e70b84c09c33 0x16ca3bec1bf0ef9 0xffc2cf4e1b84f6 0x387e1f189569c3b)) (q (w 0x218c3d881bf0fa1 0xd9c4f54a7b94f6 0x388e4d781ac9c43 0x389607a811f02b5) (w 0xea41e683a7176d 0x1534112843516f2 0x16f45b84bb78ea6 0x38a63a08cea9c4f))))) (q (q (q (q (w 0x153421a8b790a65 0xd345a44e2b8ea6 0x9c3c88575057e 0xea470e88a9115a) (w 0x14a44d08bb708ce 0x23ac58b8d3e9c5b 0x38be1d986c708d2 0x34fa718c367067e)) (q (w 0xd9c7174e3388d2 0x1baa717c16b070e 0x4ac69f84c7079e 0x38bc1a68d9308d2) (w 0x1f3c0b58e311066 0x14b43d783871c5a 0x22c443088a51342 0x38841b38637110e))) (q (q (w 0x1bae1e38b4c8257 0x12745a6c42f0a65 0x388471586eb157e 0x2a2a716c12b0a6a) (w 0x1094013859f1816 0x16f41d4872b07fe 0xea40134a8b9162 0x2a2c4568d2d1c5f)) (q (w 0x18dc41388b1067e 0x2edc5b083a71a86 0x4ac71083670a2e 0x20ca545ce2d0a62) (w 0xb9438580ff0182 0x14f416f84c70432 0x2d842fa83e11706 0x1d4c2a686370c76)))) (q (q (q (w 0x20469f4e318a2e 0xe6407f8e1512f2 0x109415984c70702 0x16f43958e2707fe) (w 0xd1c32b4e15910e 0xc0c1b681710766 0xf3c1e984c701fe 0x16e43838549158e)) (q (w 0x27cc16382c30ba2 0x1c1405f86cf11d2 0x14f42ba870b0e02 0x22a43e78e15115a) (w 0x1fd444388b110c2 0x2d8431b8875114e 0x38c429883670a2e 0x38840958e2d1516))) (q (q (w 0x5c609a85368257 0x1dba1e9c2130739 0x14b43d78c1f03a6 0x18dc43088a50a4a) (w 0x75c3d745378256 0x4ac31b8a8b90c2 0x10140ed4e158a6e 0x96412d82d702c6)) (q (w 0xe640cd839b17fe 0xf343958e27084a 0x14d40dc85bd0e0e 0x31020cdc52f0a62) (w 0x95c5fe8247008a 0x17d44af8de3122e 0xf842b885c50c76 0x6e43a9854d176e)))))) (q (q (q (q (q (w 0x4942bd425b8a6a 0x2d8431b8bb31c16 0x4ae09585371c2a 0x17fc31184091341) (w 0x2bb62ff8aec8a6f 0x2a9e1c38b31154d 0x2f04379830f1261 0x17fc1b385370dd6)) (q (w 0x2542498c49d0d2e 0x2ede1b38d431692 0x76e20281db10c5 0x6740378a3b176e) (w 0x8141cc831102fa 0x9c0da85b506ba 0xea42cf81330262 0xeca0dac489066a))) (q (q (w 0xc0c38586cf06da 0x18dc43087cf0a7a 0x101607f833512a6 0xd5c2da867b17fd) (w 0x10144a98de306b2 0x163c2018bcb036a 0x24c4296853116c2 0x145c7108aed15fe)) (q (w 0x188c2b98a7d0d2e 0x2ec2095c12b0bfe 0xf845c184c7006a 0x1cac1e641b58a9a) (w 0x24ca202c5bd084a 0x158c32288e90b72 0x2682212c5490bd6 0x35dc42e493189c6)))) (q (q (q (w 0x128c4988b4c9267 0x23944f54aed8256 0xd9c576853115ff 0xe944194bb78256) (w 0x9c36783b3067e 0x2e1c29d82bf0e16 0x1ebc45681d7070e 0x18dc4588861114a)) (q (w 0x4ac26585171262 0x30e44f54b87976e 0x1e441a6891f1152 0x22b45b089191766) (w 0x18dc4588861114a 0x2edc5c3852d0a62 0xeda5c3c12b06ce 0x10bc4724bb3950e))) (q (q (w 0x13a45b08aec976f 0x1e7a095c12b170e 0x6ec3be877f039e 0x21040b68b808377) (w 0x13a63ce87bb0fb6 0x1d8a3bec22113b1 0x3072576c7730442 0x12745284b87991e)) (q (w 0x4440bd4bfd879a 0x6041024c8f8216 0x77459a8b1a9aef 0x2174447882f0f1a) (w 0x60c6bb4b359112 0x3856129856e9aef 0x1d62716c1031a09 0x29b2718c7630206))))) (q (q (q (q (w 0x128c55f4a6d867e 0x88441e4e35893a 0x38e615f8e379196 0x12a45c48a7d165d) (w 0x18cc4254b2f893a 0x3fc711485390a6 0xf845c184c70432 0x197c7144e3b8a9a)) (q (w 0xe2c1c4890b043a 0x37aa10ec6851c46 0x15d423487650d06 0x38ec4288a6910aa) (w 0xea43e2816d037e 0x216419f88471096 0x37ae2348dea8d07 0x21542ba8a6d0e62))) (q (q (w 0x6d4428822108ce 0x20a442c8683004e 0x149450988430f4e 0x214c29689311342) (w 0xcf45b246838256 0x2f043c3870b0702 0x132c25184ed0a76 0x21343d381d70a2e)) (q (w 0x10bc71a853290a7 0x2d963758e2b1427 0x29d2714c9eb0d06 0x96c48b88550ae6) (w 0x30e41f08b6f0b72 0x4ac5b085170ea6 0x167c6cd89d284b7 0xffc0cd83810566)))) (q (q (q (w 0x210c28b84051c4e 0x4ac5b0852f0a62 0x175c53687308b3f 0x2dbe2ba82bf0ea7) (w 0x9c110859f10aa 0x214442188590752 0x35d22cfc12b04b6 0x101471383ab05a2)) (q (w 0x35fc182838c9aeb 0x1b3c48583b31c77 0x1c2c38182c3058e 0x21542ba853d017e) (w 0x1f943e281cd1aea 0x20a4421833f109e 0x35d6428818f10b2 0x246442a8de51bdd))) (q (q (w 0x167c01384cb176e 0x20a428b8d750752 0x2d84297884310b2 0x38a412d88510a62) (w 0x4ac341884d13d6 0x35d661c81b48b3f 0x24a429e80ff1559 0xe044c383b2955b)) (q (w 0x299c19a85bd182e 0x1e9c42981d70d2e 0x17fc42685170dd6 0x29d442a48539086) (w 0x15cc2c785b91bca 0x1a5c3118ce706b2 0x19ec26f8a7917fe 0x145c429853116c2)))))))))) (q (q (q (q (w 0x16d42ff884d1052 0x1a0c4f5859f19a6 0x18cc464459f8256 0x214e4d78d048d07) (w 0x26be3da8be311a1 0x18cc3d78be31159 0x30bc19f808d135e 0xe8401383a31a3a)) (q (w 0x360c1f084c701fe 0x277c44689a11262 0x329a4d7cb0f0b3e 0x1e5c3ba8575039e) (w 0x29d63da88c911a2 0x1dbc2ba81d3194d 0x18cc3d788a9115a 0x11a46c18d1d14ea))) (q (q (w 0x26842948e1d147e 0x11a4653877494eb 0x232446881bf0aea 0xcfc31987b50faa) (w 0x27c25f1cd831a36 0x1b226f7c0810592 0x329c3b74e298cfa 0xcfc0df857508d2)) (q (w 0x21843e788a9115a 0x29d45f187af1162 0x2c3c4d789a113be 0xb2c04681c0935f) (w 0x2f64120868f0d5e 0xe041c5838915b6 0x26444c383b70766 0x23043ea88b702da)))) (q (q (q (w 0x2b3c17486330ffe 0x173c21785330952 0x344c19f85170746 0xe8c53d8d1b1b06) (w 0xb2e44689af0b3e 0x62418f80ff0989 0xb7c458833f0d8e 0x242c2be8cea8d5f)) (q (w 0x14f4490870309b2 0x197c39287410bfa 0xe2456d8d970482 0x1abc1d983810716) (w 0x12a456784a305d2 0x10bc2998491093a 0x22c443088a5067e 0xb2c45387f50f5e))) (w 0x145c2e783a314f6 0x15744d7859f0bc2 0x597 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(14,1188999232510689289),(19,1425454),(35,8966185102140568354862),(36,92368641532038),(42,55497419007053436558225097851637645378),(50,1090000867430719627),(59,435806883542358030672054009992),(78,136903694672053),(79,207265526022248),(85,927837191354318991),(86,963870386419859607),(95,4169432588352093552672),(96,1950088878576943126),(107,68623707732133950399835851584522698786),(126,534854175943384603354314457224),(131,289712427268365146958739079202),(134,9150620989088540336225),(137,14765433011),(140,118477903405421912725274630),(142,7416487435122425118868),(145,1035945575864393792),(149,1094496219915993147),(156,1094492921246490777),(158,112163810304138),(161,1121530463808970968),(181,85765866643483),(183,711654509138894875),(184,972895730502393991),(186,117570471175457090184601610),(189,1825580289944514897476308764278790),(195,102265185861787),(196,3383607),(205,40380189014579919277649575230711799841),(218,601709892007965830849303593134),(221,86871888822305),(224,436899193714614286),(232,8855139800492855271457),(234,85771571437601),(237,123155504037921),(248,123709823328401),(253,282270278373146871828672757766),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(267,194621209395299),(270,14412967397604026600971711826637241687059987329807450839924758),(274,1040450275608092807),(275,10847144907794660253702),(277,1044962122311000233),(282,1058472916629209118),(284,819750800968704134),(285,1035929631336022183),(286,1035923583082487942),(287,1035927981531652230),(291,98968060395688),(301,41210997076767721500571779849868517473),(308,10994736881380184383498),(310,5030631863957386563715866889134251),(313,15839232093),(317,837765199746654346),(318,1053937981860438154),(319,130305752514731),(325,1855518784363036704),(333,71635238106271946609098888),(349,13577348635934796931113),(354,11806461178465904492561),(357,337600488174583062817365705864306689802295),(365,131953275027600),(366,1013430876934234263),(369,11289920815357093109778),(370,972895730301067431),(377,837769598330101906),(378,1089971177462849682),(385,3579082699059637731350),(394,1121523863249158325),(404,102266997989527),(408,1099008064873668765),(425,65288746528717261354746001),(432,136351858475160),(433,11806208971939372072977),(434,136351858401432),(444,9150422813659485626426),(454,247606446115881701997610811420),(455,64684505060910222651138134),(478,188030850195478),(482,14942313105852063088706),(489,851282595698516124),(490,12027664488512367419398),(491,12027736546106405347334),(492,12027736550504451858438),(502,133605830877365),(507,891425031574052344718489354278),(509,1085497268139139241),(514,601711705544264700134182977724),(523,1504261105521385486),(525,12175328519691929477130),(530,601707473418330681771402518566),(534,129207784546474),(554,15101231311),(567,130307766091982),(568,1008919579853389968),(572,12618036865563303231567),(574,12618090910408166268998),(576,1089998117913944265),(578,118211795427475),(582,599232500218713724553526886600),(606,3514711),(609,7969961829224621981831),(623,136903762043084),(628,708176662587380121594640662619),(634,9187573055373639614641),(635,123709622419609),(640,1117015867454570648),(641,8117409653533988520083),(642,9150593986187239162008),(656,123314123386407213708361757),(659,1013428674152865937),(661,1013431426757140633),(667,1121529912979333336),(677,136355885244595),(679,15705358563),(680,16242229475),(681,16242262243),(682,29922832695026112912244742),(688,4169432588351825117216),(693,1085494518957547689),(700,119311173255368),(701,14430052502),(703,13282196222757367775272),(704,91277699765998297211592721),(716,9150670557827942449320),(719,8966113033551816900790),(730,1121529913650462902),(733,61146942257474661218891842470466355266),(742,1080994218401956011),(753,931039112868091513011654033446),(766,1675403390463148084),(774,1067474071389175989),(775,1117025764334076084),(777,124523824041332731275509792),(784,131957033476281),(790,1089970077414260843),(796,1837531327244222522),(805,1058470171474780360),(806,9150404799260976144438),(807,14351864145614343323654),(808,8671005660219421343883),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,2312442300355490579888528234397714),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,529900602323420393603804086286),(817,3023169),(818,225319595993939682890541670414),(819,3547439),(822,3318025),(824,3481873),(825,3514641),(826,3547409),(828,3318037),(829,1121529913650028701),(830,3449113),(831,3547417),(832,14206428078128464511811598),(833,128658296324187),(836,963869287847886934),(837,3579078225696647274521),(838,14499591230488700059682),(839,14647165183078376472610),(840,14794739135668052885538),(841,8966090515553747280019),(842,3187015),(843,136905506881720),(845,1099011914909532372),(846,3186987),(847,3219755),(850,19647258394225192691089440),(852,3481903),(854,4169432561411038691342),(856,3186995),(859,3055923),(860,2892087),(861,1400645875545718798),(864,3547447),(865,14955153735230604675867090717352615951),(866,711649014735487006),(871,3547457),(872,3252579),(873,11806907063417927303200),(874,11142297321521979711530),(875,8560329705972183711912),(876,1010189298781447905145468289090),(877,3252585),(879,3318087),(881,3187019),(882,55497418982291310931325109047316897810),(883,111229292818681574258958384),(885,123160135016604),(886,134156593627341),(888,297137347494716228791800496162),(889,121510196502728),(890,1085496717980852429),(892,118761685926023),(895,1035908187906162790),(899,1062978719843991756),(900,11437373169657520209951),(902,1089970077414260850),(903,1080944184179867760),(906,1040450275608019079),(907,2941263),(908,1400676115538296870),(911,2271889873848535090615370251567138),(912,702641815480746012),(915,11806425149669892284448),(916,9150675060877478756552),(917,14430126281),(918,1053922586415644778),(921,136905507045596),(922,4316799350066922192914),(927,222109201236019),(929,8670987639222433071242),(931,1896081971361808440),(932,122408203798455938494070850),(936,129757137559723),(937,4928925149332854765832812861194278),(938,16174973135),(939,1089989317391147143),(943,13826089098),(944,1585333595798167584),(958,255035295351214087569393582094),(960,968361341193633816),(961,16926990841650492131713038),(976,7600743148397011410975),(977,133606502006965),(991,176479200444464),(992,1950089428668301334),(1006,36574175493945280184918033),(1007,74962367014719950362837190),(1009,819735405792378934),(1011,837749804301860922),(1013,80273610948672),(1015,927840490828922958),(1017,14315123807345938333762),(1019,80273610948698),(1021,1008886590141939808),(1022,4169450585156269506592),(1024,26296202859679909463449626),(1026,4464634531228745654297),(1028,86441553801710807428620317),(1031,931005871208383140415272714336),(1032,16616688715106468934918845048620662790),(1037,972895730300936330),(1038,972895730904776839),(1039,2150183023526277184971203076702218),(1040,9187573055922724569288),(1041,6288141257870824840332470433357874),(1043,12483739702),(1060,8265105217604838694970),(1065,195611453197918226425913270294),(1067,1982647),(1094,15705161806),(1126,9150675058121249792105),(1134,13097638680886774136866),(1135,95667176218673),(1136,14564360396),(1137,113813011112078),(1138,132506923507916),(1139,11142049619144025038865),(1140,3383655),(1141,3383583),(1142,1445673074652561422),(1143,1445673074652561430),(1144,19647110820264355939172374),(1145,26599578080260235488075790),(1146,1616818657659502606),(1147,9150621011627119288416),(1148,9150621011629736509529),(1149,69518842983037269615321177),(1150,3088695),(1151,9150666047626010296409),(1152,10551947470165694996502),(1153,6420237140058287759494),(1154,1950094376537817120),(1155,2941215),(1156,1292568830941724704),(1157,3449209),(1158,3088705),(1159,1445722008624889912),(1160,136903761952921),(1161,8264979067335235330075),(1162,1117015867454554264),(1163,1094503917638443206),(1164,119311441690777),(1165,3383599),(1166,5030592235062102064729209459638304),(1167,36574175471427282584993817),(1168,4464634536726706454560),(1169,1585320401054474271),(1170,1044962121035997319),(1171,157786428866592),(1172,29319845682374531277381654),(1173,16644522104),(1174,136355549880488),(1175,12483543070),(1176,123709890961623),(1177,927827291655487521),(1178,36573843430029008950460454),(1179,16107651184),(1180,15436562534),(1181,36574286084320138245832736),(1182,3481959),(1183,1040449725315334286),(1184,36574286156377732552261664),(1185,14228775057),(1186,3547423),(1187,269902968788123804504984715298),(1188,1080949679992873053),(1189,16643981371),(1190,14508844000472858901004305),(1191,15033909344),(1192,16107044923),(1193,15033172027),(1194,3431504268708924350478),(1195,968386083359498375),(1196,1523819),(1197,10552240204141474078734),(1198,977397681265098894),(1199,123155906691105),(1200,1094477525801844870),(1201,932354531118497878),(1202,11437526296992653131814),(1203,4169450606599632339014),(1204,36574286196933771651383344),(1205,1085493968262193286),(1206,14508844018487257410519054),(1207,10551974489564368805902),(1208,837771247731761298),(1209,16375980203),(1210,1121523864993988761),(1211,136905506832562),(1212,19647258394216945615552526),(1213,103914385440826),(1214,1121530463808848073),(1215,963850593868234838),(1216,55314591967526261657600136),(1217,3514721),(1218,2892097),(1219,176478126571552),(1220,3481935),(1221,3514703),(1222,2914918856409968099342),(1223,3449143),(1225,707150362641645626),(1226,3579082717203525926944),(1227,15101305039),(1228,123709555335328),(1229,151046518514938761147261861910),(1230,123709622444185),(1231,123708950970521),(1232,15101305032),(1233,1013397887356977230),(1234,1445681871819423758),(1235,1396217593001721878),(1236,36574286084320138514333728),(1237,11843201539279130247199),(1238,19647073926779507122053142),(1239,5030639291295169437655224286625948),(1240,3449175),(1241,2810143),(1242,26599578080260235488083990),(1243,3383639),(1244,3088727),(1245,10588822942266880737311),(1246,16376365261),(1247,9150675055379048104116),(1248,230905025986608),(1249,1891538234929102862),(1250,14508844000472858901004302),(1251,1117010367546572857),(1252,9150593984536427307062),(1253,2892119),(1254,3514655),(1255,1117015865104793657),(1256,1589797059895279630),(1257,29319845722916825407553568),(1258,136905506963634),(1259,1094504467595583658),(1260,19647258394225192422604814),(1261,3383631),(1262,29319698108436786014584863),(1263,16175079645),(1264,1013431424407961654),(1265,136905507012824),(1266,2744607),(1267,1085494517078286505),(1268,2941271),(1269,1917114),(1270,1810649),(1271,13208413754460270542886),(1272,19647110820264355939139598),(1273,3481969),(1274,133605831188693),(1275,1013428126947156118),(1276,129206173802669),(1277,1089975025887764626),(1278,136351858475181),(1279,1035877396009836583),(1280,1035927975893524519),(1281,9187573055373639614631),(1282,2028404384168011861222355525255174),(1283,1693488165703065656),(1284,13872496542762679066649),(1285,19647258394225192691040270),(1286,36573843362457421347078166),(1287,1441255788969918496),(1288,1116976274834137143),(1289,69521499764599928399659164),(1290,1589806406348177440),(1291,13872496542762075086873),(1292,13208332681418425950255),(1293,16376365229),(1294,129207784038539),(1295,299601136617913825975664427040),(1296,96718529974000387191210001),(1297,13872496541113814548536),(1298,132506923581610),(1299,299615645646426766220542205984),(1300,16376365117),(1301,129207381745837),(1302,134156593750236),(1303,711635265403674654),(1304,279794095952431733781381193750),(1305,19647258430258388293386262),(1306,1693488158186602552),(1307,1121513418626924701),(1308,1080959577744744497),(1309,131951059410991),(1310,3023191),(1311,136349642858551),(1312,1094498418939256982),(1313,8486470663288824971398),(1314,972895730905194646),(1315,1013428127551529110),(1316,3449191),(1317,1040449725315760270),(1318,118211594215559),(1319,121510599164104),(1320,995413729243398294),(1321,121510464995478),(1322,1777852),(1323,123709622509772),(1324,968389382498336903),(1325,136904298930380),(1326,616567590700050082070049243310),(1327,111230326070529735120338992),(1328,13872496542762007986201),(1329,299615645646426766220475121711),(1330,75264635376617605148623000),(1331,9187577558973267247304),(1332,16175079636),(1333,15638102220),(1334,1042418959786412277015595376678),(1335,123709823721632),(1336,15839469781),(1337,53199119357155448965939336),(1339,133605831123122),(1340,1121530462063894697),(1341,123155906789409),(1342,136905573990569),(1343,118211594494102),(1344,6715263390866586460175),(1345,6715398548333900587023),(1346,136903963140277),(1347,1116992773347090489),(1348,1121529913046376658),(1349,85768417263649),(1350,29319808829440772280672285),(1351,29319845722898681519357974),(1352,10551929440923711389721),(1353,14462706746241732370438),(1354,1099011915513651410),(1355,16926990841650492131688462),(1356,75264598451603160558043323),(1357,1099010266179010764),(1358,8855450584058294812829),(1359,968390481808662663),(1360,188572754444320),(1361,3579064714900315308054),(1362,3579064684661128249358),(1363,19647221536757595215470614),(1364,1040449725517127830),(1365,129207784562893),(1366,4381532817925499207465344178577422),(1367,1040450275608486035),(1368,3579064710502537543712),(1369,1094503917571096746),(1370,101250895091998261088796686),(1371,2398346971400487747601),(1372,16926990841650492131721238),(1373,977397131509285006),(1374,31133049944360137064308750),(1375,8486475169637500305608),(1376,134156191015117),(1377,121510599155912),(1378,616567590663134072626495529160),(1379,13208413754460270772294),(1380,3579064684661128249366),(1381,26599578080272879938953242),(1382,1117015863091470423),(1383,133605092925618),(1384,614085967264501865862003212471),(1385,1117015867252736089),(1386,118761685926089),(1387,1612416766616059942),(1388,968387729405624455),(1389,134156593365165),(1390,1121529912375042229),(1391,36573843362462369485094944),(1392,10551929453568162258970),(1393,9150666051479267909830),(1394,932356186828955787),(1395,133605830910133),(1396,1121530463809020120),(1397,1121523315976634537),(1398,8486322008206566809616),(1399,1040455771153162409),(1400,131955691208848),(1401,1121529913046130869),(1402,1121528812863414441),(1403,1121528814138753193),(1404,1094498968694874259),(1405,8966198612391372693708),(1406,134156258123989),(1407,132505715441850),(1408,29319845682389375690997777),(1409,3579082724901046706193),(1410,1945606172422299662),(1411,106397794988027802290487310),(1412,133606502310101),(1413,132506990280809),(1414,134156258123976),(1415,15704965174),(1416,1040450275608510671),(1417,111229477362712642614861927),(1418,1121528264047395029),(1419,10551893412126692425745),(1420,9150666051479267508390),(1421,96718234826095207838384153),(1422,9187573055923462873301),(1423,233653805088816),(1424,9187559541275551695048),(1425,1053937981860438159),(1426,299615645461891771489036132384),(1427,1445681871819456526),(1428,123615100291544634567647238),(1429,57126209611323005865492512),(1430,819708462119526431),(1431,616567589962094740831800311960),(1432,1292568831210225696),(1433,123709890822301),(1434,4868332964280395761704454691864623),(1435,134155184070813),(1436,118761684787223),(1437,65289853522512868277403784),(1438,202326045237352),(1439,1085496717980844236),(1440,931027631725287513428106608672),(1441,1020159314553834893220843552800),(1442,103673506144330821719752736),(1443,34154552733070276633559054),(1444,4169432570757491589152),(1445,132506923532469),(1446,123160135106716),(1447,8707921672960638042284),(1448,29319845722916825407553565),(1449,176478126538784),(1450,75264229273503114548084790),(1451,129758144512206),(1452,129207784399021),(1453,100957333674372041009610824),(1454,1117015867454570701),(1455,972895731106177177),(1456,14832697501),(1457,129755795390621),(1458,73450914520231192848613532),(1459,1089989871509602502),(1460,1085494518957662409),(1461,34156139337732941200875552),(1462,1094498968695120058),(1463,601675433268166223291306336294),(1464,132506990485680),(1465,129757473317052),(1466,1094504467595583690),(1467,16107626608),(1468,133605831139541),(1469,133605830860978),(1470,183632065585166),(1471,133605831155925),(1472,10551785325185745502233),(1473,127008761258150),(1474,1067481768171782315),(1475,65289927304997659861041304),(1476,1121529911972421813),(1477,112736502093620529255030818),(1478,10551929453568162258958),(1479,1094503917571219669),(1480,851282596369686674),(1481,1121523315305160857),(1482,15906537672),(1483,932356186829086859),(1484,119311374639250),(1485,8523368657784717525126),(1486,1544788004408139807),(1487,14765400237),(1488,10551947455322220896270),(1489,1103514961828012178),(1490,571996609764109550677863374870),(1491,67707778714526292569571424),(1492,98416425255046),(1493,1053956125748215946),(1494,8966135548799832473746),(1495,16616688737389691836617105506075492358),(1496,8523413684433464967302),(1497,96723215973969593341706272),(1498,968391031765778567),(1499,132506923540697),(1500,1040450824827379878),(1501,1040455773166624934),(1502,1040449725651321031),(1503,69823804979453883109982342),(1504,1099001468609331356),(1505,8855274904080005603375),(1506,11031603344631304355874),(1507,977399330801049742),(1508,70126220865746935122444374),(1509,128107534688406),(1510,1445686270402904102),(1511,132507057684680),(1512,127008760782983),(1513,1040450275608436886),(1514,963870386017198219),(1515,8486511180284925698087),(1517,123709890879645),(1518,510087517066008437640422227994),(1519,927828394320977935),(1520,1504258906229694478),(1522,255042247670909137507758366745),(1523,12617969311018801094687),(1524,279805581116675472230868787222),(1525,73450914551752541345202310),(1526,160949132097932079029763121166),(1527,26296202859679909463449614),(1528,1121528809910419486),(1529,927828388952268815),(1530,837768498281513018),(1531,8892389113697934983342),(1532,98967590600768),(1533,36574286124867380446691360),(1534,995413728840712342),(1535,124806650757288),(1536,1094503917571063974),(1537,1035945567341568064),(1538,1094503917638443174),(1539,121510397894802),(1540,129207784300717),(1541,1116976276981891161),(1542,36574175471427282584936465),(1543,13577312604388730609711),(1544,132506923630768),(1545,68010084087015582435844244),(1546,73450730012249808406995078),(1547,136905507045564),(1548,7600878270131204579382),(1549,1099010266178748588),(1550,65289927304997658451706002),(1551,15101231249),(1552,15839330492),(1553,13577348635934797389872),(1554,111225640025577860217970735),(1555,8966158070098450620623),(1556,16241639454),(1557,1094498967956816050),(1558,1121528814205984944),(1559,15704768542),(1560,136905036882101),(1561,134156593750204),(1562,16174973073),(1563,134155184021661),(1564,1094503917571219657),(1565,129207381893308),(1566,235851754438688),(1567,7563984821014233341967),(1568,65288783476248604570755208),(1569,7600878300365559554063),(1570,75263159357832243644145800),(1571,1008925627905581208),(1572,98967590600871),(1573,131957033582760),(1574,9150548930945954291766),(1575,13872496542763753201720),(1576,123615100178952994481725446),(1577,12618036865013211848726),(1578,13208413754460270772262),(1579,8486430102296889712670),(1580,4464580488031405129753),(1581,98967590625448),(1582,8486430115490425069607),(1583,136905507012792),(1584,8929151952371149299727),(1585,16242262202),(1586,963853886832238615),(1587,1008905284121591904),(1588,6862891406993494630427),(1589,963870386016215063),(1590,1008893188151312417),(1591,255032272593907155633241767950),(1592,38219077798237607464932362195090923552),(1593,9150620988537844391975),(1594,12322780866295170981919),(1595,100949106358957323512569887),(1596,11437373169657520111647),(1597,15705309280),(1598,16242180192),(1599,11806425149670160719904),(1600,19647258425742143007178777),(1601,968367938397724810),(1602,23878056036510077672480790),(1603,1094503917570834541),(1604,2398328957001978265617),(1605,1080965627274182828),(1606,9187406391946964574286),(1607,14955153735231813122057846981862285322),(1608,14362820694),(1609,10551749296938616569873),(1610,7895918079570966880271),(1611,16242098262),(1612,2373324208112046637570627813646370),(1613,747805852612901954708832616486),(1614,1585333595798052896),(1615,7895990152011029422129),(1616,123617129618052973334986786),(1617,7896048723000072126550),(1618,1040455772965273766),(1619,4169432570757491458065),(1620,1585386372356120607),(1621,8523413693231168536719),(1622,129206509478058),(1623,1085496716705767594),(1624,64684172933940255078326358),(1625,123705595469969),(1626,963817603619627039),(1627,1657386792259166225),(1628,1094492369276207272),(1629,1121529914053157089),(1630,136905641304271),(1631,1085496718316142761),(1632,3579082717203257491488),(1633,11843656434180394713120),(1634,1022632166377712273343293677590),(1635,10588723865274101784601),(1636,123709823615136),(1637,132506923532405),(1638,120960843423932),(1639,11142189240628413808657),(1640,136905506914492),(1641,1121529913650503862),(1642,75264155630643103404998742),(1643,122406174417886809864421391),(1644,133605428469948),(1645,9039999101135031689382),(1646,7896026205551489114135),(1647,123709555277984),(1648,1292559484488859662),(1649,129206173704365),(1650,8892294512816187121750),(1651,15839207605),(1652,1094503917570941109),(1653,113652751966364216383176756),(1654,1121520017038999712),(1655,11806461178467179749408),(1656,8928926755895965884507),(1657,108202661326189092844003375),(1658,9187573052623585460403),(1659,1121528813870096557),(1660,12987052816778924843040),(1661,1116946039942357079),(1662,26296534923593984359268377),(1663,75264635291046463315312792),(1664,279800745413397015364444094489),(1665,133606368092367),(1666,10551893420373096783894),(1667,136903694655641),(1668,1982698),(1669,1982528),(1670,1121523313022820406),(1671,1008910232930549856),(1672,15705227350),(1674,128657893621851),(1675,133056612122702),(1676,16242032718),(1677,15704219712),(1678,1916992),(1679,23878683284360327426474001),(1680,9150404794861318774800),(1681,792356585258722879859044245536),(1682,157787502772272),(1683,1657386792527601711),(1684,34155991763780351524462624),(1685,1080949679992332315),(1686,34155733486830477442932768),(1687,247606446115904219445924741148),(1688,247606446115881701447854997532),(1689,130881457393759491199328270),(1690,29319845736435318991872014),(1691,16108044400),(1692,15704752156),(1693,11806208971939774726173),(1694,1916995),(1695,12483428368),(1696,4316911943906366947368),(1697,1523776),(1698,586820152796741659992583954464),(1699,1085497268139008167),(1700,1121528813870317752),(1701,963870381855465495),(1702,16616688727486171559200521059907477510),(1703,1121515618119655569),(1704,240186664156269352916145717279),(1705,2028401911008532970001525452849180),(1706,8117346603139205382289),(1707,1825580289944846965891783660290054),(1708,102265185853575),(1709,102264380407942),(1710,6863008500583537827867),(1711,136903694917816),(1712,55617266144289887205113992),(1713,8117382631936224346265),(1714,6288141257870824601636739226157103),(1715,113643491624268673533354039),(1716,132506923270320),(1717,8006607590252323438732),(1718,9150512902143969075257),(1719,55916988558237003441102880),(1720,7600743172038122463310),(1721,1121530463137374361),(1722,73450914551753090765602990),(1723,1022419930287661190),(1724,65288783422209257534333078),(1725,851283145991282856),(1726,98967926169768),(1727,931005871798895159290219675704),(1728,130304208887976),(1729,16644915320),(1730,15705358438),(1731,7600896314764337471503),(1732,8929043849485605920791),(1733,75264635291042613279785112),(1734,83569393541151),(1735,1982650),(1736,711652310518341665),(1737,12483493912),(1738,16241590296),(1739,98967590600794),(1740,8855473044873370263623),(1741,9150422813660022513722),(1742,1094503917571096749),(1743,86441553765677612363145245),(1744,1008919576832491553),(1745,9187573047673702678696),(1746,616567590146598210915469172888),(1747,8892389113697733558444),(1748,75264524430413293931511944),(1749,8117288054694580748349),(1750,9039994594235594236111),(1751,1040450275608486038),(1752,1058470170803527819),(1753,702640711069343769),(1754,8855121781696299016225),(1755,13825949774),(1756,8523373161384681005198),(1757,837701418608730139),(1758,837755296490446875),(1759,13577348635934461386769),(1760,34155991763778152501207072),(1761,10552240204141474078742),(1762,8855401009271242760281),(1763,10469466140),(1764,9150512881256066572303),(1765,10551947454772330766350),(1766,86447125038232174110588975),(1767,1085491220019675289),(1768,1094498966211584147),(1769,8634040080387332194393),(1770,8486466127797655748697),(1771,129757473210556),(1772,131953878524016),(1773,9150666047630171045977),(1774,9150593984536695742522),(1775,1585320401054195729),(1776,13208765039629923311714),(1777,86871619936289),(1778,837753100084658209),(1779,74962256293718157952106630),(1780,8671005660219421368459),(1781,911196412765156919032198733882),(1782,1499200),(1783,279798327561762279809043578897),(1784,111230030661435568656228406),(1785,1013430876934234265),(1786,1053965468711075873),(1787,1035914782559707169),(1788,5829828728713110102049),(1789,102265185378337),(1790,1085496712611577990),(1791,1013428127551553696),(1792,1661864000654606384),(1793,6862891440529069260833),(1794,1116992773347082297),(1795,118761685377159),(1796,702640711069343775),(1797,86867928891425),(1798,1008919575892967457),(1799,711654509071835169),(1800,968372336846889098),(1801,123155906248737),(1802,1044962120432033961),(1803,75264635376620353927962834),(1804,29319845682378930330525721),(1805,71335294236807155785498762),(1806,968386083560874137),(1807,968386083560824967),(1808,1916987),(1809,16926990787607296603275286),(1810,65289927079803932852248712),(1811,132506923376816),(1812,2629913),(1813,601709892008001862945797161116),(1814,86441110935733452277014553),(1815,1302574),(1816,6715299469140554866704),(1817,123708548530192),(1818,8486497687635838484680),(1819,8855473083357954695207),(1820,72544035498842526474166311),(1821,34348054096390127696811677979410665516806558728220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195a2bec3a30b3d 0xecc16182c70712 0x21c3678175076e 0x14f418181c10e16) (w 0x1ed43ea88d102da 0x345431987ff1182 0x29ec68d8d83067e 0xe8440c46af9a7a)) (q (w 0x22b4452833f1a5a 0x1abc53d88b110c2 0x145c165857d111a 0xb2e58789af0b3e) (w 0x18cc3da81d710d1 0x153c5bc8b4c8afb 0xf32165c9af0596 0x2de429483a11aea))) (q (q (w 0x1abe2cf854d1c56 0x31743938a6d0d91 0x1c964458575105e 0x15d415f8c5d0ea5) (w 0x224c417888f1116 0x16043bb475390ba 0x1a7c36e45819196 0x87c20c83d904d2)) (q (w 0x10fc22082a7050e 0x1dcc04185d50552 0x1a7e2ba8a6c8833 0x88434f8dc90551) (w 0x276c4f985810832 0x1b1c36486cb1236 0x11a451f8a39076e 0xfcc01384af1c3a)))) (q (q (q (w 0x11a451c85808833 0x2345d086870d52 0x160601387b70fae 0x1ece3d98d9f0fa5) (w 0x23ac3d982210d3d 0xcfc39386c70d92 0x31cc04686648f67 0xafc3d987bb0fb6)) (q (w 0x106601384190b02 0x884393869f0d91 0x22c445488ad067e 0x167409589a10832) (w 0xe8401387530a52 0xb2c357859f13be 0x28ec04186ac8833 0x214a2c0c86b0ece))) (q (q (w 0x11a42c046658206 0x21ac4d082210aea 0x1d4c20c886710de 0x167c4ef83a1004e) (w 0x2d2220cc2cb0d5e 0x37c23d9ce1d150e 0x2e8434389f308d2 0xafc3d987c3011a)) (q (w 0x20ac41e89a10aea 0x20cc42087a51072 0x9c3a985290832 0x1abc2cf89df0742) (w 0x74c3ae44198596 0x38241d1879f8f3e 0x16023d9c525183e 0x15d460f882b0442))))) (q (q (q (q (w 0x1ecc433886f10d6 0x149401387530832 0xb2c1d086af13be 0x1c9444744198b3e) (w 0x29b2392c8931ada 0x23dc36487538442 0xcfc6968727116a 0x20f42ba8d288f67)) (q (w 0x284a3dac8351072 0x106437582cb0d5e 0x106649988888597 0x20663db81d71171) (w 0x30ba445c6eb1425 0x1b1c48d82a9011a 0x214a468c33f076e 0x101c3ae84c701fe))) (q (q (w 0xcfc46882bd08d6 0xf842c2856f0432 0x9c44683a31b06 0x34b469b45858742) (w 0x161463d8d83067e 0xb2c5b0852d0a2e 0x2c3c2cf83a1004e 0x214c07f857a8b0b)) (q (w 0x1f5446488d18442 0x232619f83a1004e 0x18cc45488d10f9d 0x2d8419f83a31192) (w 0x22346c183a1004e 0x2c3c2cf85850596 0x85c38c8d648b0b 0x196c1bf871105be)))) (q (q (q (w 0xf3c02582790306 0x13ac70f84c70e1e 0x42c52887990912 0x214c07f81030222) (w 0x21fc46587d70442 0x145c19f87b31006 0x2742388c59d0bc2 0x1f6c15f853d011a)) (q (w 0x1c6646c88bd18e6 0xe8c38c87110f69 0xe840138d750e4a 0x14c428b8585080a) (w 0xe5c5b0852d0a5e 0x30ba2c2c2cb0b3e 0x1f6a388cc7b039a 0x1f0a38cc8bd039a))) (q (q (w 0x1c42392c835039a 0x14b42c2859f0746 0x1a7c4e147118596 0x1f4411082bf011a) (w 0x2dba34fc8b51172 0x7346fb87d70442 0xe840138d750d3e 0x1c643928711080a)) (q (w 0x2d842c283a31b42 0x167c1cb852f0a62 0x1e22202c2cb0a5a 0x2fcc70c8aad09d6) (w 0x217428b83a30f8e 0x9c5b0852d10c6 0x1014415859f0742 0x6d468d45858596)))))) (q (q (q (q (q (w 0xffc21284c0836b 0x1ab415980c9143a 0x21a40cd886b0aea 0x6d443382210c66) (w 0x9c3f58bf300de 0x387c02283a11c4a 0xe8c4af8de309d6 0x218c5b085850372)) (q (w 0x1014430886f1056 0x14b42cf83970a62 0x884332419b8596 0x1e5c3198790836b) (w 0x10162de8c208597 0x13d2212c4e50a6d 0xecc68e44f584b2 0x2d342518b2e8a6f))) (q (q (w 0x16160cd84250b3e 0x38d44ea8d7b1781 0x66c2ff859f0a9e 0x2ffc6d146658dd6) (w 0x12745e083950d3f 0x29f41ac86651c2e 0x10942c284ed0d2e 0x16160cd85ff0b3e)) (q (w 0x1abc44584250335 0x14b423744258b0a 0x17fc29884df0c46 0x14c4297852d1532) (w 0x66e2cf819b084a 0x15c2212c9eb073e 0x15c61f0854d05ca 0x6bc34389f31bd5)))) (q (q (q (w 0x1f146c381bf02da 0x29a442a8575074e 0x24c44d0857110a2 0x2164421884b0a4a) (w 0x10941d280270f4e 0x10945b2812b0336 0xd342ba891c8ae3 0x2edc3c38de510aa)) (q (w 0x21440b88e1f0996 0x2d84426825b021a 0x145c2b885310a5a 0x216442184250336) (w 0x5c60cd839f0256 0xafc3e28d8713e1 0x380c42a80ff0266 0xcd41ab858f1796))) (q (q (w 0x24c44d086970c46 0x4ac5b288430bfe 0x66c4f583a5004e 0x2b745fa413382e2) (w 0x19ec5b084df14f2 0x27ac09985ff0a62 0xe7c0b8819b0256 0x38243cf412b8336)) (q (w 0x2afc71a848c8267 0x30438e41718256 0x31ac66e87c28183 0x96e19289708337) (w 0x23ca192cc711051 0x25f44104357811a 0x26cc25b44258bfe 0x1f4c5f78838891b))))) (q (q (q (q (w 0x1f0437d45719136 0x11842ec87068b0b 0x6b44808c688b3f 0x20c4637889a8ccb) (w 0x32543b646af8f9a 0x1e7e04081b08e23 0x175c2ea828f0de1 0x1ece03f81b08de3)) (q (w 0xa7a3dace071735 0x2ce4220426b84d6 0x1f06037819e853f 0x110240ec1351039) (w 0x279421f4821811a 0x23265e585969117 0x6c2468ccc3076d 0x240603f88f399c2))) (q (q (w 0x54421c8435034d 0x34120a8c4ff079a 0x38a40a44439924e 0x6c6a6491d8e4e) (w 0x6bc069804d051a 0x1fc0d880b5016e 0x9145d7401b8602 0xa9c0698057004a)) (q (w 0x199c0d881af0552 0x1972026c301128a 0xa9c069802500ae 0x246c68281af0552) (w 0x50a146c08d11d6 0x1341da49338c12 0x6b2026c6cf076e 0x3360808149019a)))) (q (q (q (w 0x1f64080c3a31b1d 0x359a4bec1cd12e3 0x3e461a49918ae6 0x25f64be886c935f) (w 0x3322062c0c5034d 0x11a43bc49b38a5a 0x14b44d087b903a6 0x270e436897d1176)) (q (w 0x27464be88bb03e2 0x10cc0cf80f7137d 0x27443bc81d30f72 0x13e427884f714de) (w 0x22ec4e181b90a8e 0x363a4dfc86d12fa 0x1f643dc89bf02fe 0x27443bc81c903a6))) (q (q (w 0xe5c6c7417f90da 0x307c4dfc4a50c8e 0x1de43dc85271386 0x5fc3cd81d9039e) (w 0x6e44be88bb10da 0x149e1d187d882ff 0x242c36386d314c1 0x1b4e1a6868511d6)) (q (w 0x23ac48586c71681 0x1b1c5a149c38d0a 0x284e61d88e093a3 0xaa41db8d2f0769) (w 0x1a1c47586a90d8e 0xafc04681af12da 0x29461d08026947f 0x26fc1cb8a131a11))))))) (q (q (q (q (q (q (w 0x2d4c39349bf9b1e 0x22ba53ac34d1427 0x16cc133896d0a26 0x104c0bf85a111a6) (w 0xdcc31c45a18b72 0xa9c0d785a50a26 0x1cbc3338945051a 0x22042d085d50e72)) (q (w 0xa3621f817f100e 0x16862fe86b705c5 0x12cc48e82fd01a2 0xe7c41f810919fa) (w 0x26a45a28d8f0c6e 0x1e6c0bf8381069a 0x13c432388a111b6 0x12442658a5709de))) (q (q (w 0xf2c47288d7094a 0x33c2068c4a3115e 0xe0426589d3137e 0x129425182bf0c8e) (w 0x2a6a17ec97d115e 0x173c17e88bb01a2 0x34625284a30796 0x34446b8a2d1a11)) (q (w 0x4f2068c4a3094a 0x32fc2a8413d8852 0xe441ca87070e1a 0x389c2328c2108be) (w 0xafc3bc88d70b7a 0x363c68482b3057a 0x13c616088e685fb 0x14f43bc870b0cce)))) (q (q (q (w 0x5fc22b88d708b2 0x22ec5b082670a2e 0x116613a88250a5a 0x173e23b89b70965) (w 0x1faa31cc1c30f11 0x6ca35bc131025a 0x389c6eb448d891a 0x10ac21048d38b7a)) (q (w 0x247607184c491cf 0xc3c53e829518b5 0x1764610497d8c4e 0x42441549d38c56) (w 0x2a1c7024a798f12 0x14b40f78546950f 0x7a42348cde9533 0x14b40f1854683d3))) (q (q (w 0x2ab6304862a83c7 0x2bf256ec46719bd 0x2bdc2a94afd8c12 0x154e2c889e315d6) (w 0x14f2575c93314d1 0xd8c366898304e6 0x222470682cd102a 0x33dc5758c2d0ed6)) (q (w 0x21743f785c9186a 0x50c30585531266 0x24cc3aa8d49066a 0x1cb44ea862c8287) (w 0x3c1238c5b144a 0x9ce5ff80150026 0x154e2a88a2518c5 0x18b65fc83951a85))))) (q (q (q (q (w 0x260c29e8d0f129d 0x257c31683b30d9a 0x18b622f845b0702 0x18b419a8d5f0ea9) (w 0x176430486228c5b 0x115c3b5cc210eaa 0x278c2ec8c16902b 0x115c51b87549267)) (q (w 0x18b63168814946f 0x304440ac9e31a11 0x18242c8862b04b2 0x212a316c62d0eaa) (w 0x1a5c6c74aeb8cca 0x2baa597c30f0722 0x2ba46184aeb9b86 0x1c2c4a2860b15d6))) (q (q (w 0x294c0cd4aeb8a7a 0x2bac63e4b3981fe 0x12741ac83511672 0x24cc51b864713a6) (w 0x182c5f88755165e 0x257c22b862d042a 0x190a1a8c45f08b6 0x18b628b8cbd15d2)) (q (w 0xfec315435186a2 0x2cbc13943fb8b22 0x9ce320863f07f6 0x1c2c36783b31a85) (w 0x111c0db81b90a7a 0xbcc07583290b66 0x12744fa85f70a9e 0x190434b83350eaa)))) (q (q (q (w 0xe5414a894f042a 0xe9c1c0863f04e6 0xe5414a855308b6 0x9ce22b876b04e6) (w 0x32f432185d91029 0x32f4516432984e6 0xd4431682730652 0xe546db42738286)) (q (w 0x2743f78adb0653 0x9c451243fb95ea 0x224431888471a2e 0x1fbc1fd85ff0aa2) (w 0x192204ecaf5013a 0x1724512842f052a 0x50c139809c87f7 0x2b6c1ca82f2813b))) (q (q (w 0x17d46838c8d01de 0x1a5c2ff8a650be6 0x34622a9c273013a 0xca45ff45d98b6a) (w 0x2bdc34b8c1719ce 0x2742de85d90aa2 0x345a04ec14304e6 0x9cc04e854f0aa6)) (q (w 0x7144d641438286 0x17a425b43298206 0x2140ba81ac8aa7 0x71464045d9837e) (w 0x18c66b6885c8c5b 0x1dae26a81050965 0x2a4240ac2c90ba9 0x6fc3d54891838a)))))) (q (q (q (q (q (w 0x2e844e38b308f57 0xe0442f81bf18be 0x274e1d08c909267 0xe2c122806d128d) (w 0xaa405a85d50602 0x19d43978727076a 0x1bbc4ed86cf0cce 0xc044a3406d83a6)) (q (w 0x1f32122c291076e 0x144c44a42918746 0x25144ed81af087e 0x73429e870b0e02) (w 0x205c1d187cd011a 0x1c440d746758742 0xa4464849478f9a 0x373a148c85f196a))) (q (q (w 0x324251bc4671666 0x49c4c04a658746 0x2b2444b49818082 0xe5c0b184cb1826) (w 0x1f3407f8ca30082 0x3244148816514ca 0x226c1648c229523 0x16542c6889f1146)) (q (w 0xe8416d45938b26 0x1db42c982650bb6 0x227a2c9c5b910be 0x3244d782b30baa) (w 0x328c02085b90b26 0xd41cb86490326 0x1a1c4f98ca3005e 0x5943e680ff035a)))) (q (q (q (w 0x19222c9c1950522 0x164c1e685958862 0xe5c54880f9032a 0xe322c9ca651922) (w 0xc7c2edc28905f6 0xcd442f83b3076e 0x23ac4c786c70b26 0x226407f81ad0d0a)) (q (w 0x1f340c782910fe2 0x20c40b2836714ca 0x13f22c9c2411922 0x2a462008b61199a) (w 0x2ba6148894714a1 0x324548819302b5 0x1e401d8ae91966 0x5943e68291035e))) (q (q (w 0x328c0208a65072e 0xd6c12982591922 0x2ba61b18a509523 0x10414880c90eda) (w 0x1b1c12c833510be 0xa445744aeb91d6 0x1c9c44f4ae990be 0x1db404c8c35102e)) (q (w 0x3e40c98aeb15d2 0xc1430c84cb02b6 0xecc1db8289071a 0x1a14475890b0d8e) (w 0xcd41ad88a31522 0x63c14887f11132 0x328c020824106ce 0x2a46648885f0b26))))) (q (q (q (q (w 0x65432484071729 0x2a440ac816101f2 0xe5c65180410b26 0xa6c34440419922) (w 0xd7a14dc0f70326 0x23822c9c61f0626 0x172e07b86890b96 0x1a1445189c70e8d)) (q (w 0x3fc0a881ad09f6 0x12942c985cb02b2 0x132c0b282910bf6 0x5444f6864682a3) (w 0xe5c3e68ca3007e 0x32cc648804114ca 0x3fc14d815a82a3 0xa440d781ad00f2))) (q (q (w 0x327c44f44a582ca 0xa6c61a809909f7 0x32c22e5c03f01f2 0x172c0b181a70626) (w 0xa4429e85170c8e 0xa6a2e5c85f007e 0xcd40b08163005e 0x1b1c38085cb076e)) (q (w 0xa440a884a511d6 0x10453283970f9a 0x225c6488ca3007e 0x19220a8c85f1966) (w 0x3fc4784195832a 0x6540b1815b066a 0x328c01f81650522 0x12962c986448537)))) (q (q (q (w 0x2b220cbc1970c91 0x5943e6829101fe 0x132c659889714ca 0x164c0ca81588b27) (w 0xe5c3e6829b094a 0x328c01f804114ca 0x6560a8885f1922 0x1a241358c3509f5)) (q (w 0xacc07c80f70326 0x164c252815884d7 0x6541358ca3007e 0xe5c020885f02a2) (w 0x65c064429b9922 0x9ac14d815b005e 0x217c0a881950566 0x328c01f8041072e))) (q (q (w 0x24240d740419922 0x656363872682a3 0x1020cbc393071d 0x2ec6b5426b83d6) (w 0x1b1c2ed83b28177 0x6c454b89f111d6 0x58c0ad833501fe 0x20c414887f11132)) (q (w 0x217c120818f06ce 0xa6e03c87cd1922 0x23ac0d7850d1129 0x227c15f8d2d0c26) (w 0xd6c40b88a3186a 0x82c0b08093066a 0x1f3442f8291027e 0xa6c07a80f900f2)))))))) (q (q (q (q (q (q (q (w 0x7ac65988970086 0x42c2868d56871f 0xa9c4758d05035e 0xafc309891b1a5a) (w 0xd6c4518c35113e 0x205c4428161066a 0x6404c809b005e 0x1fc414d80f9071e)) (q (w 0xd9c418829110e6 0x32cc44b81eb031e 0x1f34648885f0086 0x1c2c29f429b80f2) (w 0x1fc444c804d071f 0x32cc44b829110e6 0x13f21c9c4cb10be 0x984206815901f2))) (q (q (w 0x9940ab80ba894b 0x55e02181eb094a 0x227c0ab835b1b51 0x205c1c982b3057e) (w 0x32cc04c802f0062 0x1e4135885f0086 0x7ac4d780ba82af 0x140a1c9c29b04d6)) (q (w 0x134385853b0a2e 0x22641d08817057e 0x3d414888730fe2 0x225c0f580590416) (w 0x1e4648885f1966 0x1f3414d81570996 0x205a252c393113e 0x82c367809318fe)))) (q (q (q (w 0x68c07a870b0702 0x12944f680bb1246 0x7ac1488393113e 0x9ac42f8cb3112e) (w 0x1f3414d81570996 0x225c148853e8127 0x353c44240bb9966 0x134393808d138e)) (q (w 0x226405d870b0d9e 0x217c14888730fe2 0xb3c40b82b30f9a 0x1c9c31489c68177) (w 0x2d4c0abc85f0522 0x96412e88170176 0x32cc44b8291059e 0xcd42b981568177))) (q (q (w 0xa4415f87270bae 0x534132429b90be 0x10241ff82290076 0x3e407a83cd0416) (w 0xc142f281fa8453 0xc7c19080510042 0x228c56481b11242 0xcd41ad80ff0766)) (q (w 0x9c114816302b6 0x20c414888730536 0x1b044a286cf06ce 0x248c38289f30e16) (w 0xeca114cc9110be 0xf344e380f91b56 0x8a44f684071222 0x1cc491870b0d9e))))) (q (q (q (q (w 0xa4405d80c900de 0x10c659889703d6 0x24c3e6826b10be 0x6844e38a0e8177) (w 0x217c14889ed1222 0xa6e6828a508453 0x2514114815b01fe 0x3e4442870b0d9e)) (q (w 0x119461a845f1246 0x7ac14880bb113e 0x217c0218cb3112e 0x2ee3e6826b1922) (w 0x8402882fb1021 0x1b040d8831f0642 0x14f4181870b128a 0xe0414481a10a2e))) (q (q (w 0x1b62114c3b70766 0x14406c817b0cba 0xc7c190853d0042 0x6244c181b1035a) (w 0x8a436386cd11d6 0x3fc45184d909ae 0x58c0ad833506b6 0xa4443987f11132)) (q (w 0x7ac0c783671062 0x10c1208cb3112e 0x1f341358c9110be 0xea1c9c0bb0996) (w 0x1cc10583cd07fe 0x96412980c900de 0x3e402181eb029a 0x1cc535414d81ea)))) (q (q (q (w 0x3412039c0c904ca 0x55c44286c711d6 0xb3c12e88171286 0x3fc09f803500e6) (w 0x30d444f814d02c2 0x1f3402181eb0522 0x3e405d84cb0126 0x1ce532839301ea)) (q (w 0x27b444f8d6f02c1 0x10ac1e68045186a 0x4fc137806b10be 0x3e407a851712fe) (w 0xa44038819d0346 0x1cc0cb83a3112e 0x274c02088171922 0x5ea049c1eb1966))) (q (q (w 0x22447581ad0c5e 0xedc4f886c7010a 0x117c33a88848177 0x228405d82bf113e) (w 0x3fc07483130bee 0x271c4f6815b1882 0xa4443987f1188a 0x1f3444b818f06ce)) (q (w 0x10dc28b88170746 0xb9c42f80cb0342 0x3dc0ce806f12fe 0x7ac65980410d12) (w 0x24c6488073032e 0x54c07840bb93a6 0xf34254849d062e 0x25fc17380bb008a)))))) (q (q (q (q (q (w 0x6840ce843700de 0x65c049868901ee 0x7ac0208c9100e6 0xedc15c8228808b) (w 0x217c29e870b0d9e 0x21cc3f88899066a 0xe8c3e688310522 0x68428b80ff102e)) (q (w 0x65c0f589d30082 0x32cc44b8c9100e6 0x24c4f68c408127 0x6840ce80710d12) (w 0x1046488073032e 0x24e022803f03d6 0x145c4a189291109 0x3dc34480710346))) (q (q (w 0xa4407f809301f2 0x65c1d187cd112e 0x10440b8c9100e6 0x24e0f58cb313a6) (w 0x58444f8d6f10bd 0x68c28b89ed186a 0x3e407b868900e2 0x56a05dc1eb0522)) (q (w 0x24c05d81a113da 0x65c44b8045007e 0x10440b8c9100e6 0x1060f58cb313a6) (w 0x11614482430719 0x271c1db83b30642 0x1a2417b8c4510be 0x67421b80710172)))) (q (q (q (w 0x3d44c786c70342 0x328c09f868511d6 0x226407f802f0362 0xd9c41882910fe2) (w 0xe8c3e681eb031e 0x1e46488073032e 0x92c1c640938082 0xedc1d9861b0512)) (q (w 0x1c2c38186cf1216 0xcd4451885f0a76 0x56417b8c450996 0x1c405c868902b6) (w 0x6840ce8517086e 0xd9c14887f11132 0x32cc44b81eb031e 0x1046488073032e))) (q (q (w 0xa4469a40938126 0xafc61a889e8173 0x205c29e870b009a 0x21cc3f888990132) (w 0x6ba04cc0790522 0x1c2c4a281b1191e 0x21cc3f8853d0172 0x32441b388310522)) (q (w 0x25fc0258095110a 0x68c28b885f0132 0x3d407b868900e2 0x1e4135809301f2) (w 0x65c1d187cd0082 0x7ac659889700e6 0xc52020cc91031e 0x15a43114071861e))))) (q (q (q (q (w 0x24e2d184f080e7 0xafc393808d164d 0x2642d2843e8133 0x122a05cc9db011a) (w 0xafc19440bb81da 0xc7410382e28197 0x1b1c48d81891936 0x1a5a0a6c2bf0e4e)) (q (w 0x15d45a441539222 0x114c0a988a3138e 0x32c3c7862f1142 0x884148885f057e) (w 0x23444287111062 0x225440b8a650f9a 0x65e0f3899e82af 0x8a635186b50299))) (q (q (w 0x1abc0d7816902e9 0xa4443987f10f9a 0xe2c32b83a31062 0x1e3c4e680410f5a) (w 0xcf419d83370d56 0xafc5a382a913b2 0x1fc444c8c9110be 0x20c4110855d0522)) (q (w 0xb3e0ab826b902e 0x2762173c3fd0079 0x1f3442f8b470036 0xa4443987f11132) (w 0xaa435589cd0ce6 0x884167876d0582 0xe8c0ab88171062 0x54c3c7401b9922)))) (q (q (q (w 0x217c41889c7067a 0x1045d087ac82af 0x27c4363819b11d6 0x227466989c70e4e) (w 0x226c14888950c66 0xafc53287cd0036 0x2d22167c81710be 0x8642b682f78ae6)) (q (w 0x335c35186b5029a 0x23ac0b681ad0216 0xafc31987270d8e 0xb7c5c18c2a829b) (w 0x66c0658a310432 0x5343d680410f1e 0x18cc44e854d08a6 0xd9c41888730fe2))) (q (q (w 0x1784648801b1136 0x1f34167808d110a 0xa4442f881714ca 0x25742b4869a8627) (w 0x1a5c2ff8c5f0796 0x225418989c702ae 0xb3c03c808d110a 0x1f3400d889b102e)) (q (w 0x174a0abcc9714ca 0x13c42b98267190e 0x1b1c10c891b0ada 0x228c4e38a21168e) (w 0x18cc44e854d19a6 0x6c44d8831112a 0x1c4402687390eda 0x29943e6889902ae))))))) (q (q (q (q (q (q (w 0x217c15f87f110e6 0x6e64b88170522 0x2da00ec01d016d 0x5d433485d705ce) (w 0x15c08881030436 0x251c64484f1168e 0x21cc3f887cd0e22 0x246c47582bf1062)) (q (w 0x1b2c33889f30d8e 0x205c00d83350e4e 0x32441d1876d0522 0x7c423489a082af) (w 0x18bc3198228859f 0xc84085889519ae 0x21cc3f8822104d6 0x62464883671062))) (q (q (w 0x6c19a87270d8e 0x532114c291102e 0x2e84450889d0a9a 0x21cc3f8862f0c66) (w 0x1b1c47583671062 0x205c00d83350e4e 0x1f34114889b0522 0x1043d68c9114ca)) (q (w 0x3352020c89502ae 0xd8444a862f0c66 0x1f34114889b0082 0x217c00d815714ca) (w 0x10617d86588037 0x6e64883a10035 0x53610a860b1835 0x18aa0abc24b0e3d)))) (q (q (q (w 0x128c27f42299222 0xb9e0f68a3684d7 0x1914189c5bd1a21 0x6c40888c50862b) (w 0x261c5104317835e 0x30d4534876d112e 0xe4e14886490a2e 0x164462f43138626)) (q (w 0x6c44f8335138e 0xe4c45143fd992e 0x172456d8c170c0a 0x6c44f8831072a) (w 0xe8440b885f192e 0xc4c45143939922 0x227c41885ff0c0a 0x205c42f8c970036))) (q (q (w 0x2ea189cc910742 0xc4c18a40bb893a 0x2f3a189c01b113e 0x96424d85df080e) (w 0x164462f89e30bee 0x304468843158bfe 0x2252252c259086f 0x10dc67287111266)) (q (w 0x325c00d889f094a 0xe8440b83a30f9a 0xe4434483970f5a 0x10de18983931922) (w 0x15cc2c387531135 0x1b2418a88a3086e 0xdd434483fd0766 0xe4c18983810722))))) (q (q (q (q (w 0xa4442f83a1102e 0x325c00d889f1062 0xffc615401b9922 0x20e2189c9170a9a) (w 0x11521c9c8411446 0x11ec37243fd9612 0x26dc06b84b10786 0x1c0431b863513b6)) (q (w 0x27c206bc3d10a7e 0x21aa1e1ca870336 0x1c3a21bc8b9039a 0xeca23dc1810306) (w 0x383c43044a591de 0x12d46a587ce89f7 0xcfc421447d88fa 0x5e442a450390b2))) (q (q (w 0xcfc3934591915a 0x164e41f886d11b6 0x16622d2cd8d10c5 0xa922e5c2110b92) (w 0x239404e45db857e 0x17962038474813b 0x349a309c17f0a79 0x2df42d9461f8cc6)) (q (w 0x347c363826713b6 0x19241c08c7f0c6b 0x107c13b85b68cc7 0x25b41b68a0a84ef) (w 0x19d647683b48cd3 0x234334836b06e6 0x1fc69281ae86d7 0xdae15f836a8cd3)))) (q (q (q (w 0xdfa30fc61f18fd 0xafc2eb46899746 0x7b453746af93e6 0x1c343178d968d6b) (w 0x1f3c6a589008db3 0x13438546e58ede 0x1c3604682bf0a7a 0x1c4668c808d1a69)) (q (w 0x209238fc33d17d9 0x93412247478742 0x2d405b83b70baa 0x105433986c70e5e) (w 0x263468f86ab1236 0x235c46f8d0b054e 0x167468c8c6108ce 0x5fc45788c5100e))) (q (q (w 0x9c13384690ef2 0x2de6c78d0904ea 0x5b4126c07f12d9 0x7b461482fd0f72) (w 0x2dc4cf81971a16 0x363c1338275004e 0x1de40bf88af1a12 0x105412240b788d2)) (q (w 0x201c4c680b50baa 0x19cc3bc8d1f118a 0x246c39786c70d56 0x10fa05acc61054e) (w 0x23144038c6100da 0x16cc20987470ef2 0x3464684859d1b1e 0x19ce1d08d8e848b)))))) (q (q (q (q (q (w 0x19cc01383a31b99 0x16e42ea8739128a 0x1ee46c78d0b048a 0x1d4e23488d70a5a) (w 0x2d448d83490515 0x18a446d40b5854e 0x1b3c3938335069a 0x9142dc85d50e72)) (q (w 0x34242ce80b504ce 0x346417e817f115e 0x2dc3a940b598c2 0x115420480b50f36) (w 0x26844f687b9183e 0x342c17e852d0a4a 0x79c6e640b791ae 0x1ce42a386b5128a))) (q (q (w 0x170c2ea84f7079a 0x2bc463086630b72 0x5fc68482cf0ef2 0x79e68c88d705fa) (w 0xe7c614871f107d 0x318405a87b903c6 0x363c203840908d2 0x198a05ac2fd02fe)) (q (w 0x1de463084730b86 0x78e68c88d71a12 0x23402686ef0519 0x5fc4628881100e) (w 0x3440f487d8848b 0x2d40f18c1f048a 0x5fc68c81e71b2a 0x325a05ac8d705fa)))) (q (q (q (w 0x36b41cf8ab71b12 0x2dcc32188cd0702 0x175c2ea85b915fa 0x30a403f804d0e72) (w 0x117406887790202 0x235c05b80b508aa 0x231444088071b1e 0x2d668582fd02fe)) (q (w 0x31841c086350769 0x11b42028d190ef2 0x16f417e846708b6 0x5fc68580b51a12) (w 0x287a05acd8f0e8e 0x175446b40b7867e 0x1924068c5b90b7a 0x1b3c4f983b50702))) (q (q (w 0x342429e870b0e0a 0x19cc013851d05fa 0x22ec4b881cd115e 0x34468441e3816a) (w 0x1c144f9864901a3 0x19cc01382fd0a7a 0x2d445d8971039a 0x363c0f187b9072e)) (q (w 0x10c07b86d883cf 0x1e6c0f5816102ba 0x6b429f80ff028e 0x260c4df83350ef2) (w 0x1cdc4688669128a 0x16f406888d70e72 0x342451586490b72 0x734339802705fa))))) (q (q (q (q (w 0xe5c05a88bb12e2 0x14346c781e30f72 0x3de68581e7115e 0xe8401382fd1a15) (w 0x27cc06841479b1e 0x2d445d853d0e0a 0x3460a380f70a2e 0x11640f1c6eb1841)) (q (w 0x22bc6848d8f0e22 0x9c28b80b51176 0x79e6c7852701ee 0x9166c783a101a2) (w 0x342a145c39f0b25 0x22ec1228381132a 0x3dc0a38517016a 0xa361c08994848b))) (q (q (w 0x3dc28b80b51176 0x93c1c642fd828e 0x235c2ea85d7051e 0xf34180818f1c4e) (w 0x12a41da83b70a66 0x191436789f30856 0x34438587050b66 0xd9c68482fd0a7a)) (q (w 0x22ec46288071b1e 0x51c07b8517016a 0x79a068cd0b048a 0x145c05a88bb051a) (w 0x16f4685814701ee 0xcfc50a41e79a12 0xe7c46d883f0c26 0x363c388843b04e6)))) (q (q (q (w 0x145c05a88bb115e 0x23940138d0b028e 0x3dc2de85b30856 0x363c0f385271a12) (w 0x30a44a18710828f 0x171432284a90746 0x22bc6848d8f072a 0x3dc28b80b51176)) (q (w 0x3440a382db004e 0x3dc4f6862883cf 0x79c16c825d1916 0xa2a068c0d1028e) (w 0x51c46b80d1130e 0x2d445d8d8f004e 0x363c1d080f70a2e 0xb3c45240b582fe))) (q (q (w 0x18f41148a5e81a3 0xe441ca86d881ef 0xc9c11c41479b1e 0x15420bfc03104a6) (w 0x239c22585b10ade 0x192432285b30c3a 0x1b641af82710b8a 0x79e6848d8f028e)) (q (w 0x22a2122c1c50f05 0x382c5318bef1792 0x22c430788a50b72 0x9146ca835b059e) (w 0xdd461480a9015e 0x1e40138d8f0746 0x20cc19a82df1a16 0x98460888ad001a))))))))) (q (q (q (q (q (q (q (q (w 0xbd400881e704b2 0x3424183867302fe 0x22a20bfc0b50c5e 0x2a5c1108d4b1552) (w 0x22920f3c833168e 0x79c0dc8e0b1346 0x2bc122843b1b2a 0x1e433980271852)) (q (w 0x2d431788331a16 0xa2e60888ac83cf 0x5fe6c7839f02fd 0xa364bc831b13b1) (w 0x7b43b78ddf1149 0x15045e042fd83d6 0x132c17e81130946 0x3654385815902be))) (q (q (w 0x21d4453871f009a 0x20cc0bf80790fea 0x27ec61480b50c5e 0x215c17a830b1746) (w 0x342c15f8029005e 0x912014c673004e 0x103c5274245867a 0x225217ec15902ba)) (q (w 0x15bc5f7811d17fa 0x28744588551067e 0x1ce42e985730c4a 0xa402687f70472) (w 0x21d445382fd0372 0x9146ca817f0fea 0x1e416f88331852 0x22b415f830b0426)))) (q (q (q (w 0x342c05a862f1866 0xbd40898673004e 0x2e8c32285c30b72 0xa6684885713f6) (w 0x2a5c0dc819d09f5 0x16431388b1067e 0x4fc3fb891900be 0x170c01480ff005e)) (q (w 0x36540bf8d090c8a 0x18bc4198c29048a 0x1e468582df016a 0xbd41858ba313f6) (w 0x2f40ae402990ae 0xcfc0f3405982be 0x239448888ad1162 0x2a40578cad00b2))) (q (q (w 0x4407780e701c2 0x9146ca8029001a 0x1e43398d091852 0x20cc0bf82df1a16) (w 0xe8c05a862f10ae 0xa66c7837d1b1e 0x8041cf87571a95 0x59407f837f04f2)) (q (w 0x18bc684896d11e6 0x1e43398027016a 0x3443b740bd8052 0x7247058d9501a3) (w 0x2d431780ef838a 0x363a08ecc291a16 0x354c4bc40bd817a 0xbc3ab8d4b13e2))))) (q (q (q (q (w 0x1fd4453818f1326 0x17c0c2883300f2 0xe7c05e826706fe 0x2d43178d8f06ce) (w 0x342c15f8c290052 0x17e08e8673004e 0x1a8c13482870ba9 0x6bc06980570cb6)) (q (w 0x282c363802511d6 0xe0463f897913b2 0x474026873900be 0x16746c78367057e) (w 0x1fd443a88a71a12 0x19cc01380b50c5e 0x966148d0b00f2 0x32fa02fc0630279))) (q (q (w 0x99c2a88a0b0566 0x51c02f85b30b5e 0x1e433980270702 0x17e68485bd1a16) (w 0x12a461a87550155 0x19cc02f86491866 0x18bc01288ad0b7a 0x9608e8d09016a)) (q (w 0x44057845f0151 0x17e3398025001a 0xa9c48c82671959 0x1b1c454891b155e) (w 0x2d1c3938d4b0442 0x440578d0913e2 0x1c7c6ca8025001a 0x22b415f8c291066)))) (q (q (q (w 0x9c05a862f00be 0x18e68580790ce6 0x3fc6a584ed00b1 0x2ac276891c8157) (w 0x162055c0ff1a96 0x32b406f80e51222 0x2ac479826706fe 0x3654458828d0702)) (q (w 0x18c38f8335067e 0x34246c7839f1066 0x2a4614802900f2 0x940068011015e) (w 0x18bc02f88ad057e 0x19cc0138d0b016a 0x1664cf88a48053 0x6e40e28e0b1b2a))) (q (q (w 0x3400880af0052 0x2d43178c29004a 0x363c1d18d0b0ce6 0x16f42ea88ac804b) (w 0x10fc20985b30b72 0xa605a862f1a12 0x17e0e38c0b151d 0x13ec705852d1149)) (q (w 0x2ae06380c480c7 0x13ec70589b31149 0x295431440bd8372 0x342c1db833f1162) (w 0x2d43178101017a 0x322c08080bd1986 0x97405a862f115a 0x316159867305b2)))))) (q (q (q (q (q (w 0x234063c45d1a31 0x22941678d950e3e 0x342c6148027018a 0x18bc08080bd0566) (w 0x31633982db016a 0x239c00880650d11 0x19142d884a91286 0x9c42e28b9f19c6)) (q (w 0x34246c782db018a 0x2d431788330ce6 0x29a429e88a480cb 0x3464046804d0e16) (w 0x18bc3fa8875114e 0x30a43398027016a 0x145c1598d0b0202 0x192461984a90eaa))) (q (q (w 0x342405e80650b7a 0x19605a862f0202 0x23450582670051 0x276c6148673004e) (w 0xed436589f30d8e 0x18bc6c783971c1e 0xe041598101016a 0x352a062cd0b00ca)) (q (w 0x16e41918a5f12ea 0x28942d88d950bce 0x1544194856704ce 0x9c2ae82210daa) (w 0x9644198c290ce6 0x62448d814704ba 0x1b2c4f986c711d2 0x363c1cb8e0f076a)))) (q (q (q (w 0xacc08080b50c5e 0x342468580650702 0xcfc5c988b081a7 0x17a467e87091b2a) (w 0x45423e84b70996 0x34c454896307ca 0x51c4198c29079e 0xed436389b70312)) (q (w 0x18bc6c783971c1e 0xe041598101016a 0x31468c8d0b00ca 0x16c42dc80f681a7) (w 0x99c6ca8cad144a 0x22a411086d50652 0x3464069856f0aa2 0x1b2c48d89f3018a))) (q (q (w 0x97412883b50d8e 0xe5c0a38e0f04b2 0x363c15980650702 0x30a433980271a12) (w 0x18bc4198d0b0202 0x25343b74065816a 0x9944ba80431a96 0x182c31240c586b6)) (q (w 0x335c10482811b2e 0xc8c19b833b05c2 0x22546a58c79138a 0x1fd443a88a712ea) (w 0x2a14031862f1066 0x34e3178d9706b2 0x9940e480430edd 0x34a021c35b018a))))) (q (q (q (q (w 0x170c11440c596b2 0x34e1ac8c310c16 0xafc2ae85510189 0x304445680cb1b2a) (w 0x8840808c2900ca 0x20cc6858673004e 0x363c68480b50c5e 0x23447a8cf2818b)) (q (w 0x382c02c40df8442 0x244455640598372 0x1dbc07bc4531286 0x346402c89c500fe) (w 0x352c19185e701be 0x3141ad8975112a 0x22b415f80cb1b2a 0x4046148d091822))) (q (q (w 0x9c11080651a16 0x2d431788330ce6 0x244458a83cc818b 0x113420e8409013a) (w 0xc8206fc43b0aba 0x4f6081811d867a 0x251415483af0361 0x179c2b1871d0cce)) (q (w 0x5fe11083230642 0x352c0cec4ed098d 0x3464046817f01fe 0x15cc09e8d9501be) (w 0x30a40128d09018a 0x9c1108d0b0202 0x2d431788330ce6 0x40c0ce8d94818b)))) (q (q (q (w 0x40461480ff1a96 0x4f605a862f1066 0x34c07b835b1b2d 0x1fc06f876f16b2) (w 0x382c68281b11a32 0x18bc6848d8f114a 0x943398027016a 0x15742a881011852)) (q (w 0x4f406286bf139a 0x37e0e487b2804b 0x37c3b782cf0049 0x31435f89cd027a) (w 0x9c0808c291a16 0x9605a862f0ce6 0x5fe456845f1a31 0x36540e280cb1a0a))) (q (q (w 0x4f406f876f004a 0x30a406286bf139a 0x9c1108d0b0202 0x2d431788330ce6) (w 0x3414393817e804b 0x19cc0138c890ede 0x18bc68581011852 0x309445640c5816a)) (q (w 0x229432488d30b72 0x13ec7058063072e 0x27cc4e686c7018a 0xc8435e86bf0312) (w 0x1940808d091b1e 0xcfc33980270442 0x2d431788331a16 0x72470580d0818b))))))) (q (q (q (q (q (q (w 0x1fc4d2836281a3 0x15d4145413d857a 0x117c383417f8ae6 0x2d220cec5bd08ca) (w 0x1dbc0ce88ad057e 0x5fc110833f027a 0x3140818d9501a2 0x15742a880251162)) (q (w 0x30a433980271a12 0x18bc4198d0b0202 0x1762012c065016a 0x148c04487f318a2) (w 0x23ac3d78521062e 0x2d24363839707f2 0x21d4453872711a2 0x31624a82bf0fea))) (q (q (w 0x22c45c98a850db1 0x31419e833f1b2a 0x34246c785171456 0x342c6148673004e) (w 0x2d431781011c16 0xfe437840c58996 0x175c19b833f0676 0x1b3c4f983b718fe)) (q (w 0x31429e870b0e0a 0x342c15f88a90fea 0x4047058673004e 0x22c2062c0b50c5e) (w 0x36543b78d1901ee 0x1fc0468335067e 0x1b3c02683b71636 0x14fc2b0870b0ae6)))) (q (q (q (w 0x21d44538e0b018a 0xafc0808c290fea 0x9433980271a16 0x31605a862f1066) (w 0x22c42fd828d1351 0x2dcc57e86430702 0x1fc4cf84550a86 0x120207bc2cf0ede)) (q (w 0x99c4d086e509d6 0x3dc68c80290cc6 0x1bbc39c85d50b72 0xb3c3b7807f009a) (w 0x30a43fa8875114e 0x342c15f8d090202 0x944548673004e 0x18bc06288a51066))) (q (q (w 0x31c3b74029816a 0x1c7c64480c7811a 0xa46ca8103067a 0xafc41981011852) (w 0x229433980271a16 0xa605a862f018a 0x18c6ca81f10edd 0x40461481c50392)) (q (w 0x18bc06288a51a16 0x19ac00e4063816a 0xb3c338868d0ede 0x1a1c10d8337050a) (w 0x27c44bc88f31b2a 0x229c38f8b8d138a 0x30a405a862f0fea 0x9c68582bf0202))))) (q (q (q (q (w 0x1fc063401d8ce6 0x19cc01380b50c5e 0x72063c1011852 0x40461488951a96) (w 0x31c03180291066 0x2d431780c5114a 0x127c5148ab6803b 0x2d9c3b780ff1342)) (q (w 0xb3c26384810982 0x31c38f8d95003a 0x229403180290996 0x19cc01382bf018a) (w 0x20cc68581011852 0x2d431780251152 0x32fc0a38c20803b 0x7445685bd1c4e))) (q (q (w 0x18bc68480251152 0x16ba00ec065016a 0x32fc2a88b57088a 0x16f47138c21028e) (w 0x9600e80651a12 0xf34304835b0c55 0x32b42b988b11222 0x23a468c856513de)) (q (w 0x1a94363808d04ce 0x51c7078c7f13b2 0x34246c78381072e 0x365415f801d079e) (w 0x19cc01382210196 0x9445681011852 0x2d431788331a16 0x183c19f8d448053)))) (q (q (q (w 0x13cc58a40639162 0x22b402c80630c96 0x16610988a90aa2 0x18c021871d15ad) (w 0x2340688039009a 0x84c02c8d1907de 0x1fd443a88a71a12 0xafc00e83cf00ca)) (q (w 0x9c11080cb1b2a 0x22b40808c290ce6 0xa44198d0b004a 0xa605a862f1152) (w 0x2412021cb591b2d 0xcfc4f7871d01a2 0x365415f801d079e 0x19cc01382210196))) (q (q (w 0x9445681011852 0x2d431788331a16 0x165c069804280b3 0x15446848d8f0052) (w 0x9c11080cb1b2a 0x22b40808c290ce6 0x22c44198d0b004a 0x2d431788a900b2)) (q (w 0x2082014c01d07fe 0xafc1db86c713b6 0x352c2a9870880b3 0x16468c83e512c6) (w 0xedc3638189136e 0xf3c41981011852 0x9445682bf003a 0x9c68580b50c5e)))))) (q (q (q (q (q (w 0x166014855d0ce6 0x342c08080ef1851 0x1dba031c0b50c5e 0x1bbc4104065859e) (w 0x21d4453808d009a 0xf3c0808c290fea 0x9445682bf003a 0x342c0318673004e)) (q (w 0x1b62012c0b50c5e 0x26846838b931456 0x36546848d8f09f2 0x16419f88b1067a) (w 0x18bc4198d0b00c6 0x9468c83dd016a 0x10a062c01d0052 0x341c5c986290ad2))) (q (q (w 0x10c2658aa28087 0x258c6a580c5114a 0x22c40128d1907ca 0xcd419e833f1b2a) (w 0xa42ae806300b2 0x363c419801d079e 0x30a405a862f1a12 0x175a00ecd0b0202)) (q (w 0xe7c00e40258e72 0x1d3c2f1401d9b1e 0x1bac32440298e3a 0xf440e383568087) (w 0x1f440e285a480b3 0x33b2031cde30f26 0x2d6599846303de 0x1f02062cdc51171)))) (q (q (q (w 0x6e453d895f0306 0x34604687d2818f 0x12d2069c455105d 0x1132077c4d10212) (w 0x4bc26440f78852 0x1f2a080c3e50912 0x243c393412f8f42 0x6765e68726828f)) (q (w 0x79e1ca826f06fd 0xafc61285a30da9 0x7c628b8cf883df 0x1df2114c08d0099) (w 0x9ca128c2bd00fe 0x2c5a137c43b09be 0x2e12138c2c91a4a 0x12ca139c37f0742))) (q (q (w 0x1292140c89d1ba6 0xa2e3e7886109f6 0x1d9a16cc39f13d5 0x4cc3d487c7037a) (w 0x6f62be8a8a8267 0xe8c70586331be9 0x1dd2170c9eb0a6a 0x7140e48797059e)) (q (w 0x21a44f583a30faa 0xb2a17ac2e118f6 0x1ebc0e781d300ca 0xe8c05e430790c2) (w 0xbd43198307072e 0x2f64f582e118f6 0x2bea17ac5ff0be5 0xf1c70f43078796))))) (q (q (q (q (w 0xc9e0e2871e8637 0x2b1209ec1c90279 0x155c0ab43578792 0x9460e4825082af) (w 0x17a1d7c1c70d15 0x734386405f8282 0x116616086688897 0x29d223ec36b147d)) (q (w 0x1844086448189b6 0x12560e48dee821b 0x9c2275c45b0b3d 0xaf433a42718392) (w 0x17640d744ed80fe 0x12cc6a0861889e7 0x29842fd85f689f7 0x3424140879708ee))) (q (q (w 0x4fa140c8d5095e 0xaf448040dd81ba 0x126406785a08a43 0x285c0a4831f05fe) (w 0x19fc26a81090686 0x26dc3a286fb0d82 0x15062c5854e8a4f 0x27aa2a8cb450965)) (q (w 0x15d462c45538746 0x2fea2b2c2210ac3 0x2fec63d4569899e 0xe541c88bfe8afb) (w 0x10d42e6837e8b27 0x164c3238c170176 0x278c53e854f0b06 0x12bc68489d50bfe)))) (q (q (q (w 0x132c6c1859f93d6 0x191c21a8c168b43 0x16242c983cd0b47 0x8e22d2c5ff0b16) (w 0x9f418a856f0016 0xe844b985cd0802 0x2ec21a837f079a 0x12bc16c8647182e)) (q (w 0x167c24d85a50bfe 0x34244f589d50a9e 0x1bec36785368b9b 0x164c1ad819b0966) (w 0x317c19a85cd0702 0x167c2a7849b0b4a 0x11dc2d08d8313aa 0x12bc05e82d91a12))) (q (q (w 0x6c21adc9eb0aa6 0x25dc6c145379116 0x1f0a1adcd0906b6 0xbec0ab459f945e) (w 0x185c30c83b307f2 0xad415f890b0d8e 0x2fbc34288eb03ee 0x234682885313e2)) (q (w 0x45462945a1822a 0x178e2c986468b9b 0x12da1ebc55f07ad 0x7ea1ebc3d701b6) (w 0x1c241c480510042 0xecc5c68ae118f2 0x8636789450d82 0x33ac171800307ad)))))))) (q (q (q (q (w 0x195c36f87410d62 0xbec1c582090cbe 0x1c241d983b70486 0x23ac4c786c718f2) (w 0xf5e19f81150d0a 0x134c1c5824309f5 0x1b1c1eb83b3076e 0x388c47586fb0e9e)) (q (w 0x5b440480211002 0x1121ebc115067e 0xecc022c3b705f6 0x388c57088eb0d8e) (w 0x34da269c1151002 0x157e013872708be 0xa0467c82cf18f5 0x1b344db890b1306))) (q (q (w 0x2f42af86c70d92 0x9c64487750c22 0xcfc2a98c2f022a 0xd6c68e82d9161e) (w 0xf5c269850d0742 0x2f468485e1111a 0x2c3c19f89eb06ce 0x30bc1ad8d1d05b2)) (q (w 0x21f446087ff0aa6 0x1cd42d042818c66 0x2fbc110821b056a 0x9c046885313e2) (w 0x2f426981730742 0x347419f89eb06ce 0x154c617811506b6 0x23043ff82d9161e)))) (q (q (w 0x14521ebc2810c66 0xb8c28f841508fe 0x82427d86b30e92 0xe241c582430d22) (w 0x1d3c36383b3076e 0x388c47586fb0dfa 0x5b440480211002 0x230443e828107ae)) (w 0x34242f086330ffe 0xcfc4f58367017a 0x30bc08a835b1a3a 0xa0616c8b0f0aa6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(13,14362787926),(14,242),(16,589388002770738417019819339684221330645021),(18,237502095753264),(19,1425454),(20,130568453148416927244681254),(32,2312442301262406305528384630046738),(33,1062972670852169884),(34,435578046327256215135172838504428099338268),(35,8966185102140568354862),(36,92368641532038),(38,71946493676246668789299004826024402958),(42,55497419007053436558225097851637645378),(44,255044967790932804961032200217),(47,614047579331280521680648347670),(49,123155906756641),(50,123705326518288),(54,455997149169681028619376549083360660693006),(56,136904768463029),(57,9187577554025263595719),(59,435806883542358030672054009992),(73,91278068836016347458822161),(76,279798327561762288056119066655),(78,1121528814138654798),(79,207265526022248),(85,8117414166479464726673),(86,963870386419859607),(90,1121520015696437393),(91,36572404367797585294180384),(92,8376914973098698934052083774783519),(93,121510397894811),(94,1916961),(95,4169432588352093552672),(96,1616822506151526422),(98,8855446079355061403737),(99,67707963308071667656384545),(101,34154552728566677006180377),(102,708186330525489717430808944659),(104,8486213898727913283599),(105,1013426476605358134),(107,155185875094005305429340175007896974917655),(110,7896026205551422775430),(111,10551830369978246414353),(119,12618009843414642122777),(123,113813212414094),(126,534854175943384603354314457224),(128,8966158069548157690003),(131,289712427268365146958739079202),(134,1035928528602734689),(137,14765433011),(140,118477903405421912725274630),(142,11437274089914821189654),(145,1035945575864393792),(149,133605495595214),(151,7600770210677578539041),(153,86871888756769),(156,1094492921246490777),(158,2398328957002448101393),(161,136905372663886),(163,299616552525263421529146122272),(166,1121528264315601077),(168,19647110820264355939172366),(169,1121529911569744025),(171,277330306866150144393750085666),(181,85765866643483),(183,711654509138894875),(184,8486497688185728516296),(186,117570471175457090184601610),(189,1825580289944514897476308764278790),(191,8670762414705407221850),(195,102265185861787),(196,3383607),(202,15200626059232449781792),(203,123708950962329),(205,963870386419859479),(206,279794095989347741577211330592),(218,255039526444008785631066185753),(221,86871888822305),(222,128653330227233),(224,436899193714614286),(232,8855139800492855271457),(234,85771571437601),(237,123155504037921),(241,1062972672194347164),(243,842270998464249995),(244,123709554942097),(247,7464674486501718575143607777812527),(248,12987503189936136970272),(253,282270278373146871828672757766),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(267,194621209395299),(270,14412967397604026600971711826637241687059987329807450839924758),(274,1040450275608092807),(275,10847144907794660253702),(276,71946493708433412669367604883407241247),(277,1044962122311000233),(282,1058472916629209118),(284,819750800968704134),(285,1035929631336022183),(286,1035923583082487942),(287,1035927981531652230),(290,2398324455051618361358),(291,98968060395688),(294,14508844018487257410519057),(296,31132238202052500856758289),(301,102266997989522),(308,10994736881380184383498),(309,8265136759850902552728),(310,5030631863957386563715866889134251),(311,1121528812796502220),(312,34156139256653302219358225),(313,71637488802727365671534746),(315,1058470171138973835),(317,837765199746654346),(318,1053937981860438154),(319,130305752514731),(320,128654806573143),(325,47758325664285805351485462),(326,1318505194271295110744755803512846),(328,14362001441),(333,10552379826725038841878),(335,12323397936960294281230),(349,13577348635934796931113),(354,11806461178465904492561),(357,15704719384),(359,15100747921),(364,1917111),(365,131953275027600),(366,1013430876934234263),(368,15704268833),(369,11289920815357093109778),(370,972895730301067431),(371,132506251927705),(377,837769598330101906),(378,136905506963666),(379,8596691680844430311456),(382,66800678634040638034854036),(385,3579082699059637731350),(387,1094506666551681237),(393,8966176093294126792882),(394,1121529914052722857),(395,8296213649545309759541139105619982),(397,118210990121095),(402,38219077857660543034895253730585075744),(403,2398324453952106733582),(404,2398324453952576544793),(408,1099008064873668765),(424,1121528812863611038),(425,65288746528717261354746001),(427,75264598469620858474914005),(429,128654806810711),(432,136351858475160),(433,11806208971939372072977),(434,136351858401432),(437,34155069282443334821085215),(444,9150422813659485626426),(454,247606446115881701997610811420),(455,237501021880352),(457,931005871429744064899861381174),(471,436899197472727065),(478,188030850195478),(481,41210408755645505995344900270057578510),(482,14942313105852063088706),(489,851282595698516124),(490,12027664488512367419398),(492,12027736550504451858438),(502,133605830877365),(507,891425031574052344718489354278),(509,1085496717980836013),(510,133606502310095),(514,132506923368636),(523,1504261105521385486),(524,1008919576698273825),(525,12175328519691929477130),(530,9187573055922724602068),(534,129207784546474),(539,1080987063387693087),(540,29319698108421941600968726),(549,18777373921610477701906416211834716191),(554,15101231311),(556,34156139112519972201644049),(567,130307766091982),(568,1008919579853389968),(572,12618036865563303231567),(573,8855279414832968810608),(574,18777373877036474857614573520034168858),(576,36574175444388092030746649),(578,118211795427475),(582,26297162157915291007500302),(586,34155069282441684479819793),(594,19647258430245742634549270),(606,3514711),(609,7969961829224621981831),(617,136127403441329788554374123135845559140378),(623,136903762043084),(628,708176662587380121594640662619),(629,1085496718450770145),(630,19647258389713345988214801),(632,11142342353119804121105),(633,529526884168629542562048714466553277685786),(634,9187573055373639557289),(635,123709622419609),(637,511841506800300719987525046715560516452374),(640,1117015867454570648),(641,1116994966062047287),(642,9150593986187239162008),(656,19646778751849431402987537),(659,849263441162063704976221536281),(661,1013431426757140633),(667,2914918847612801171470),(672,1121524965713928361),(677,136355885244595),(679,15705358563),(680,4462429720892452689616495507144726),(681,1917087),(682,29922832695026112912244742),(687,792352354940826584312032198688),(688,36574175471421784959795225),(690,36574175471421784959868953),(692,36574286124867380379582496),(693,1085494518957547689),(696,4665484102188652763256395961466894),(700,119311173255368),(701,14430052502),(702,579423642696090921864501067808),(703,13282196222757367775272),(704,72540862307588775084417062),(706,1544765462204956694),(712,1080966172666748955),(713,124807254859944),(714,14765629628),(716,9150670557827942449320),(719,819742001720664094),(720,164715941464694302614419720960129257177119),(721,1121530463942975676),(722,75264598438096210973327547),(730,1121529913650462902),(733,61146942257474661218891842470466355266),(741,1117025214175510701),(742,103366957998188231465033759),(743,1860102650487037974),(748,529526884168629542562048714466003387629583),(749,11142342363015744405542),(753,1099003118413635752),(754,1080987070435524752),(766,1675403390463148084),(774,1067474071389175989),(783,4169450585156269498400),(784,131957033476281),(790,2398346975798534291481),(792,1117005969499996217),(796,684582329947250705),(805,1058470171474780360),(806,9150404799260976144438),(807,14351864145614343323654),(808,8671005660219421343883),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,2312442300355490579888528234397714),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,529900602323420393603804086286),(818,86445058993852977741291542),(819,3547439),(822,3318025),(824,3481873),(828,3318037),(829,1121529913650028701),(830,3449113),(831,3547417),(832,14206428078128464511811598),(833,128658296324187),(838,14499591230488700059682),(839,14647165183078376472610),(840,14794739135668052885538),(841,8966090515553747280019),(842,3187015),(843,136905506881720),(845,1099011914909532372),(846,3186987),(847,1121529909959033000),(850,19647258394225192691089440),(852,3481903),(854,4169432561411038691342),(855,1914091971019284527),(856,3186995),(859,968361341193633856),(860,2892087),(861,1400645875545718798),(864,3547447),(865,14955153735230604675867090717352615951),(866,711649014735487006),(871,3547457),(872,3252579),(873,86748544669725463517855769),(874,11142297321521979711530),(875,8560329705972183711912),(877,3252585),(881,3187019),(883,111229292818681574258958384),(886,134156593627341),(889,121510196502728),(890,1085496717980852429),(892,118761685926023),(895,1035908187906162790),(900,11437373169657520209951),(903,1080944184179867760),(906,1040450275608019079),(907,2941263),(908,9150593953745940783137),(912,702641815480746012),(914,8264961087019841667105),(915,11806425149669892284448),(916,9150675060877478756552),(917,14430126281),(918,1053922586415644778),(921,136905507045596),(922,4316799350066922192914),(927,222109201236019),(929,8670987639222433071242),(936,129757137559723),(938,16174973135),(943,13826089098),(944,1585333595798167584),(949,12618117929806504124441),(960,968361341193633816),(975,10551893412126692392977),(977,133606502006965),(981,7600761162795520892959),(986,8523368657784717566090),(991,176479200444464),(992,66496823744058005491163275),(1006,36574175493945280184918033),(1007,74962367014719950362837190),(1009,819735405792378934),(1011,837749804301860922),(1013,80273610948672),(1015,927840490828922958),(1017,14315123807345938333762),(1019,80273610948698),(1021,1008886590141939808),(1022,4169450585156269506592),(1024,26296202859679909463449626),(1026,4464634531228745654297),(1031,931005871208383140415272714336),(1034,1657386792527601681),(1036,8855446047466539458593),(1037,972895730300936330),(1038,972895730905047175),(1039,2150183023526277184971203076702218),(1040,1504245710949048351),(1041,6288141257870824840332470433357874),(1043,12483739702),(1060,8265105217604838694970),(1065,195611453197918226425913270294),(1094,15705161806),(1096,10551929459065653248025),(1124,8855486620552029077654),(1134,13097638680886774136866),(1137,113813011112078),(1138,132506923507916),(1139,121509860958346),(1140,3383655),(1141,3383583),(1142,1445673074652561422),(1145,14508844018487257410486286),(1147,9150621011627119288416),(1148,9150621011629736509529),(1149,69518842983037269615321177),(1150,3088695),(1151,9150666047626010296409),(1153,6420237140058287759494),(1155,2941215),(1157,3449209),(1158,3088705),(1160,136903761952921),(1161,8264979067335235330075),(1162,1117015867454554264),(1163,1094503917638443206),(1164,119311441690777),(1165,3383599),(1167,36574175471427282584993817),(1168,4464634536726706454560),(1169,1585320401054474271),(1170,1044962121035997319),(1171,157786428866592),(1172,29319845682374531277381654),(1173,16644522104),(1174,136355549880488),(1175,12483543070),(1176,123709890961623),(1178,36573843430029008950460454),(1179,16107651184),(1180,15436562534),(1181,36574286084320138245832736),(1182,3481959),(1183,1040449725315334286),(1184,36574286156377732552261664),(1185,14228775057),(1186,3547423),(1188,1080949679992873053),(1189,16643981371),(1190,14508844000472858901004305),(1191,15033909344),(1192,16107044923),(1193,15033172027),(1194,3431504268708924350478),(1195,968386083359498375),(1196,1523819),(1197,10552240204141474078734),(1198,977397681265098894),(1199,123155906691105),(1200,1094477525801844870),(1201,932354531118497878),(1202,11437526296992653131814),(1203,4169450606599632339014),(1204,36574286196933771651383344),(1205,1085493968262193286),(1206,14508844018487257410519054),(1207,10551974489564368805902),(1209,16375980203),(1211,136905506832562),(1212,19647258394216945615552526),(1213,103914385440826),(1214,1121530462130905259),(1216,6752269527285920596103),(1217,3514721),(1218,2892097),(1220,3481935),(1221,3514703),(1223,3449143),(1224,113647623771502378138214455),(1225,707150362641645626),(1227,15101305039),(1228,123709555335328),(1229,151046518514938761147261861910),(1230,123709622444185),(1231,123708950970521),(1232,15101305032),(1235,1396217593001721878),(1236,36574286084320138514333728),(1237,11843201539279130247199),(1238,19647073926779507122053142),(1240,3449175),(1242,26599578080260235488083990),(1243,3383639),(1244,3088727),(1245,10588822942266880737311),(1246,16376365261),(1248,230905025986608),(1249,86748544669726013273866272),(1250,14508844000472858901004302),(1252,9150593984536427307062),(1253,2892119),(1254,3514655),(1255,1117015865104793657),(1256,124527476532683174983434272),(1258,136905506963634),(1259,1094504467595583658),(1261,3383631),(1262,29319698108436786014584863),(1263,16175079645),(1264,1013431424407961654),(1265,136905507012824),(1266,2744607),(1267,1085494517078286505),(1268,2941271),(1269,1917114),(1270,1810649),(1271,13208413754460270542886),(1272,19647110820264355939139598),(1273,3481969),(1274,133605831188693),(1275,1013428126947156118),(1276,129206173802669),(1278,136351858475181),(1279,1035877396009836583),(1280,1035927975893524519),(1281,9187573055373639614631),(1282,2028404384168011861222355525255174),(1283,1693488165703065656),(1284,13872496542762679066649),(1286,36573843362457421347078166),(1288,1116976274834137143),(1289,34155733468816078933450784),(1292,13208332681418425950255),(1293,16376365229),(1294,129207784038539),(1296,96718529974000387191210001),(1297,13872496541113814548536),(1298,132506923581610),(1299,299615645646426766220542205984),(1302,134156593750236),(1305,19647258430258388293386262),(1306,1693488158186602552),(1308,1080959577744744497),(1309,131951059410991),(1310,3023191),(1312,1094498418939256982),(1313,8486470663288824971398),(1314,972895730905194646),(1315,1013428127551529110),(1316,3449191),(1317,1040449725315760270),(1318,118211594215559),(1320,1531950),(1321,121510464995478),(1322,1777852),(1323,123709622509772),(1324,968389382498336903),(1325,136904298930380),(1326,616567590700050082070049243310),(1328,13872496542762007986201),(1331,9187577558973267247304),(1332,16175079636),(1333,15638102220),(1334,1042418959786412277015595376678),(1336,15839469781),(1337,53199119357155448965939336),(1339,133605831123122),(1340,819738700904136727),(1341,123155906789409),(1342,136905573990569),(1343,118211594494102),(1344,6715263390866586460175),(1345,6715398548333900587023),(1347,136351656902713),(1348,1121529913046376658),(1350,29319808829440772280672285),(1353,14462706746241732370438),(1354,1099011915513651410),(1355,16926990841650492131688462),(1356,123709554925713),(1357,1099010266179010764),(1358,8855450584058294812829),(1359,968390481808662663),(1360,188572754444320),(1361,3579064714900315308054),(1362,3579064684661128249358),(1363,19647221536757595215470614),(1365,129207784562893),(1368,3579064710502537543712),(1369,1094503917571096746),(1370,101250895091998261088796686),(1371,2398346971400487747601),(1372,16926990841650492131721238),(1373,977397131509285006),(1374,31133049944360137064308750),(1375,8486475169637500305608),(1376,134156191015117),(1377,121510599155912),(1379,13208413754460270772294),(1380,3579064684661128249366),(1381,26599578080272879938953242),(1382,1117015863091470423),(1383,133605092925618),(1384,614085967264501865862003212471),(1385,1117015867252736089),(1386,118761685926089),(1388,968387729405624455),(1389,134156593365165),(1390,132506252411040),(1391,36573843362462369485094944),(1392,10551929453568162258970),(1393,9150666051479267909830),(1394,932356186828955787),(1395,133605830910133),(1398,8486322008206566809616),(1399,1040455771153162409),(1401,1121529913046130869),(1404,1094498968694874259),(1407,132505715441850),(1408,29319845682389375690997777),(1409,3579082724901046706193),(1410,1945606172422299662),(1411,106397794988027802290487310),(1412,133606502310101),(1413,132506990280809),(1414,134156258123976),(1415,15704965174),(1416,1040450275608510671),(1417,111229477362712642614861927),(1418,1121528264047395029),(1419,10551893412126692425745),(1420,9150666051479267508390),(1422,9187573055923462873301),(1423,233653805088816),(1424,9187559541275551695048),(1425,1053937981860438159),(1426,299615645461891771489036132384),(1428,123615100291544634567647238),(1429,57126209611323005865492512),(1430,819708462119526431),(1433,123709890822301),(1434,4868332964280395761704454691864623),(1435,134155184070813),(1437,65289853522512868277403784),(1438,202326045237352),(1439,1085496717980844236),(1443,34154552733070276633559054),(1444,4169432570757491589152),(1445,132506923532469),(1446,123160135106716),(1447,8707921672960638042284),(1448,29319845722916825407553565),(1450,75264229273503114548084790),(1451,129758144512206),(1452,129207784399021),(1453,100957333674372041009610824),(1454,1117015867454570701),(1455,972895731106177177),(1456,14832697501),(1457,129755795390621),(1460,1085494518957662409),(1461,34156139337732941200875552),(1462,1094498968695120058),(1464,132506990485680),(1466,1094504467595583690),(1467,16107626608),(1468,133605831139541),(1469,133605830860978),(1471,133605831155925),(1472,10551785325185745502233),(1473,127008761258150),(1475,65289927304997659861041304),(1476,1121529911972421813),(1477,112736502093620529255030818),(1478,10551929453568162258958),(1479,1094503917571219669),(1480,851282596369686674),(1482,15906537672),(1483,932356186829086859),(1484,119311374639250),(1485,8523368657784717525126),(1486,1544788004408139807),(1488,10551947455322220896270),(1490,571996609764109550677863374870),(1491,67707778714526292569571424),(1492,98416425255046),(1493,1053956125748215946),(1494,8966135548799832473746),(1496,8523413684433464967302),(1497,96723215973969593341706272),(1498,968391031765778567),(1500,1040450824827379878),(1501,1040455773166624934),(1502,1040449725651321031),(1503,69823804979453883109982342),(1504,1099001468609331356),(1505,8855274904080005603375),(1506,11031603344631304355874),(1507,977399330801049742),(1512,127008760782983),(1513,1040450275608436886),(1514,963870386017198219),(1515,8486511180284925698087),(1517,123709890879645),(1518,510087517066008437640422227994),(1519,927828394320977935),(1520,1504258906229694478),(1522,255042247670909137507758366745),(1523,12617969311018801094687),(1524,279805581116675472230868787222),(1525,73450914551752541345202310),(1527,26296202859679909463449614),(1529,927828388952268815),(1531,8892389113697934983342),(1532,98967590600768),(1533,36574286124867380446691360),(1535,124806650757288),(1536,1094503917571063974),(1537,1035945567341568064),(1538,1094503917638443174),(1539,121510397894802),(1540,129207784300717),(1541,1116976276981891161),(1542,36574175471427282584936465),(1543,13577312604388730609711),(1544,132506923630768),(1546,73450730012249808406995078),(1547,136905507045564),(1548,7600878270131204579382),(1549,1099010266178748588),(1550,65289927304997658451706002),(1551,15101231249),(1552,15839330492),(1554,111225640025577860217970735),(1555,8966158070098450620623),(1557,1094498967956816050),(1559,15704768542),(1561,134156593750204),(1562,16174973073),(1563,134155184021661),(1564,1094503917571219657),(1565,129207381893308),(1566,235851754438688),(1567,7563984821014233341967),(1569,7600878300365559554063),(1571,1008925627905581208),(1572,98967590600871),(1573,131957033582760),(1574,9150548930945954291766),(1575,13872496542763753201720),(1578,13208413754460270772262),(1579,8486430102296889712670),(1580,4464580488031405129753),(1581,98967590625448),(1582,8486430115490425069607),(1583,136905507012792),(1586,963853886832238615),(1587,1008905284121591904),(1590,1008893188151312417),(1593,9150620988537844391975),(1594,12322780866295170981919),(1595,100949106358957323512569887),(1596,11437373169657520111647),(1597,15705309280),(1599,11806425149670160719904),(1601,968367938397724810),(1602,23878056036510077672480790),(1604,2398328957001978265617),(1605,1080965627274182828),(1608,14362820694),(1609,10551749296938616569873),(1612,2373324208112046637570627813646370),(1613,747805852612901954708832616486),(1614,1585333595798052896),(1616,123617129618052973334986786),(1618,1040455772965273766),(1619,4169432570757491458065),(1620,1585386372356120607),(1621,8523413693231168536719),(1622,129206509478058),(1623,1085496716705767594),(1625,123705595469969),(1627,1657386792259166225),(1628,1094492369276207272),(1629,1121529914053157089),(1632,3579082717203257491488),(1634,1022632166377712273343293677590),(1635,10588723865274101784601),(1637,132506923532405),(1639,11142189240628413808657),(1640,136905506914492),(1641,1121529913650503862),(1643,122406174417886809864421391),(1644,133605428469948),(1645,9039999101135031689382),(1649,129206173704365),(1652,1094503917570941109),(1653,113652751966364216383176756),(1655,11806461178467179749408),(1657,108202661326189092844003375),(1658,9187573052623585460403),(1660,12987052816778924843040),(1661,1116946039942357079),(1662,26296534923593984359268377),(1663,75264635291046463315312792),(1664,279800745413397015364444094489),(1665,133606368092367),(1666,10551893420373096783894),(1667,136903694655641),(1668,1982698),(1670,1121523313022820406),(1678,1916992),(1679,23878683284360327426474001),(1680,9150404794861318774800),(1681,792356585258722879859044245536),(1683,1657386792527601711),(1685,1080949679992332315),(1688,247606446115881701447854997532),(1689,130881457393759491199328270),(1691,16108044400),(1692,15704752156),(1693,11806208971939774726173),(1694,1916995),(1695,12483428368),(1697,1523776),(1699,1085497268139008167),(1701,963870381855465495),(1704,240186664156269352916145717279),(1706,8117346603139205382289),(1708,102265185853575),(1709,102264380407942),(1710,6863008500583537827867),(1712,55617266144289887205113992),(1713,8117382631936224346265),(1715,113643491624268673533354039),(1716,132506923270320),(1720,7600743172038122463310),(1721,1121530463137374361),(1723,1022419930287661190),(1724,65288783422209257534333078),(1726,98967926169768),(1727,931005871798895159290219675704),(1728,130304208887976),(1729,16644915320),(1730,15705358438),(1731,7600896314764337471503),(1733,75264635291042613279785112),(1736,711652310518341665),(1737,12483493912),(1739,98967590600794),(1740,8855473044873370263623),(1741,9150422813660022513722),(1742,1094503917571096749),(1744,1008919576832491553),(1746,616567590146598210915469172888),(1747,8892389113697733558444),(1751,1040450275608486038),(1752,1058470170803527819),(1753,702640711069343769),(1754,8855121781696299016225),(1755,13825949774),(1756,8523373161384681005198),(1757,837701418608730139),(1758,837755296490446875),(1759,13577348635934461386769),(1760,34155991763778152501207072),(1763,10469466140),(1765,10551947454772330766350),(1768,1094498966211584147),(1770,8486466127797655748697),(1772,131953878524016),(1773,9150666047630171045977),(1774,9150593984536695742522),(1776,13208765039629923311714),(1778,837753100084658209),(1779,74962256293718157952106630),(1780,8671005660219421368459),(1782,1499200),(1785,1013430876934234265),(1787,1035914782559707169),(1788,5829828728713110102049),(1789,102265185378337),(1790,1085496712611577990),(1791,1013428127551553696),(1792,1661864000654606384),(1795,118761685377159),(1798,1008919575892967457),(1800,968372336846889098),(1801,123155906248737),(1802,1044962120432033961),(1805,71335294236807155785498762),(1808,1916987),(1809,16926990787607296603275286),(1810,65289927079803932852248712),(1811,132506923376816),(1814,86441110935733452277014553),(1815,1302574),(1816,6715299469140554866704),(1817,123708548530192),(1819,8855473083357954695207),(1820,72544035498842526474166311),(1821,34348054096390127696811677979410665516806558728220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc1e885a1044d 0x17f4171800301b6 0x1d043598699099a 0x197c348868d09f6) (w 0x23ac36383b70486 0x388c57083890716 0x1fd408a828b1002 0x1d3c37d818f114e)) (q (w 0x36e19f88750042 0x1b1c475879f00c9 0x31ec32c83890766 0x13ec53084cf0f22) (w 0x229c3fa81150e6a 0x21d4010874f0df6 0x34242f08367067e 0x22c1c48a0480cb))) (q (q (w 0xcfc0328a971466 0x229c43a87f5022a 0x27ac15c8a5080cb 0x2e321ebcd1d0517) (w 0x1b1c0fd88eb0116 0x81c1c583b31466 0x294220ac169022a 0x4544f884cd811a)) (q (w 0xf5c03244fb867e 0x59c0b4841509f6 0x2f468485e101b6 0x2c3c19f89eb06ce) (w 0x30bc1ad8d1d05b2 0x19614088750aa6 0x168415a80d90e69 0x88410d89f117de)))) (q (q (q (w 0xe84013808d10a6 0xd9c05e806509a6 0xd6c68e833f13d6 0x2c3c2a98c2f022a) (w 0xa0445387f505b2 0x2e34361870880cb 0x157c36388eb0312 0xe840138c890ede)) (q (w 0x27ac1b380bd09a6 0x4541ad8d1d067e 0xb645878553185e 0xa0445388750fea) (w 0x31ea06cc065111a 0x32243b7845d0ec2 0x1c2c032888d022a 0xcfc14088750042))) (q (q (w 0x347416c8b0f06b6 0x178405e89eb06ce 0x154c61780d91a12 0x2942010c9eb14a2) (w 0x15741e081570e4e 0x1d042a785fd13d6 0x92c2fd865f0bea 0x17843a2861b0c32)) (q (w 0x19605e83b71a12 0x9c06cc3a113d5 0x196418e82a301b7 0xa2c0b4cd090bc2) (w 0x6240d681af0216 0xe241c5806511d6 0x19605e83b3076e 0xa0649f84cd1119))))) (q (q (q (q (w 0x17ec2fa854f13d6 0x6bc30c80ff00f2 0x1b24475890b035a 0x6c05e80650d8e) (w 0x19668482d90042 0x1944608633114d 0x19616c8e21161e 0x1a643938003044d)) (q (w 0xe2c34681570cb2 0x155c1fc824b0712 0x185c18f83b3076e 0x23ac485898f0d8e) (w 0xe0d68e230d0a 0x6bc07f80790501 0x6c4f580bd035a 0xc72113c2d90042))) (q (q (w 0x196434687271526 0x155c1fc824b02ae 0xc30b810b0222 0xecc1c58389076e) (w 0x259408582e28007 0x1ac434882431c46 0x125c2fe873b0e7a 0xe241c580030ab6)) (q (w 0x263c36383b3076e 0x89c34288eb1216 0x2f468485e10aba 0x27ac1b382d9161e) (w 0x884528400380ca 0x55e22f876880cb 0x2342ec8363111a 0x1afc4e681af01b6)))) (q (q (q (w 0x196469b806512ca 0x155c12585750cae 0xedc30b83890716 0x178436387450766) (w 0x27ac1b38b0f017a 0x153c2fa85fb1b0a 0x36e68482d90006 0x5a42aa85570ac5)) (q (w 0x294415182b9010a 0xb6458783890716 0x22320b4c9eb06ce 0x9c04682278eaa) (w 0x185c2ba8d370742 0xecc121c6c91216 0x27ac56780bd02d2 0x153c2fa85fb1b0a))) (q (q (w 0x342416c80210036 0x5a412183b682d3 0x23ac0c488e9035e 0x2f4085811101b6) (w 0x361458789eb159e 0xc2a785f50bf6 0x342416c80210036 0x36c0328e2281b7)) (q (w 0x27ac58780031b0a 0x1fd2001c2d9017a 0xe00187ff0c66 0x19616c833f161d) (w 0xc4f583a3185d 0x554262400380ca 0x68c0d280fb0296 0x1740308a4b0256)))))) (q (q (q (q (q (w 0x2c4206dc20500d2 0x19240958b611772 0x9f410882970472 0x35dc1bf80db0022) (w 0x17dc2fc86070a9e 0xb64010801b159e 0x27ac68483970742 0x292c095864681b7)) (q (w 0x2d820a5c54f0bd6 0x9320aac12b11c6 0x7ac3ba8169857a 0x5540d181a501f6) (w 0x1a402e814b16f6 0x79c1bf8b2304ce 0x36c244872d0306 0x2b3c05e83a1004e))) (q (q (w 0x342416c80210036 0x1dd207dc9eb072e 0x1b1c1e6836308d6 0x6bc69b88eb0b8e) (w 0x23043ff808d08fa 0x27ac69c83970c92 0x288403f88ec8297 0x52c44689430eea)) (q (w 0x2b3c05e83a1004e 0x19468480210036 0x18cc4f582d9161e 0x52e0018553185e) (w 0xb2c08184db1591 0x2d84296831b18f6 0x2f431980fb0296 0xb6458780210036)))) (q (q (q (w 0xc69c8553185e 0xb2c081805e81f7 0x2d84296831b18f6 0x11418f405f8a2e) (w 0x1a14475898f0d8e 0x40c31681ad1c46 0x52e03c8ad8808b 0x131c26589c3035e)) (q (w 0x34e430883e700be 0x229c02282cb0252 0x27ac1b380fb0fea 0xc5878553185e) (w 0x8400d80bd00ca 0x13340d7405f85b2 0x1dbc2328a9e834b 0x9c23e83631a6e))) (q (q (w 0x69447586c701b2 0x6c567805f111a 0x1141658d090042 0xd9c07d87f5114e) (w 0x2c3c2a98c2f13d6 0x2f4032800305b2 0x7ac0b4876e80bf 0x17403081550346)) (q (w 0x122413387f700d2 0x264c06d802706fe 0x114165805f0742 0xe5c07d87f5114e) (w 0x2c3c61783671a72 0x194001855313d6 0xb64010801b017a 0x164a001cd1d1a12))))) (q (q (q (q (w 0x1162a789eb1c2a 0x11466885311781 0x317c25c84df09ca 0x25dc2a785a513c6) (w 0x27ac6c189d50bfe 0x8400d8acf0006 0x306a001cd0905b2 0x25cc095843504de)) (q (w 0x6c2ff8cd1182e 0xdfc68482d90042 0x1164f5800302ca 0x4ac1398b231495) (w 0x191c32289730a9e 0xb64010801b0bea 0x5941d0837f1a12 0x15f202ec9eb0006))) (q (q (w 0x2c4402fc4cb1262 0x145c2fd854f0bd6 0x206a06ccd090256 0x2f441f2800b1b72) (w 0x17a06dcbbf1776 0x381c106405f8a2e 0x308207dcb2300c2 0x30820b4c06911c6)) (q (w 0x17c07d81691756 0x18ec06c85f90912 0x8400d80bd0256 0xe841bf8d0905b2) (w 0x34740228d8300ca 0x17ec4f5800302ca 0x238c5ca405f80ba 0x3fc4b584c681b3)))) (q (q (q (w 0x2f46c2822110a6 0xb64010801b159e 0x17ac26040fb9a12 0x6c07d856b07c2) (w 0x101c68482d90042 0x26469b85c7079a 0x9f400580d9111a 0x9cc14b8d811646)) (q (w 0x174303805f0c92 0x30bc0228d8300ca 0xe8c13380271a3a 0x2b3c05e837f0742) (w 0x59468480210036 0xb6458789eb0006 0x1754049876e808b 0x1b2c48d89f31286))) (q (q (w 0x2f415f8c7f0d8e 0xb64010801b159e 0x9c68e83811a12 0xe8c617816d1156) (w 0x27ac02283971a72 0x1d5469b405d8006 0x8400d8acf00ba 0x1dba02ecd0905b2)) (q (w 0x2b3c6c28251186a 0x2c3c68480210036 0x34e40b6838105b2 0x11468e8003072e) (w 0x32741ec405f93d6 0x1574534882118f6 0xc5c08886e100be 0x23ac4ed89831a0a))))))) (q (q (q (q (q (q (w 0x1941d986c70d9a 0x2b3c05e83151b06 0x2c3c68480210036 0x1fd468e838105b2) (w 0xe5c69c816d10ea 0x30bc0468003008a 0x1b1a02fc9eb0746 0xafc63f828d0172)) (q (w 0x2234046805f1a6e 0x30bc0b688ab00ba 0xc05e80130746 0xe541c082d9161e) (w 0x34741cb8d390722 0x17601389eb008a 0xafc046828d0171 0x317a032cc7f0d8e))) (q (q (w 0xcd419f8d830b4a 0x317a049c9eb1a12 0x36e204cc5a51c2a 0x86440d8b4700f2) (w 0x132c3da80f68173 0x15cc2c6861b079a 0x2646c180b90ade 0x22344b180db0126)) (q (w 0x6c5678d8500ca 0xb645878d090042 0x30bc0b68d971156 0xe5c69c805d0746) (w 0x242c1c883950006 0x27ac68e8c7f0d92 0x2f40228381004e 0x153c4ea8d8280bb)))) (q (q (q (w 0x27cc02e855d03de 0x31fc36386cb1236 0xb6458780bd1a12 0x22ac0138d1d0702) (w 0x34e41d18c2f02da 0xc4f58045072e 0x34dc02f822680bb 0x30bc0b68d9700ba)) (q (w 0x8400d8acf0746 0xe540018d0905b2 0x1141cb8d390722 0x27ac1d0802713d6) (w 0x1161178cda8007 0x213202ec16b1b75 0x37dc45a405f9bca 0x24e2df8b5680cb))) (q (q (w 0x2663c881031065 0x6340c3805b034d 0x161c6a3856c80b7 0x221c0bc88468173) (w 0x36f40d740bd8f96 0xbc42fc40fb92b6 0xbe40fd41698912 0x61e21b87d682f3)) (q (w 0x3344399829d048d 0x23dc407418d93aa 0x21ba0d2c8b9117a 0x167c3ed41e78e32) (w 0x89e281882883df 0x20f4435833f11b1 0x1f4c62787da8487 0x24e0498b3e849b))))) (q (q (q (q (w 0x21bc3c4891f10d5 0x3032128c86310ce 0x1dfc3eb875d0686 0x1f443e987c30fb6) (w 0x334414e873284df 0x1f5c164875c84e7 0x234447427d8f8e 0x47c07842818fae)) (q (w 0xa2e3038c3681e3 0x2a6a02dc05b0341 0x2eec6c241a1937a 0x682146c2190442) (w 0x7400185ef14d2 0xe5c6d989a88343 0x19242fd8d1d0702 0x295c60f84310c86))) (q (q (w 0xd0c26e84cb1262 0xbb458784e70596 0x360c4f5801d0006 0x265c095429789ca) (w 0x3fc51942a3803a 0x360c1c084c5067e 0x1ccc32485ef1a3a 0xbb458782df0c86)) (q (w 0xc15185470372 0xc5614b801d13d6 0xf3430283750c8d 0xf0626083ff062f) (w 0x10c41e084830341 0xc14b82a3062a 0x28020d0c01d13d6 0xc7414bc2210d06)))) (q (q (q (w 0xcfc1d986c70312 0xe8421280271b06 0x2da468e8381037a 0xf343238b371536) (w 0xb7c24185ef0be2 0x7400182ed161e 0x6f60d08c7b13d6 0xbb4587833f1a39)) (q (w 0xc564f5801d0006 0xe8c617882114a1 0xc5418f86bd1312 0x100c44689e31b06) (w 0xbb458782df07b6 0x13041e784c501fe 0x744f58003037a 0x744f58003062e))) (q (q (w 0x27ac1ba8002837b 0x2c420dec1bd0b2a 0x14f218ac54f0be2 0x15ec07f83230d72) (w 0xbb458782df079a 0x4ac18a8b790a2e 0x68463d82e1037a 0x10bc00e89eb0006)) (q (w 0xa345284317837a 0x6f40958315062e 0x7400182ed161e 0xdd452a41bd93d6) (w 0xa360de89eb0006 0xc1768297161d 0x16da14bc9eb003a 0x27ba176c5af1b02)))))) (q (q (q (q (q (w 0x223a18ac4410e2e 0x4543e943179b32 0x2bfc4f143d79072 0x100e2c783c7003a) (w 0x1bcc008825b12ed 0x25f421d85b311ce 0x30cc2de81430d2e 0x100c4f589ed0bfe)) (q (w 0x33a4669425b803a 0x100e10980710b2e 0x27ac2018b610739 0x27e220ac01d04b6) (w 0x25cc4eb8a671586 0x17fc4f5825b082a 0x2c5220ac641003a 0x2f04251849d152a))) (q (q (w 0x27ac5b089a1082a 0x105600e85ff04b6 0x10542c4825b1895 0x742ff89e314fa) (w 0x1dc212dc415080e 0x7543d8886303a6 0x1056206869683ab 0x56a212caf30b69)) (q (w 0xbb20f2c03f03ca 0x3042b14425884a 0x3b407589768183 0x7744a9805e81d7) (w 0x25da02fcd431b26 0xecc16f86c70b9e 0x350c084805f19fa 0xcd41aa8d93104e)))) (q (q (q (w 0x24442658cd10702 0x29f426f8c9114b6 0x17fc39989eb0b86 0x28ca076c25b003a) (w 0x4246a1805f067a 0x32446688381104e 0x126c6c9897705be 0x3b462f840d079a)) (q (w 0x29f448884df14b6 0x17fc39989eb0b86 0x26d21aac25b003a 0xec1e789670b22) (w 0x34fc6f482050136 0x2f940828db7156e 0x350c02f8027125e 0xe9417783a7065e))) (q (q (w 0x25dc6c9893906aa 0x98c2a483cd0936 0x15cc206858b04ae 0x32440768c5f1b4a) (w 0x132c48884df14b6 0x33441c085b914fa 0x27ac2e185bd0bfe 0x3b612d801d0e66)) (q (w 0xc3c03884150805 0x27ac2de80ed0d3e 0x96c139873319a2 0x15e42fb4071803a) (w 0x30aa076c6070226 0x416076824717fe 0x4c00780151ab5 0x2f9c60c83d68027))))) (q (q (q (q (w 0x12c462b84b30962 0x14fc4e5847884b7 0xf5e038892a86ab 0x2d841e685c70c91) (w 0x10361cb81ba8807 0x7205ac4690169 0x295c54c42e985d2 0x31341c9441588c6)) (q (w 0x20c1608abc886f 0x119660b801c8107 0x72234cc1f0eb1 0xc440ad446b8d36) (w 0x17dc00e431182c2 0x5b40b787a688fb 0x26820b5c16b1096 0x17fc53e416f8b12))) (q (q (w 0x133616f80028973 0x29a2269c5e10039 0x224227dc5bd1612 0x140e2a886d30a22) (w 0xf5c49c8c25126d 0x7243b145159a86 0x7243b7451f9056 0x15d43b9455590c2)) (q (w 0x3574419455b8ef6 0x7425c869e8abb 0xf3c3ef81228abf 0x15be70085d48ad7) (w 0x15e63ed84d50efd 0x22f2097c12f10b9 0x75c3ce877b059e 0x30520e7c1cf03a6)))) (q (q (q (w 0xf2c3aa41d3801a 0x12e4187869e8afb 0x1312187ccd10d2e 0x2e0a270c48309c2) (w 0x15341f08c391036 0x165e2978cd88b1f 0x30ea246c5130919 0x9cc187459f872e)) (q (w 0x117422d8a3a861f 0x1a5c52d8cfe8b43 0x1f0a0a9c5ff02a6 0xb9c31c451f8a3e) (w 0xb9c3ac45a58ece 0x16962d281c50392 0x2e6c1f2841f172d 0x2e3c61c83cc8b7f))) (q (q (w 0xaf403f804c8b8f 0x176624d815a8b9f 0x179e3bb807f0fad 0x1c22f4cc010039) (w 0x17fc2d145ef873e 0x17f61d380628b47 0x182e0938bb51285 0x3582307c3a712bd)) (q (w 0x128c055434f869e 0xa644a180f902b6 0xf7c27e40ab94e6 0x26041a9803b01f2) (w 0xd3c055800f045a 0xfc30583a714f6 0x17bc0dc860f0136 0x12842ec403b824e)))))))) (q (q (q (q (q (q (q (w 0x2ae20e82d88137 0x16f4093c9f91c35 0xe7c1d28457080a 0x14bc0b5422d8016) (w 0x183c69f8a2d09da 0xf3422d845f0c0a 0xe9c4978d43003a 0x8b405583a5004e)) (q (w 0x115c2028381073e 0x267c01d422d85b2 0xe94013434f8372 0x15d41efcdc106a7) (w 0x253c49b83d71272 0x132c1a78ded133a 0x8b4108892d124a 0x4d452c44a38bde))) (q (q (w 0x17bc48a85010936 0x171425183fd09fb 0x67c1ce44a385b2 0x295425380751ab2) (w 0x113c2a280ed074e 0x27b4005845d08aa 0x249449c4075880e 0xf7c076c5730aea)) (q (w 0x37b449b83d7129e 0x128c03a84fd069e 0x24da03ac22d0996 0x3b61eb822d01da) (w 0xf7a01dc03b0bf9 0xf5c4a780ed099e 0x32446f6822d126e 0xee03a881d0076)))) (q (q (q (w 0x16e41c087fd126d 0x150c3028b090c8e 0x11541d28a390372 0x37b401d845d1332) (w 0xee00e822d00ea 0xb3c07d807f1a7d 0xd346c9899f03da 0x1d615f83d71692)) (q (w 0x3b63238a1b0739 0x364a01dc39f0075 0x1a9c0af89b10ed6 0x86419585db0822) (w 0xf745c18937122e 0x171c23b80e31c4e 0x2ac2fc8c91079a 0xc6ce854d0202))) (q (q (w 0x24bc6a183d705de 0x267a055c39f074e 0xd942ba81470372 0x253c1998937066a) (w 0x24e4086823d0b96 0x25cc2fd86050156 0x9c13d82110526 0xbbc1eb8d43074a)) (q (w 0x99c1cf80710076 0x2ae01d8201003a 0x18140868455129d 0xe7c2a683d70076) (w 0x253a071c2ef0006 0x43406c80a908ba 0xf5c01d83a7074a 0xbbc00185b3073e))))) (q (q (q (q (w 0xec1cf80ab1ab6 0x153407185f7090e 0xec6ad82ef0006 0x265c4a740e3873e) (w 0x15341eb803b021a 0x3ee1cf82ef0006 0x190c4a7860508a9 0x38c2d380fb021a)) (q (w 0x356c17780030a9a 0x38e1cf83d70076 0x11544a780450219 0x16c41f685c5002a) (w 0xf5c07185f514ee 0x2ac6ad82ef0006 0x5600e803b073e 0x98c26a815f1b25))) (q (q (w 0x2bbc4db8c050962 0x1cbc23b84a1045e 0x17542f98c910ca2 0xf3c3028b7916fe) (w 0x24dc15f844d01b2 0xbb401385b90b7a 0xfb413b8a1d0b5e 0x741cf8d4307ae)) (q (w 0x11600a82d9083e 0x1ce42ba894500e9 0x16e42de8515126e 0x18469f85b30392) (w 0x350c1eb86511bd2 0x24bc5208939083e 0x253c1d283a7004e 0x541eb803b021a)))) (q (q (q (w 0xb6400e80450a9a 0x28f425b4015873e 0x17cc15f84770ba6 0x336c2b98c91004e) (w 0x30145dd83a5079e 0x33a4009822f1802 0x350c00a80ff0a9a 0x24dc2e285b9003a)) (q (w 0x1161cf82d90b7a 0x251406f845d1a7d 0x9c4978c250e72 0x4344a783a5074e) (w 0x16f449b80451272 0x5407f803b0b72 0xb641cf8d4307ae 0x4341fe894e808b))) (q (q (w 0x741cf83d70076 0x2ea46e84075808a 0x15345ba841f1ab6 0x7416c804500ea) (w 0x5600a839f0076 0xee3f581bf0e41 0x2c62022c6bb18f1 0x166a03ac56d04c2)) (q (w 0x151a055c41104c6 0x18fc2fb40d9933a 0x2440db40df9722 0x12fc5d6409182fa) (w 0x27b461340e39762 0x2afa07dc12b0eaa 0x784048410195aa 0x1ce03984c08123)))))) (q (q (q (q (q (w 0x20d43c98c591179 0xe542e48648821b 0xf601e80b282bf 0x195c27981670c9d) (w 0xd0c19040b38676 0x2d6c000841a82cf 0x15434a86e307b2 0x135c29185bb0fe6)) (q (w 0x260c29f853d193a 0x1b2c36689db13e6 0x70c3cf40018d8e 0x5f64f2841680ab) (w 0x67e26e84550f19 0x2c4a0f0c3a11b25 0x1e141108a6d0e62 0x8b63c4879d0aea))) (q (q (w 0x1d3c30a85fb1581 0x8f61c08648845f 0x307c3bf81c90eb1 0x1b3c11e83b5074e) (w 0x9c15f822d045e 0x295c26585c303c2 0x13943ce857509ba 0x1e240cf843b0256)) (q (w 0x137427187290f2a 0x29a43cc41e189ca 0x2d5a0f0c4dd03c2 0x137439485c30a9a) (w 0x13940cf843b03c2 0x67e14684e314ae 0x116c53484830201 0x39c19782f283c3)))) (q (q (q (w 0x120c08984c50782 0x3ec5348461159e 0x8b600e819f03c2 0x364a117c41f0519) (w 0x5bc4f1423d8746 0x14b42a3416f861e 0x9ee0dc81bb04ef 0xe7c5678483170d)) (q (w 0x67c6c9823d08aa 0x2b3c24a84688657 0x1e642628b8701fe 0x8f43bf8789045a) (w 0xc3c543832b0f1a 0x1e52195c19f0546 0x15cc2ba85c30626 0x2d24324854b0006))) (q (q (w 0x7cc1648397166e 0xcac2418c1f0eb2 0x9ec6c98789150e 0x8b43cc8547047a) (w 0x67c151830f0f3a 0x67e00e8d93073e 0x8b6040829f0f3d 0x8f628c851b0fe5)) (q (w 0x364413dc3a300bd 0x168c00e429f8f26 0xc4e2da801c8547 0x20ba14fc29f0f11) (w 0x432195c7630102 0x2f5c45a88b90aea 0x924154410d917a 0x1a144c7821b18f2))))) (q (q (q (q (w 0x67a124c6870d52 0x5b4711432f8206 0xd362fc801c8667 0x1e921a7cb711841) (w 0x2f0c19243659b96 0xf064bb801c864b 0x31921ecc12b0e65 0x301400e432f865e)) (q (w 0xc4b08d0887bf 0x721fec011001a 0xb3c0dd41d383a6 0x58a208ca7b0266) (w 0x986055859b04c2 0x7220bc7ab10b9 0x2040be441b8c02 0x7143ac405580aa))) (q (q (w 0x7243bf417d8eba 0x720bec17d03b2 0x17ec619446993ae 0xbae175801c892b) (w 0x72251c6030039 0x17d400e44a78c0e 0x138e2f9801c8963 0x72279c54d0039)) (q (w 0x17b400e44fd92c2 0x14562f8801c8a03 0x7228cc5eb0039 0x181400e451b8bfe) (w 0x120e241801c8a47 0x123a243c4870039 0x122400e448f8bc2 0xbc6178801c8913)))) (q (q (q (w 0x72177c2ef0039 0x1ccc00e4047808e 0x152e584801c8a8b 0x72183c3070039) (w 0x2de400e454d963a 0x168e48b801c8adb 0x7209cc1390039 0x29dc00e45af93ea)) (q (w 0x174e5ba801c8b6b 0x722ecc7df0039 0x1a4c00e45e196fe 0x17b65c7801c8bd7) (w 0x722f7c9d50039 0x2dec00e45f196da 0x17d662f801c8be7 0x722fbcb890039))) (q (q (w 0x2b9c00e45f9975a 0x17fe668801c8bfb 0x72300c6970039 0x334c00e43ed87da) (w 0x181652e801c8c07 0x72303cab30039 0x2a5400e460b99b6 0x184e6d2801c8c1f)) (q (w 0x7230aca030039 0x2be400e435786ae 0x18ae567801c8c3b 0x72095c12b0039) (w 0x29b400e462f8cf6 0x18e667a801c8c6b 0x7227ac4f50039 0xbd400e46419972))))))) (q (q (q (q (q (q (w 0x19464f1801c85eb 0x7232fccbb0039 0x2a2400e415582aa 0x9ce139801c8cc7) (w 0x72075c0eb0039 0x13ec00e46698d3e 0xa2e145801c89f7 0x720c6c18d0039)) (q (w 0x5a400e44b98972 0x416082801c82d3 0x722b5c56b0039 0x3ec00e4425884a) (w 0x165e2cb801c81f7 0x722c7c58f0039 0x171c00e415382a6 0x37e06f801c8b8f))) (q (q (w 0x72071c0e30039 0x138400e430f861e 0x19ae681801c89c3 0x72339cbeb0039) (w 0x5bc00e41e183c2 0x19d63d1801c82df 0x1d9a00ec3d90039 0xcfc1eb43d99a42)) (q (w 0x389c46c467b904e 0xe32341c2b3057e 0xed4693828f0166 0x1c14367894513e6) (w 0x202c19b833b0e16 0xafc19f88c71106 0x15fc14386d48d13 0xfe41e287230412)))) (q (q (q (w 0x1aa469385d7084e 0x231c441880b13e6 0x30c0b143c5857e 0x30e0f580f9034e) (w 0x30c3dd838b0165 0x1b2c34383b50702 0x14f42658517078a 0x90c15f86891246)) (q (w 0x117c4e781e70922 0xcec19a845d1286 0x220c4058a11066e 0xc640f7833f118e) (w 0x30e1c084948167 0x14120d3ccfb1149 0x2f8441c43c5878e 0x109e1d1882687f3))) (q (q (w 0x1f8441b85cf1055 0x2a0c1b24491905a 0x115c22f8b610ec6 0x2fc15f882a86cb) (w 0x127430788390aea 0x12443b189430a46 0x1c2c4a28365107a 0xd9628b82a10a7a)) (q (w 0x1c044178c431a65 0x2cb429e83650e16 0x1f0c4208833161e 0x11bc19843658a2e) (w 0x1e141ac840916aa 0x54c328851b0f4a 0xd940e083af0896 0x20b43f088370a6a))))) (q (q (q (q (w 0x10bc4f685170f86 0x20ac00d8c43105e 0xfe20a9c8330256 0xffc3b1806d0b46) (w 0xafc60f87a50812 0x2784292852d1342 0x6c4158153106a 0x20dc4178c430256)) (q (w 0x20cc3198b0f0fc2 0x27425c8c4a80db 0x20d41b28d0d0ca2 0x2c3c036843b132e) (w 0x1b621789ed1066 0x109c16787251055 0x1f0c0e2882a82a7 0x147c0a98785084e))) (q (q (w 0x12ac17e4153884e 0x30d464542fd8796 0x24341c943318192 0x17b44158a870766) (w 0x20f42cb83070702 0x31340a9846d183e 0x2a6420a80b51966 0x20ac5438502860f)) (q (w 0x54c3e1819b0a5a 0x313400d87851082 0x295a1b2c833084e 0x2c4441c43f9889e) (w 0xb245a485750906 0xfe422d8455107a 0x20ac543876302a6 0xd96420830706ca)))) (q (q (q (w 0x20a21fcc48308a9 0x2cda227c6370742 0x1b24485852d146a 0x2a1c4068363104e) (w 0x54c419844f1056 0xc1c3b184cb1082 0x11be5ed8546889f 0x188c164833505ed)) (q (w 0x115424f883d0c4e 0xbde0a98b1108b6 0x8b647589db0459 0x6c1e8865f1071) (w 0x29a42a681e08923 0x14ac237449589ca 0xd9406cc1ed01b2 0x13dc1cb859486cb))) (q (q (w 0x14b441384ab8a8e 0x13dc227827689ef 0x13cc2c584248a07 0xf3c41c84130b46) (w 0x20ec2208be1087e 0x20434380551312 0x6c0cd80d30f3e 0x14b42a384e509de)) (q (w 0x109c3e181530a06 0x1e1441983070ec6 0x8b4363405589ee 0xe84406836301a7) (w 0xe84406422d82a6 0x20bc116819b1912 0x1f0c1b2844f150e 0xc1c3b18827084e)))))) (q (q (q (q (q (w 0x8b602a81ed1056 0x110c25b850f1065 0x1a1434389b11312 0x124400d819b0f3e) (w 0x54c417832b092a 0xc1c3b184270f86 0x116c116805503da 0xbdc1ab8454845b)) (q (w 0xd1469842f789ca 0x32242908ab70692 0xe8440682f70336 0x54c3f0883706ca) (w 0xd9c21387c3031e 0x20ac1838763104e 0x8b402a81ed0f0a 0x2ecc06983c285ef))) (q (q (w 0x54c59b851b089e 0x20ac16481ed104e 0x109c3e1832b00aa 0x8b441e82f7105e) (w 0x1542a183070ec6 0xa5451289ea80ab 0x1b5a069c64902be 0x18fc1a782cd0bba)) (q (w 0x129c05c824701a6 0x73c3dd40b9869a 0x11a44f540d390de 0x77c69f41cf8b96) (w 0xe8c116cd43129e 0xbde2e4834e852b 0xbda183c29512bd 0xf3217bc30705aa)))) (q (q (q (w 0x148c17b84670a52 0xbde2e486490c8a 0x1724183c54b14d1 0x39c17e805e8657) (w 0x190c24e80df08fa 0xcac0ea8c350a46 0xbdc1ca839b06be 0x172410882150632)) (q (w 0xe5403840df8372 0x1e9c0eb884c81cf 0x39c06f41d59086 0x37e06f85c908ca) (w 0xbde1cd85c908c9 0x347400d833f0ad1 0x37c18c828d18f6 0x17ec324852d0a2e))) (q (q (w 0x360c2e4839b0c8a 0xdfc4a742fd85ee 0x1d7c4c1853d00ce 0xcfc1db86cd0eaa) (w 0x2c0422b885c868b 0x104c1a288630ece 0x2c043aa8892868b 0x14041a288bd0ef6)) (q (w 0x100c2098027144a 0xacc16a82cd1afa 0x85417e8d6919c6 0x165c17b80df0422) (w 0x1914324852d0a2e 0x1f1210ac5c90736 0x212c4268849151a 0xb3618c801b0f4e))))) (q (q (q (q (w 0x15cc16ac33f1281 0xf5c4f58d431822 0x192217bc36701be 0xbdc14c82fd83c6) (w 0xb5217bc2150b92 0x192442c82991616 0x37e06f85c902be 0x17244f5839503c5)) (q (w 0x57e17b80df042a 0x30cc30782990b95 0x10bc2998523093a 0xbdc10a80df02be) (w 0x210c1ca82fc81bf 0xbdc10a85c901be 0x37c073846481bf 0x25cc0e740df8b92))) (q (q (w 0x2b6c2e48299072a 0xe5403880df0bf6 0xcac06f85fb15b6 0x19142548a6881bf) (w 0x172406f83810c92 0x192432284a9169a 0x172410a80df0702 0x35417f865881bf)) (q (w 0x22f2073c31d0642 0x257a0afc86f1982 0x73e53d852f186a 0x78e3fd81cb002d) (w 0x8560058bbd1761 0x113217bc12d174d 0x29e05382b104fe 0xa3c12783010719)))) (q (q (q (w 0x349c3938c7f1b82 0x1c144f9870b0d9e 0xa1c134424f8a7e 0xbf628b853c851f) (w 0x254180cdf90ff5 0x26e430d432b92be 0x7ac3e043458966 0xb06160894c8693)) (q (w 0x16e41c081ef0add 0x9f4586864714ce 0x1ea213ec7d70f8e 0x9c3dd875b1442) (w 0x6c41d0816d1506 0x6e40f68665035a 0x17a407f8a670a8e 0x25143678037006a))) (q (q (w 0x173c528867a869f 0x21842aa876f076e 0xef41a787f5114e 0x1ce439786cf136e) (w 0x1121a7c0ff0baa 0x90c03f88cb0442 0x2c341d08a67008e 0x17a441e8777126e)) (q (w 0x2c32022c037006a 0x6c022834f0b72 0xe840538b0c808b 0x1141598a3b004e) (w 0x17a413e8037006a 0x11341e58423006a 0x4fc01b802f0016 0x301c24583c9093e))))))))) (q (q (q (q (q (q (q (q (w 0x5405680e91732 0x122c1e583c908ea 0x108c226404581d2 0x28b401780370016) (w 0x301c00a813f008a 0x3a4245849f0796 0x9c35787c6808b 0x24bc25983a10dee)) (q (w 0xc3c3ed84cf0aea 0x3fc3e987d70fa2 0x11e01b80350bd2 0x2ca053cb9d0965) (w 0x8844e28d51010a 0x29c6ed89c9057e 0x58a059c01b039a 0x1bec0f586c1134e))) (q (q (w 0x133c54684b30f52 0x2cc415886f0442 0x29a059c6370036 0x233c433827d899e) (w 0x3fc1d080270166 0xac00c80ad0036 0x7ac4bd805a8033 0x209c6ee82cd014e)) (q (w 0x3fc31b801907ae 0x122c250801b08ee 0x2b4022845d08be 0x4fc01b80350bd2) (w 0x2e64603830f002a 0xf2c211804701d2 0xdc226800b0916 0x11422e845f005e)))) (q (q (q (w 0x11dc00a813f0036 0x660748b99180e 0x22c4452827d10c1 0x16e42088a2680b7) (w 0xe843218b37004e 0xd42f488b5129e 0x22f445c8863006e 0xc3c02d8019139e)) (q (w 0x108c023849f01fe 0x1134005848b0796 0x117422f802f006e 0x6c5cc8c07008a) (w 0x11dc00a80e9027e 0x6424189428033 0x81422385b6808b 0x72c16040478402))) (q (q (w 0x1f3c3b788ad1402 0x1a1c58f8e3680b7 0x1e419581b1138a 0x8842ba86ac814f) (w 0x1f0c3e987d70fb6 0x16e451d8079014e 0x1842d98027014f 0x11c20f87550146)) (q (w 0x13cc5d840478906 0x3fc02340ad8b7e 0x4a4056804501d2 0x5400c84bb097e) (w 0xf342048650808f 0x240c20f85b30862 0x19a2054c4830152 0x2a4051820b041a))))) (q (q (q (q (w 0x11425d80e9008e 0x29a023c0190252 0x1842d980270152 0x83c20f87550146) (w 0x120c07480ff008e 0x12fc09480ad008a 0x11e00a80190976 0xdfc013816508b1)) (q (w 0x16e431b87e70742 0x1c3c2d884b10c7a 0x2ea43fb801703c6 0x1d543628201040a) (w 0x4a4023844d083e 0x6424184bf01d2 0x18dc02d4047808a 0x16e6368325129e))) (q (q (w 0xd841328b59001d 0xc4c02d85fd05b6 0x9942c9864480c3 0x14642d382db06c2) (w 0x9c328806100b6 0x17a4015804501fe 0x10243aa844d006a 0x12fc01780f7079a)) (q (w 0x5402381370906 0x16e00c84bb01d2 0x34fc49b8c0d1271 0x190c28b815f1b26) (w 0x14642d382b10566 0x1f7449b40618b5a 0xacc6c98d3f07ae 0x28e2d882b10b72)))) (q (q (q (w 0x316c2f983090ce9 0x28c13f82ad04ca 0x2a1c1b080611812 0x253c24187550ca2) (w 0x17a4015804518da 0xf34204844d006a 0x120c25f802f01ee 0x16c1d080190976)) (q (w 0x3a400a8047026e 0x1141468018808b 0x11e0e487ea808b 0x6602283f90031) (w 0x127400c849b05b9 0x4c4247404588aa 0x3cc1c382e301d2 0x33c34886770d66))) (q (q (w 0x92c14483050932 0x2ecc6778149063e 0x1bec367867f0d82 0x22f42598805068a) (w 0x1fe423b80ff159a 0x1e4c431833d1166 0x3a4257813b106a 0x1d5424d814280b7)) (q (w 0x2e6418740618876 0x16c07480a3980e 0x11400a8019095e 0x6c11782f680b7) (w 0x54022801900b6 0x2b4c55084b280b7 0x11423b80ff0036 0x18603080a7802a)))))) (q (q (q (q (q (w 0x16c03084bb0379 0x122c24f8a2c80c3 0x2a603080e9180e 0x107c05481311bf9) (w 0x18600c80e900c2 0x1f8c37f8be9004d 0x1adc5cd87810752 0x5407480ff0e1e)) (q (w 0x8bc25d80190262 0x2f5421140a980c2 0x122a056c0150152 0x299c05340b38796) (w 0x122c2f483c9093e 0xdc05980ad1576 0x2a409d8035014a 0x64074805b00c2))) (q (q (w 0x83c320405b802a 0x3a420f820d0416 0x6402d81250242 0x1862a9801880b7) (w 0x12dc00d405b80b6 0x11dc07f83cf097e 0xc08982f2814f 0xbcc5c8860c8153)) (q (w 0x174c10085b51b62 0x2b61e4860709e6 0x122c1e483f100c2 0x3a425f8037180e) (w 0xa01bc05b002a 0x8041028ba90b6e 0x2b92030c05b01d2 0x2ce00c805b006e)))) (q (q (q (w 0x2cc03080a50899 0xde01b805b0032 0x356a02dc4bd014d 0x18600c80e90746) (w 0xde01b804504f5 0x2a2022c0190242 0x11403040b38746 0xde01b8018808b)) (q (w 0x284226841f0165 0x111405680b280c3 0x301c1e4806107e2 0x11400580e90916) (w 0x5400c8037024a 0xde08481668033 0x1160df8115154d 0xef2030c63310e9))) (q (q (w 0x36ba050c873022a 0x137c059cb110032 0x18dc43a40e988a2 0x4ee1d08109908a) (w 0x4fe15983811ad1 0x50e19f83b719de 0xe045b08ccb05a9 0x177c6b48e270ae6)) (q (w 0x1bd42e3415f8b7a 0x6f6059816789e6 0x6f40dfc4f30125 0x32920dec06110fa) (w 0x31e416f82190b6a 0x1bd4441833f0e12 0x21c4279860510b6 0x1bdc360898918ea))))) (q (q (q (q (w 0x21cc08a83bd0df6 0xee409d8813037a 0x18443e83190776 0x72e1d187c8837b) (w 0xc0a0dec109037a 0x72a0f1ca5301fe 0x50c22d8877039a 0x10ec657809d1106)) (q (w 0x1c74084885b0d9e 0x8841dc83bf0ace 0x6f443d813b1026 0x21c463a81ca8417) (w 0x1c6c4c583bb0416 0xefc11085670212 0x21ec09d88130772 0xaf40ab420b837a))) (q (q (w 0xa9421e885b10e2 0x199c4c5820b04ce 0x8842b3871d0e36 0xeec1dc813b1026) (w 0x34f40de887b077e 0xefc1dc8a1882af 0xc840d581ca837b 0x55c43f82bf0552)) (q (w 0x2d443b41ab867e 0x10440e481cd0ed2 0x21c205ac85b0f92 0xee463a80a10166) (w 0x21ec4db89db0776 0x180a050c8e9037a 0x82e030887d0632 0xcdc19d8285103d)))) (q (q (q (w 0x1b5405a83b7076a 0x6f438e86cf0cce 0x21e41d1820b10f6 0xafc1b380050fda) (w 0x1840ab887f10b6 0x6ac39340b59026 0x1c7436786670d82 0xefc1dc8221158e)) (q (w 0x6f619f815710fe 0x195c2b9830512d1 0x21e410c821b07be 0x82e0ab887f0fda) (w 0xafc0d58b1f0d79 0x11a42dc815710fe 0x6ae40981bd10f6 0x1cbc18e82bb0081))) (q (q (w 0x6ac353891b131e 0x9a42dc869d0416 0x21e4133828508d2 0xd9c00380050fda) (w 0xcfc0ab887f057e 0x204c43e81bd10f6 0x1e2c1298d78800b 0x132c0a283df0dae)) (q (w 0x17ec30b86190ae6 0xc7407f82df0962 0x6e427983190642 0x175a003c98f1216) (w 0x1c10c83df0ae6 0x21fc353891b0e5e 0x5143c5404182ae 0x29c16f8161063e))))))) (q (q (q (q (q (q (w 0x17ec265860f0962 0x263c4d886170c36 0x6e427983191216 0x15cc05589c1014f) (w 0x8642f483df00ea 0xafc0028041054a 0x13cc19f815710fe 0x204c44181bd10f6)) (q (w 0x2ac053400590fa 0x17a41ef80750ae6 0xec436480070432 0x55c43f82bf000a) (w 0x6f443d84f3067e 0x1643e88131106 0x1e0ab85d710fd 0x10b42e380a10395))) (q (q (w 0xf7c10c85db04ce 0x246c4f980070ae6 0x141db86c70d96 0xcfc0de887b09e6) (w 0x216c15f80b51106 0x18443e815710fe 0x17a2002c4d31026 0x1408440078462)) (q (w 0x2cc2f080da800b 0x4ec002404189e6 0x18628b81e2800b 0x20b431b839f1089) (w 0x137a002c875000a 0x28628d830f0dda 0x24b2053c52d0955 0x170421084550836)))) (q (q (q (w 0x91c1768469085a 0xd342fc830d06fa 0x2c2d1825709c6 0x17a411b84f3001a) (w 0x18e427585d8816b 0x168c27983c90b6a 0xf3423085d881b7 0x2d406d848b0b1e)) (q (w 0x17a411b800b001a 0x17a411b84f30626 0x4265a58c48816b 0xabc2f8842d14d5) (w 0x2ec42d185e90742 0x198a09dc0b509e6 0x1154275892d090e 0x51612b81ff0842))) (q (q (w 0x442fc80db0915 0xabc303842d028a 0x2ec42d185e90742 0x36e09d80b509e6) (w 0x17a4279832d0699 0x13cc19685b48277 0x122a0a2c0db0bd2 0x171c09d814505ca)) (q (w 0x36c2f484f3085a 0xfb4176413b8022 0x95c279813b00d2 0x4ee06d85e90b46) (w 0xe7c3a180150841 0x95c279859b078e 0x17a406d82330b46 0x10a41e641458276))))) (q (q (q (q (w 0x95c2798589084a 0x55c275814482af 0x5162d185e909e6 0x5142da82ef03fd) (w 0x17a405a80db0276 0xffc1e640b589e6 0x2d4279842d01b7 0x111454e839c8277)) (q (w 0x148c323811306ea 0x16d42d78a250b8a 0x181c21685c70276 0x4ee05a84f308d2) (w 0xf3454c852301d9 0x3b608983ff08e6 0x16bc31d812b08d5 0x5405640ed81da))) (q (q (w 0x2684291860f090e 0x3b41f483dd079a 0x4ec2d584f306fa 0x2d42e185c70b7a) (w 0x2b42da80da815b 0x2b605a84f30b86 0x2b42a5845516ad 0x5dc0d740ad89e6)) (q (w 0x28206dc087016b 0xcf442940a18256 0x331c71640ed838a 0x34462e4113838a) (w 0x4ee4ab891481a3 0x170c2d4856d0799 0x131c1f18200828b 0x186407f84cb03a6)))) (q (q (q (w 0x20f412180e70642 0x242c4c788031186 0x7434182ab0d4e 0x38dc26982670502) (w 0x28ec4a182b50572 0x802073c3c90ba6 0xc6c26281578912 0x6ae1e389191906)) (q (w 0x122426483db03a5 0x1f5c0738328837b 0x38dc43581bd025a 0xe7c2d685a9107a) (w 0x9d4013836702d2 0x9e40d587990b1e 0x6f6076886a81cf 0x72e3eb8799111e))) (q (q (w 0x72c00c895d1839 0x4c4017883d1c6e 0x9d401380ff026a 0xf8c0d5858f0792) (w 0xbe13c80e70402 0x71c0e5814b0d01 0x1e6413387d70206 0x131c52b88b90356)) (q (w 0x39c10083e3005e 0x9c71b883d078e 0xbe13c858f04ea 0xba052c0a515b1) (w 0x1d42017c39f0746 0x39e01781450256 0x131209ac39716c5 0x132c47f85191906)))))) (q (q (q (q (q (w 0x17ec2918bfb0c96 0x191445c88d904f2 0x192428b89a11032 0x21ac00a84650486) (w 0x39c1bb8145026a 0x1440bc402f805e 0x2b845c6832318f2 0x39e00289450d82)) (q (w 0x1e243b381c30f8d 0x15042fa413582fa 0x77c66041458c26 0x110c287848c8297) (w 0xd8a0bcc08d156a 0x281c258417d83b2 0x86400184f307be 0x242c18f832105be))) (q (q (w 0x171c5e941ab931e 0x1c540ab41c3879a 0x18840ac4157898a 0x91c0dc822b04c6) (w 0x2e41368ab1169e 0x36dc17580e1079e 0xd34264860f129e 0xf1c24481690c3a)) (q (w 0x55c1e284cb0826 0x107400e842d00d2 0x70c05685c30ba6 0x2e614684f30ada) (w 0x17a42c383fb0211 0x8041f585a30bb2 0x1074215801d0172 0x170c21685d300d2)))) (q (q (q (w 0x13cc2b681c3078e 0x120c262401d851a 0x2e6286853a80d3 0x4ea070c41b08f9) (w 0x190a084c49b14ae 0x4242e1842d0a32 0x8ec017812b0c2a 0xc42638ad9003a)) (q (w 0x2ddc01a8a4d0072 0x12fc1a640318742 0x95c00e84f30b46 0xe84018823f0472) (w 0xa040e0403196ee 0x1ddc16788b91286 0x34ac31684ed0f32 0xe041cb84110f6e))) (q (q (w 0x22b41d0837f004e 0xe643583a30fae 0x85c1fb838919dd 0x1a8436886db0d1e) (w 0xaac15c82b504d2 0x292435486c70552 0x2e84342868711d6 0xa044a185e68213)) (q (w 0x9c4658e370212 0x1edc20883a10c0e 0x21ac01c847b00ce 0xbc02583a30fae) (w 0x1224241870f115a 0x2ddc41e88c31006 0xa02033c3670b3a 0x4f408487771286))))) (q (q (q (q (w 0x10441d080271c6e 0x90c435847b0f6e 0x22b431583c10072 0x12c1d182790fae) (w 0x2ddc41e88c31006 0x232c03383670b3a 0xdfc0318b2a8073 0x39408f84cb14ae)) (q (w 0x32b41e68a7f0bd6 0x2364121886b0746 0x2ddc017862b0782 0xe4387847d0bf6) (w 0x134c033834d09e6 0x9c71b81bc81cb 0x47c3eb83a10f32 0x223c0e980ff025a))) (q (q (w 0x13cc01c870f01ca 0x20f42698067069a 0x1d7c2d9403996ee 0x13841e685c30016) (w 0x44c3cc81290636 0xe8c1c087d710d6 0xe84013802f06fe 0x223c01c8b77107a)) (q (w 0x3961f585e880cf 0x38dc3cc810301d9 0xe8461d802712ae 0x20f43eb8185072e) (w 0xe4006800b16ee 0xe407283a310d6 0x4ac033888f0062 0xe8c2cf818481db)))) (q (q (q (w 0x18ac07683e3079a 0xe4006800b0256 0x3fc052406780ce 0x36d419489ad0fae) (w 0x28e44ab8e370f32 0xf9c4a18cad004e 0xe431580e50742 0x21ac5bb883d0062)) (q (w 0x22e465487d68063 0x120c22e8e110df2 0x5f43bb8943176a 0x1afc0c489830d8e) (w 0x255c3cc833d063a 0x9c0208e37195a 0x20f400583a107ce 0x179201cc2df10d6))) (q (q (w 0x1134260809514ae 0x90c26f8600812b 0x1c74360831d066a 0x38dc04a83cf0ace) (w 0xe842a48515004e 0x181c6d888cb195a 0xbc401c8203083e 0x2ddc41e803105be)) (q (w 0x1f5a018cd37005e 0x36c420983a318ea 0x9c71b85670a92 0x1af44c4893d0742) (w 0x20f452180ff063e 0x80c16f888f16ee 0x34dc018806705e2 0xe8c14040399196)))))))) (q (q (q (q (q (w 0x208c35e89890886 0x36c41d08413004e 0x21ac12180390a2a 0x80c16f888f16ee) (w 0xf3c69b806705e2 0xfbc200830f11b2 0x85201cc0310256 0x11a427985c30ada)) (q (w 0xa0421f40958742 0x1af44c483a3111e 0x36c446c84131046 0x254013886b0626) (w 0x53c06340a596ee 0xa0409b8a9709ce 0x20f407f83a30fae 0xcd42fa8242818f))) (q (q (w 0x24f42b18573018e 0x130407f83230d7a 0x2942a485151486 0xb7c41e80271c6e) (w 0xbc410180951196 0x4ac1d08b7700ce 0xbc410180950072 0x34dc017803100ce)) (q (w 0x30ec1e6402f96ee 0x1e64094831b09c2 0x20f40138281048a 0x1f5c03382df16ee) (w 0xbc1d0812b10d6 0xdd41d18d370062 0xbe69b803100ce 0xc600e803501c9)))) (q (q (q (w 0x57201ac3e515c5 0x139c0f68e2504be 0x23f430c403981ea 0x2561c08cee80cf) (w 0x14ea052c12d0039 0x22e4062894903a2 0x25440178854818b 0x31e08a8ac8805f)) (q (w 0x39641e886b039a 0x1952076c48901e1 0x1400440f1800a 0x426002865a8013) (w 0x16ea089c0050cb9 0x14327412d800a 0x4f600286528277 0x335a0a7c0051651))) (q (q (w 0x140ba4157800a 0x576002817a82b3 0x1320bac00503f5 0x14225404d800a) (w 0x35e00280d682f7 0x173a0bec0050451 0x140004185800a 0x16002823c8003)) (q (w 0x1c040a481910a75 0x2e0434288eb0cfa 0x73419e81030c5a 0x1760c7805c8323) (w 0x301a0b5c1a902d5 0x134402c41bd8256 0x257c2d2813280b3 0xc7c61e86be8387))))) (q (q (q (q (w 0x30f20e5c103038e 0x19e439f41d1838e 0x524067849901e6 0xe3a067c2ff038e) (w 0x1d3450480cf0cfe 0x71c08181cb03a2 0x12e446440cf89b6 0x13cc2fc40f38ca2)) (q (w 0x210c0e687c48293 0xfd409d8004838f 0x142c21e843f0046 0x462002c0db02e6) (w 0xfc1884023827a 0x3e41e640db8252 0x4ee09e86dc8233 0x3f607e8b3b0989))) (q (q (w 0xcc1d189f70459 0x5c2019c131012e 0xc6c2738df3044a 0xcc403889fc82e3) (w 0x58407e809b0326 0x6dc0068b5f03ca 0xea40b88295007e 0xcc1d383a315b2)) (q (w 0x32204dc1b90262 0x338c70d40c98866 0x2c218842f0152 0x246421480c9001a) (w 0xe8c1d383a90136 0x2b640b88295007e 0xce0dc81310066 0x62a04dc2a309bd)))) (q (q (w 0x17c006800b082a 0x6e404b83a3036e 0x350a04bc0330262 0xe8c054cd3f03b2) (w 0x25c01981db033e 0x25e0e3884c8067 0x4c60dd84150269 0x4cc2738b330a8d)) (q (w 0xcc0dc813512be 0x137426341718816 0x5c401f8063183e 0xae019802d0056) (w 0x307c26e84830df1 0x16c033026a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,436942665992095992667242488635774919245853),(1,1917106),(2,3724613747799689189566023328765101580881223707),(3,1058472919314014343),(4,1805962143481282566),(7,98967590600839),(9,102266662387880),(10,1695927),(11,657604719695413264),(12,14161666199),(13,14362787926),(14,15503909014),(16,15704932439),(17,212942008510136900825406062598),(18,237502095753264),(19,1425454),(20,130568453148416927244681254),(21,118206695006241),(22,1013428123860000801),(23,16107888752),(24,129208120172679),(25,118208171401249),(26,74962256293718162717466831),(27,11437526309087280939033),(28,68010010214469245141696659),(29,5756041752418271371295),(30,370271081194294296269087961412092477669382),(32,8671010164368804855982),(33,1062972670852169884),(34,26296534919090934823247901),(35,5387070839941260107793),(36,92368641532038),(38,8782530966035846037480816169443342),(42,123707273224246),(44,31133418915283602346598425),(45,1932160251974828183),(46,102256661995547),(47,123157785804833),(48,66801084579469207219200026),(49,123155906756641),(50,1035951070201561121),(51,1400686012351053880),(52,118761685950614),(54,995395583810650159),(56,2039994),(57,75264635322574959376261330),(58,9150666051479267647654),(59,435806883542358030672054009992),(65,34155954825249060334985233),(72,716158662482206859),(73,132506923581646),(74,11806767454028502065184),(75,1008908581716049953),(76,819738701105192983),(77,136903762043068),(78,1121528814138654798),(79,207265526022248),(80,136905372655822),(81,136903560683666),(82,127008022716563),(83,1013412731234263193),(84,102264245329945),(85,136355549880457),(86,15772475617),(89,127008090284239),(90,10551947455322220773387),(91,36572404367797585294180384),(92,12986944727089064181787),(93,121510397894811),(94,927843788423544859),(95,4169432588352093552672),(96,31435871780642546117820438),(97,132506922688573),(98,106394327572166722704310384),(99,29319698144455136666443802),(100,7563957791725995540616),(101,34154552728566677006180377),(102,708186330525489717430808944659),(103,36573584963924649970991129),(104,569514684466311547505743290383),(105,136349911810081),(107,18943588268311194510417497982050238487),(108,123708950945945),(109,65289927174381174294454407),(110,7896026205551422775430),(111,16174653495),(112,136903493566642),(113,4685796232327918672648607372558470),(114,594266229114282567638173605914),(115,71946777681972486200700469567958466566),(116,1121528813870309583),(117,16711377043),(118,7932901677101443350675),(119,12618009843414642122777),(120,1787947744971800582),(121,9187559539076260094102),(123,113813212414094),(125,132506655105239),(126,534855082637749314326195486856),(128,1035946675981140174),(130,8117544785714951323816),(131,289712427268365146958739079202),(132,1823976541990764550),(134,5030631862445970836595770831593519),(137,1841990940500246534),(140,918844285683703957),(142,11437274089914821189654),(145,1035945575864393792),(147,71335294236808805858263178),(149,14832820430),(150,7464226349789387355821758114070600),(151,927828394858102817),(152,1013428124262793249),(153,86871888756769),(154,86871620321313),(156,118211795460249),(157,1472695771055865862),(158,1769933346462318598),(159,132506922229809),(161,96722957958226299228446752),(162,75264266356161138820194456),(163,299616552525263421529146122272),(164,8671010161618616500370),(165,3579082717203257491473),(166,1121528264315601077),(167,15089702383366206349318),(168,19647110820264355939172366),(169,12214255649),(170,995413728706142350),(171,14942074387581001416719),(172,14351814606019314769930),(174,222846737750257574251306500102),(175,596758129821416697577467207712),(179,1085496718316478671),(180,124259243876499),(181,102265050619931),(183,136904701649112),(186,34456525915544701768908806),(188,27506272485524495810158614),(189,2292159902540341516345447108853791),(190,8782530970267713599941270992846879),(191,8670762414705407221850),(194,1072086299564918101250582765585),(195,1080987066475348001),(196,3383607),(198,1121520566794617000),(200,240186966387719739778397323289),(202,15200626059232449781792),(203,123708950962329),(205,963870386419859479),(206,279794095989347741577211330592),(207,123709487775768),(208,15705317591),(210,931005871798895180185370263648),(211,1117015858930720855),(213,15533198908101577072662),(218,255039526444008785631066185753),(222,121510196527250),(223,132506923622606),(224,436899193714614286),(225,1085454381278830623),(231,1085490670330953761),(233,1035946125620854931),(234,1008908581581832225),(240,1085493969134747863),(243,1117015863494377505),(244,123709554942097),(247,1116992773749678110),(248,12987503189936136970272),(257,98416089710726),(258,124804368777350),(260,14905419600110310195234),(267,194621209395299),(270,14412967397604026600971711826637241687059987329807450839924758),(275,1116994974383554617),(278,123157785739297),(282,1058472916629209118),(289,1117024661197946937),(290,2398324455051618361358),(291,98968060395688),(292,86743637538542289527496718),(294,931005871429635980159749652510),(295,18777373921609268259541928825296519196),(296,614090803521236657890551857184),(301,846820507706706249576388157522),(304,614090803631881119930512515220),(308,10994736881380184383498),(309,8265136759850902552728),(311,5030631862445970836599073125040158),(312,34156139256653302219358225),(313,16711909549),(315,123709554950301),(320,8855364983772758269967),(325,14765432989),(326,1917143),(327,10994750418568285085706),(328,14362001441),(331,128658295873575),(333,10552379826725038841878),(335,123155503128600),(337,16711786684),(354,11806461178465904492561),(357,15704719384),(358,554661821994100195746759786551),(359,15100747921),(364,1917111),(368,15704268833),(369,11289920815357093109778),(371,132506251927705),(372,12550840499),(376,12550824083),(377,837769598330101906),(378,16711958738),(382,193528878342176),(384,8264852994036614610977),(385,3579082699059637731350),(387,16175169761),(391,16711909592),(392,7969808679346279465096),(393,136904970092726),(394,36574175471417387919917070),(395,8855473096552094556231),(397,118210990121095),(403,2398324453952106733582),(404,2398324453952576544793),(407,1013393482733314071),(409,225322014140726817328243908630),(420,66496713050082214595928203),(422,15168323762),(424,1121528812863611038),(425,1499182),(426,31133418919791602369683488),(429,128654806810711),(433,11806208971939372072977),(437,34155069282443334821085215),(444,9150422813659485626426),(457,931005871429744064899861381174),(471,436899197472727065),(480,16711827634),(489,851282595698516124),(490,12027664488512367419398),(491,1523832),(492,1116992772810154000),(495,129208187412646),(510,15705006227),(514,132506923368636),(518,851283144514666529),(520,10604478497),(522,123709487816849),(523,927827290380050463),(524,1008919576698273825),(534,129207784546474),(539,7626800098753644282063944331755574),(540,29319698108421941600968726),(554,15101231311),(562,16712040636),(564,129758144553130),(567,1013428677307007133),(568,1008919579853389968),(572,12618036865563303231567),(574,16376283314),(576,36574175444388092030746649),(577,14430150867),(578,118211795427475),(579,14295916691),(593,16712114357),(594,19647258430245742634549270),(595,2007221),(600,16376414386),(604,16711876777),(609,7969961829224621981831),(614,1916979),(617,115),(623,136903762043084),(624,118211795427478),(628,708176662587380121594640662619),(630,19647258389713345988214801),(632,11142342353119804121105),(633,15772475619),(634,1121528264047075497),(637,16175161569),(638,102816350814342),(640,16443531443),(650,15235440819),(652,16443531475),(653,2040053),(657,2007253),(659,849263441162063704976221536281),(667,2914918847612801171470),(674,16712040668),(679,15705358563),(680,4462429720892452689616495507144726),(685,9150620967646654177296),(686,837769589873172507),(687,136903694647468),(688,36574175471421784959795225),(690,36574175471421784959868953),(693,614090803705659092327314546752),(694,15168364757),(696,4665484102188652763256395961466894),(700,9150296712869919252510),(701,14430052502),(702,16174932173),(704,72540862307588775084417062),(706,1544765462204956694),(712,1080966172666748955),(713,124807254859944),(714,14765629628),(715,14295728285),(716,9150670557827942449320),(720,123708950061103),(721,129208187412678),(727,15168413909),(730,15168348338),(739,129208120189132),(742,103366957998188231465033759),(749,11142342363015744405542),(753,1099003118413635752),(756,129208120033446),(759,16711958706),(761,15168086194),(763,136903292051637),(766,15168135349),(767,16711909564),(768,16711876792),(769,136904970133686),(773,1103512216606138534),(783,4169450585156269498400),(789,14430150834),(790,2398346975798534291481),(791,136904969658525),(792,1117005969499996217),(794,127243907094936548807204902),(800,117659825176744),(805,1058470171474780360),(806,9150404799260976144438),(808,16712007896),(811,14315123789751604543522),(812,2312442300355490579888528234397714),(816,529900602323420393603804086286),(819,3547439),(820,136901278662824),(821,15705317583),(822,3318025),(824,3481873),(825,8671010163818981802118),(829,102266795728953),(830,3449113),(832,14206428078128464511811598),(846,3186987),(850,19647258394225192691089440),(852,3481903),(854,4169432561411038691342),(864,3547447),(866,711649014735487006),(871,3547457),(874,11142297321521979711530),(875,8560329705972183711912),(883,111229292818681574258958384),(886,134156593627341),(900,11437373169657520209951),(915,11806425149669892284448),(917,14430126281),(927,222109201236019),(938,16174973135),(944,1585333595798167584),(991,176479200444464),(1015,927840490828922958),(1024,26296202859679909463449626),(1034,1657386792527601681),(1043,12483739702),(1065,195611453197918226425913270294),(1094,15705161806),(1134,13097638680886774136866),(1138,132506923507916),(1139,121509860958346),(1140,3383655),(1141,3383583),(1145,14508844018487257410486286),(1147,9150621011627119288416),(1148,9150621011629736509529),(1149,69518842983037269615321177),(1155,2941215),(1157,3449209),(1160,136903761952921),(1161,8264979067335235330075),(1164,119311441690777),(1165,3383599),(1168,4464634536726706454560),(1171,157786428866592),(1172,29319845682374531277381654),(1175,12483543070),(1178,36573843430029008950460454),(1179,16107651184),(1180,15436562534),(1181,36574286084320138245832736),(1185,14228775057),(1186,3547423),(1189,16643981371),(1190,14508844000472858901004305),(1191,15033909344),(1194,3431504268708924350478),(1196,1523819),(1199,123155906691105),(1205,1085493968262193286),(1206,14508844018487257410519054),(1207,10551974489564368805902),(1212,19647258394216945615552526),(1217,3514721),(1218,2892097),(1220,3481935),(1223,3449143),(1224,113647623771502378138214455),(1229,151046518514938761147261861910),(1231,123708950970521),(1237,11843201539279130247199),(1242,26599578080260235488083990),(1243,3383639),(1244,3088727),(1245,10588822942266880737311),(1250,14508844000472858901004302),(1252,9150593984536427307062),(1254,3514655),(1256,124527476532683174983434272),(1262,29319698108436786014584863),(1263,16175079645),(1267,1085494517078286505),(1268,2941271),(1269,1917114),(1270,1810649),(1272,19647110820264355939139598),(1273,3481969),(1278,136351858475181),(1279,1035877396009836583),(1280,1035927975893524519),(1286,36573843362457421347078166),(1289,34155733468816078933450784),(1292,13208332681418425950255),(1297,13872496541113814548536),(1298,132506923581610),(1302,134156593750236),(1305,19647258430258388293386262),(1309,131951059410991),(1314,972895730905194646),(1315,1013428127551529110),(1316,3449191),(1320,1531950),(1322,1777852),(1323,123709622509772),(1325,136904298930380),(1332,16175079636),(1336,15839469781),(1340,819738700904136727),(1341,123155906789409),(1344,6715263390866586460175),(1347,136351656902713),(1355,16926990841650492131688462),(1356,123709554925713),(1361,3579064714900315308054),(1362,3579064684661128249358),(1365,129207784562893),(1372,16926990841650492131721238),(1376,134156191015117),(1380,3579064684661128249366),(1381,26599578080272879938953242),(1384,614085967264501865862003212471),(1385,1117015867252736089),(1390,132506252411040),(1391,36573843362462369485094944),(1392,10551929453568162258970),(1398,8486322008206566809616),(1409,3579082724901046706193),(1410,1945606172422299662),(1411,106397794988027802290487310),(1415,15704965174),(1419,10551893412126692425745),(1420,9150666051479267508390),(1424,9187559541275551695048),(1426,299615645461891771489036132384),(1433,123709890822301),(1434,4868332964280395761704454691864623),(1435,134155184070813),(1438,202326045237352),(1443,34154552733070276633559054),(1444,4169432570757491589152),(1447,8707921672960638042284),(1448,29319845722916825407553565),(1451,129758144512206),(1452,129207784399021),(1454,1117015867454570701),(1456,14832697501),(1461,34156139337732941200875552),(1467,16107626608),(1472,10551785325185745502233),(1473,127008761258150),(1475,65289927304997659861041304),(1477,112736502093620529255030818),(1478,10551929453568162258958),(1488,10551947455322220896270),(1490,571996609764109550677863374870),(1496,8523413684433464967302),(1497,96723215973969593341706272),(1500,1040450824827379878),(1504,1099001468609331356),(1506,11031603344631304355874),(1507,977399330801049742),(1515,8486511180284925698087),(1518,510087517066008437640422227994),(1519,927828394320977935),(1520,1504258906229694478),(1523,12617969311018801094687),(1529,927828388952268815),(1531,8892389113697934983342),(1532,98967590600768),(1537,1035945567341568064),(1541,1116976276981891161),(1543,13577312604388730609711),(1544,132506923630768),(1550,65289927304997658451706002),(1551,15101231249),(1559,15704768542),(1561,134156593750204),(1562,16174973073),(1566,235851754438688),(1567,7563984821014233341967),(1569,7600878300365559554063),(1571,1008925627905581208),(1572,98967590600871),(1575,13872496542763753201720),(1578,13208413754460270772262),(1579,8486430102296889712670),(1580,4464580488031405129753),(1582,8486430115490425069607),(1587,1008905284121591904),(1593,9150620988537844391975),(1595,100949106358957323512569887),(1596,11437373169657520111647),(1597,15705309280),(1599,11806425149670160719904),(1602,23878056036510077672480790),(1604,2398328957001978265617),(1608,14362820694),(1609,10551749296938616569873),(1612,2373324208112046637570627813646370),(1613,747805852612901954708832616486),(1616,123617129618052973334986786),(1619,4169432570757491458065),(1621,8523413693231168536719),(1622,129206509478058),(1625,123705595469969),(1627,1657386792259166225),(1634,1022632166377712273343293677590),(1639,11142189240628413808657),(1653,113652751966364216383176756),(1655,11806461178467179749408),(1657,108202661326189092844003375),(1660,12987052816778924843040),(1663,75264635291046463315312792),(1664,279800745413397015364444094489),(1666,10551893420373096783894),(1667,136903694655641),(1678,1916992),(1679,23878683284360327426474001),(1681,792356585258722879859044245536),(1683,1657386792527601711),(1685,1080949679992332315),(1691,16108044400),(1692,15704752156),(1693,11806208971939774726173),(1695,12483428368),(1697,1523776),(1701,963870381855465495),(1704,240186664156269352916145717279),(1706,8117346603139205382289),(1709,102264380407942),(1713,8117382631936224346265),(1715,113643491624268673533354039),(1716,132506923270320),(1720,7600743172038122463310),(1721,1121530463137374361),(1723,1022419930287661190),(1727,931005871798895159290219675704),(1729,16644915320),(1731,7600896314764337471503),(1733,75264635291042613279785112),(1737,12483493912),(1739,98967590600794),(1741,9150422813660022513722),(1744,1008919576832491553),(1747,8892389113697733558444),(1752,1058470170803527819),(1755,13825949774),(1759,13577348635934461386769),(1760,34155991763778152501207072),(1763,10469466140),(1765,10551947454772330766350),(1770,8486466127797655748697),(1772,131953878524016),(1773,9150666047630171045977),(1774,9150593984536695742522),(1776,13208765039629923311714),(1779,74962256293718157952106630),(1785,1013430876934234265),(1789,102265185378337),(1791,1013428127551553696),(1795,118761685377159),(1798,1008919575892967457),(1801,123155906248737),(1810,65289927079803932852248712),(1814,86441110935733452277014553),(1815,1302574),(1816,6715299469140554866704),(1817,123708548530192),(1819,8855473083357954695207),(1820,72544035498842526474166311),(1821,34348054096390127696811677979410665516806558728220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c59981bd0985 0x56c00680f908aa 0x6e401684e70252 0x4a427380fd0056) (w 0xac00681b9005a 0x3c14c8594805b 0x32406d816104b2 0x3e4703831b079a)) (q (w 0x18c015812902b6 0xb40dc895f14f6 0x3e44a1812b0066 0xac0dc812902b6) (w 0xb44af8a7b00c6 0x37ec4a7402b8066 0xe5c019802d007f 0x1654019802d14f6))) (q (q (w 0x18c015891913da 0x151a015c033005a 0xe4024402d8256 0xac0dc811f1c4a) (w 0x11c00b403389ce 0x120c26040178d8a 0x11e00c84c08073 0x74a024ca4707b6)) (q (w 0x118c52b40db823e 0x37fc09540fd8a8e 0x67c05480fd0a52 0x75202fc05f0372) (w 0x36c6ad80911b8e 0x253c0eb822d1286 0xac270801d1a86 0x37ca048c05f024a)))) (q (q (q (w 0x244273899f0256 0x1042048c05f0372 0x139c04881b904ee 0x17e048803f00be) (w 0x250c037812b0345 0x1be02f81b90306 0x13f40c080f501d9 0x18c02f802b0602)) (q (w 0xe5c037409194f6 0x17c53d809112be 0x1be53d80630272 0x307a048c3db0799) (w 0x2a6401d40a9890a 0x139c01580a90d8a 0xcc00b403b80de 0x1bc015803b0266))) (q (q (w 0x4c200bc06f0262 0x307a015c06f0282 0x4aa019c34901f2 0x60c0198b330092) (w 0x1bc273801700be 0x1bc015819f0822 0x67c273802c802f 0x11bc0dc806f0056)) (q (w 0x67c27380170266 0xe8c03781b90056 0x974064401780be 0xb62e185448057) (w 0x1322019c9430255 0x14f201dc4c7178e 0x2543234049825a 0x248438585fb0d9e))))) (q (q (q (q (w 0x13544a5405f8a7e 0x1d143608cc480df 0xebc43040958e9e 0x32648988a48153) (w 0x1ebc458833f0089 0xe6461940459066 0x26ec5c640db894e 0x85c089871281db)) (q (w 0x3f61e8817881eb 0x10ec089c1bf13d5 0x4a605689ea823f 0x3242096c0ff09c1) (w 0x4c607f8115003a 0x44c059816713d5 0x56e29787548267 0x116c4268ddd00bd))) (q (q (w 0x17e414885902b6 0x89c02f845b0599 0x216409980151052 0x17e08981a91086) (w 0x2954082829d14e1 0x17a082c4510eaa 0x279c082405f8c6e 0x2cc1f280fb080e)) (q (w 0x47c00a888681f7 0x69c551410580be 0x279c22d83cf114a 0x1140ad828b1b2e) (w 0xeac07d8c911a96 0x47c44381a901be 0x41441988611096 0xb9c20b404580be)))) (q (q (q (w 0x117c0d4812f1b42 0x6a408f80450386 0x17e0ac8656808b 0x3ee26580b31bb9) (w 0x5ea082c045126d 0xe940138d8712aa 0x6a442787e5109a 0xd4a089cdb70c6e)) (q (w 0x221c425811f86d6 0x1429f41138226 0x1c0c37481ad0a7a 0x213409881ab0d0a) (w 0x1f9442c8829044e 0x4140898637109e 0xdb40d640059b6e 0x6ac364868519de))) (q (q (w 0x22c4419833f0262 0x41408980051096 0xd405940058252 0x41600a8004806b) (w 0x6ac56487030171 0x89c42680fb0262 0x41400288591052 0x2e64f58637015a)) (q (w 0x6b4364836d19dd 0x32440d389270356 0x13cc09888a5006a 0x22c419f884b015a) (w 0x41405c883313d6 0x166a18045000a 0x140d48129012d 0x4a470940358c6e)))))) (q (q (q (q (q (w 0x1600281a9006a 0xf7c5c1811904c1 0x1d8201ac5c709e6 0x1b3400080459306) (w 0x25e0d586c88003 0x2e62ab85590ba1 0x200a07dc1110361 0xbca082c1f70bb6)) (q (w 0x52a089c4ad0616 0xeb42eb41198592 0x7b413b41298aea 0x17ec59e8642825f) (w 0x1b2c48589f3189e 0x4c62ba83b30d92 0x28b469f85231869 0x211c0958b030267))) (q (q (w 0xb44009414b93d6 0x5661d580df02be 0x6a40a580151052 0x52e4f580db07ae) (w 0x11e44148015108d 0x1c0436789b70286 0x32446ee8cf90e16 0xf5c4f585350296)) (q (w 0x21320a5c0051272 0x52e4f5814b09f6 0x54423817b06a5 0xca0adc7e5109e) (w 0x38ec67740338272 0x1c0c16186cf1216 0x213c29e80bf0e16 0x355400982410fca)))) (q (q (q (w 0x34fc0f580331ac6 0x89c06781190f0e 0x1740b2815b1052 0x144c0a585910aea) (w 0x5ac425850d0a22 0x4e002893907ae 0x26dc00a8be71051 0x33e41aa8701108e)) (q (w 0x14d40098c911bba 0x1444002893907ae 0x1ce2009c84b0a1a 0xe940138cb7030a) (w 0x1b9a02ec7e5109e 0x4c4365838113e6 0xb2402e8227076e 0xf5c2ba84150eca))) (q (q (w 0x17629680051272 0xafc63b817d0ddd 0x541d28847004e 0xde205fc7e5109e) (w 0x4542a884cb025e 0x324405f8829044e 0x4c426852d00ba 0x1444289814b0b22)) (q (w 0xf5c0b5884b0a1a 0x4ca009c0051272 0x2f409580271a3e 0x2fe4f58015074a) (w 0x36c05f81590ab9 0xf5c0b589eb0352 0x5408f80bc817f 0xdcc05f88ad0352))))) (q (q (q (q (w 0x131a08cc63706da 0x1c4c26582171bc2 0x23a4485814f0c36 0x1b1c36480ff0222) (w 0x157433d8cef1466 0x2fc45685750232 0x24e41eb895909a6 0xdcc1b68371000a)) (q (w 0x198205fc6370fea 0x11b406481a701ae 0xf4468f808d1a7e 0x541d280bd004e) (w 0x1fd41b9836d0352 0x28ca064cc910c6e 0x35e2ae8d4b0cf6 0x32405e811f1159))) (q (q (w 0xdb405f80d7002a 0x24e4009863706e2 0x4e26980050352 0x2fda05ec70119f1) (w 0x16f451686490a32 0x2c1c183884c817f 0x1a1c47589890e02 0xe940138d87035e)) (q (w 0x27ac42581a90b7a 0xed2064c015108e 0x23ac39c86c70252 0xafc0d7804d02a2) (w 0x21541d280271b0e 0x213c0d480150192 0x32642888590fca 0x211c22880910075)))) (q (q (q (w 0x138461a8765162e 0x40c03c8c910f0e 0x6b40d78ae101fe 0x20a40a186c711d6) (w 0x16e404f8d7e8123 0x15d432386490bf6 0x27e428885910aa 0x13644f989830091)) (q (w 0x2b7c36586cd09ae 0x27a024c57519de 0x3774063409f8256 0xe0404f80c79922) (w 0x256442785350092 0x216442a80c91052 0x38cc1e6409f90a2 0x16e42e1852304e2))) (q (q (w 0x4c41c086490c8e 0xde206bc9eb0256 0xf444da8bdd059e 0x213406b8c91022a) (w 0x21640d48847013e 0x2154064882910a2 0x366c0c880ce813f 0x182067c8590f0e)) (q (w 0x14d401985330906 0x18ac24281128067 0xcc4a184830a46 0x1b22019c4531232) (w 0x44e39380618c6a 0x15d465380331a7d 0x14d406780c70067 0x2e02063c82910b2))))))) (q (q (q (q (q (q (w 0x1e1c197862d043a 0x1d92067c7e5109e 0x1e9c06782cf194e 0x21342ba882900ba) (w 0x24442a809f018e 0x324113885913d6 0x14269801310a2 0x33ac5c583b680bb)) (q (w 0x129448586c705f6 0x200408a868511d6 0x15d402e8c9115c2 0x20a4113809110aa) (w 0x216442889eb0192 0x134c002884f0fca 0x15b43aa405d8026 0x2c4b540918a9e))) (q (q (w 0x29a42148ad1024e 0x19243958523079a 0xe942de80bf145a 0xb3c3b9400b8256) (w 0xf3204fc8b50f2a 0x11441ed88e500d2 0x2dda034c0910076 0x36dc4f5800b023e)) (q (w 0x26245f0400b802a 0x546db81af0d0e 0x2341a940919272 0x36dc0058c910122) (w 0x326449b400b802a 0x50c30b84970706 0x1b1c0bf861b19de 0x1a1447582b31216)))) (q (q (q (w 0xf5c4f581af02a2 0x5631b88a70fea 0x35a42cc815f07a5 0x24606f85bd05a6) (w 0xe14163805f1571 0x1245a483690706 0x15d431b88a70fea 0x1bc1e88aca8093)) (q (w 0xb3c06b8d931922 0x24449b8049129e 0x20404380271a7e 0x25644f58db7011a) (w 0x209c33d801507ae 0x17400289390016 0x352a013c4d30026 0x23ac0d680ff00d2))) (q (q (w 0x186a024c1430d8e 0xcc04c8c0b012a 0x15d433d88270c6e 0x266c252403387ae) (w 0x253c270845480bf 0x26407f89390066 0x18dc413867b00be 0x24dc02f8d4b0016)) (q (w 0x5403c80270092 0x18dc00588270cf6 0x1744f583d71272 0x2e00984d3000a) (w 0x4e48c8a450799 0xfa005c00b1a85 0x364a00ac00b0352 0x104400a8d3f1966))))) (q (q (q (q (w 0x2c0e281c90352 0xd64312400b9a86 0x18241e640158946 0xcec16383b6804f) (w 0xfe04580fa8067 0x12601684df061d 0x35a202ec0710015 0x2fdc5128da70526)) (q (w 0x1be1188c4880bf 0x171a040cd711125 0xb8445b408796ba 0x2460fe80f48117) (w 0x1a60348449098d 0x444085813b07a9 0xbe40ba4095822a 0x88404483230642))) (q (q (w 0x11c009405180a2 0x4e1e683db1232 0x6c2023caab0ada 0x251436081ad00a2) (w 0x23c09e866e8113 0x132c05988f8811f 0x2ce17984b08133 0x2ba063c2051bcd)) (q (w 0xa8436b40af8542 0x33e1508bb08193 0x2d3a06bc2a1187d 0xa8402f40f58542) (w 0x38e15080e280bf 0x2fa020c2a10081 0x5c14840bf8542 0x24dc2b08d9281f7)))) (q (q (q (w 0x162401386268223 0x2e005892e804f 0x44c42141199c5e 0x21642ba8319044e) (w 0x27cc2eb41138442 0x359c093c74b023f 0x46415f811301f6 0x215442c88430aea)) (q (w 0x18d2089c84d10a2 0xc6450089390aea 0x24dc19f87270d92 0x4646a181130c6e) (w 0x15d4093861a8227 0x24dc19f82bf1272 0x44c4a780fb099e 0x44e1eb8d430232))) (q (q (w 0x1d52093c761129d 0x3fc18f82df0c56 0x1a622888e500d2 0xc6403481270035) (w 0x260c3638189067e 0x44c6a181430d9a 0xf3c07f84c880d3 0x88450c80bf0642)) (q (w 0x17c2a489390256 0x222205fc1190226 0x6c3b088b519e6 0x23a44c18069017e) (w 0xcfc36386cd0312 0x17c2a483190286 0xf5c6a181130232 0x1a422f822c80d3)))))) (q (q (q (q (q (w 0xb5c3f740bf8226 0x36e20c8e0d01b6 0x1d141d880c30c31 0x33cc38e88e90d9e) (w 0x3ec06f82b301b6 0xf4449a40c3867e 0x30c60885731b6e 0xcfc26789390442)) (q (w 0x253c02f854901f6 0x1a40898119017e 0x4a034c3d71a86 0x24462a40bf89c2) (w 0x7c02980d510aa 0x2dc154832106de 0x62448d82210daa 0xcfc1db86c711d2))) (q (q (w 0x1c9c3678028803f 0x24da014cdd90aea 0x884014801f057e 0x24e46a1833f0b3a) (w 0x7e03484fb0232 0xa611081970221 0x24d469f84cb03d1 0x36dc2ba83d10106)) (q (w 0x350c19f82210052 0x46407d8939126e 0x2e034800b003e 0x16f456e8a7114d1) (w 0x7c0dc80690016 0x341c2af400b87ae 0x4ac024401f8c5e 0x1a6217802c8053)))) (q (q (q (w 0x7c48885310059 0x2e038800a803f 0xb60a189850ec1 0x366c3c384bf1749) (w 0x29407f81250292 0x1411a8319003a 0x216400584d309e6 0x1471782348107)) (q (w 0x30f2048c4d30016 0x1c9c04186cd1bba 0x210c1138855109a 0x13cc048805f0632) (w 0x29407140838016 0x2962798031003a 0x48425a83cf019d 0xdbc35240c381fe))) (q (q (w 0x36e15f819d06d2 0x864485899107bd 0x253c39380db0d92 0x17c6a1833f126e) (w 0x244052801b09e6 0x2c2698005046a 0x2b41eb80830632 0x95406440838016)) (q (w 0x29627980ab07be 0xc444fe82531891 0x161406140ab82c2 0xc6410c80ab01fe) (w 0x359c4dc80c28193 0xf7c03a857302c2 0x774267829f0192 0x29407d81b909e6))))) (q (q (q (q (w 0x1afa061c33f0632 0xc840a480cf00b6 0x2ac07f811b0242 0x6e400282350432) (w 0x13cc02f80a50106 0xc6400584d30122 0x46c30580b280b7 0x84c108816101ea)) (q (w 0x8d402d8b1900ea 0x29404181b9000a 0x134c04884f300be 0x253a02dc3190016) (w 0x17c00282350186 0x5c043809109e6 0x350c269800b0106 0x3e4245814880eb))) (q (q (w 0xcd40b081630236 0x34c0ee829f00b6 0x21c6a18075117a 0x5c0dc8005046a) (w 0x13cc02f80a50106 0xc6400584d30122 0x18a2002c00b015a 0x12005c911004e)) (q (w 0x16e42ea400580e2 0x1600289ea804f 0x16e44c182fd0a89 0x16e63f861f0d9a) (w 0x119428b85b916d5 0x16e02d83810bfe 0x17e3e387d10fae 0x382038c0e90141)))) (q (q (q (w 0x144134075890e 0x81410184b0800b 0x10ec2be809c8107 0xe9c02e892e8123) (w 0x28c17a4005800a 0x2761b3800480bb 0x12050c2e90009 0x9e400240b38722)) (q (w 0x32627e80048187 0x12069c37b0009 0xe5c00240db86fe 0x38e04e826881c3) (w 0x12074c09d05c5 0x294400240f5873e 0x4461d1800481f3 0x12089c37d0009))) (q (q (w 0xddc002411986ea 0x48617880048237 0x326a092c3950009 0x17dc0024127813a) (w 0x4c62fe8004825f 0x12099c09d02b9 0x36c4002413b9aee 0x5262c98004827b)) (q (w 0x19620a5cb590009 0x274293414f813a 0x56e2f1800482b3 0x120aec40d0009) (w 0x2cdc002415f82d2 0x59e1fe800482c3 0xa3a0b4c09d049d 0x29c002416b813a)))))))) (q (q (q (q (q (q (q (w 0x39e04e80e6814f 0x142002c29b0009 0x2740444051813a 0x233c2e688928113) (w 0x96c4e484cf0fb6 0x18cc709409d8036 0x200400d408b8116 0x30bc14682df067e)) (q (w 0x360c0018d1d161e 0xa340b3805c82e3 0x18c20b3c54f00bb 0x1b0463c80e7007e) (w 0x10dc41e403f822a 0x5d64d583b281cf 0x22c20c0c33f01d9 0x1b54068418389d2))) (q (q (w 0x34615f85db054e 0x20520c5c7390251 0x4351809f02d6 0x4cc4f988bf0212) (w 0x88410f810b00ae 0x27c40a886cb18ba 0x7e419f8727168e 0x607c82bf064e)) (q (w 0x31fc1428bc5024d 0xce15f80330bb6 0x15e0fc81050fd1 0x27e4f8813f0765) (w 0x36a082c6a301c5 0xd0c03341098b52 0x34ea01bc03709aa 0x2cc0a64067868e)))) (q (q (q (w 0x4ce20f813c824f 0x1e2453c84d11545 0x48e25788630246 0x47662e811d0f19) (w 0x13d427f840f00ed 0x2cc09281490abe 0x191203bc51b1782 0x1d403b80e10212)) (q (w 0x3e404180c9015e 0x146c18986030052 0xd7452a84b880eb 0x4bc1e081191b16) (w 0xa403a80110146 0x16c41e40118a36 0x1ac03c8a97106a 0x16a406d82df0192))) (q (q (w 0x19140cc83350b4e 0x7d407081611b16 0xc4c07c805f0a36 0x18c00d81230336) (w 0x4600886030052 0x25e419a83811b15 0x146c5ef8a3b13e2 0x16e07c806300be)) (q (w 0x1c9c06983351b15 0x1c0405180c50782 0x4ec0d688eb0d8e 0x146c008816501d6) (w 0x16c18980f900be 0x66c031801b0246 0x1e12008c6030052 0x2a5c2b8883500b2))))) (q (q (q (q (w 0x12e42658b35011a 0x191c19a835d0a2e 0x3e402f851b1b16 0x4bc031801b0336) (w 0xf0408c83c105be 0x3405186030052 0x36a006c0290022 0x28409785a90176)) (q (w 0xc3c0a4835d0c8a 0xc4c28d86010972 0x3462388e48023 0x3607a80290022) (w 0x3402dcac114b5 0x146c07a80290022 0x13cc1f080ce801b 0x1efc393402981f2))) (q (q (w 0xf340148251057e 0x192429185b90b86 0xbc54380f90c8e 0x740af813680bf) (w 0x23ec49d406b89e6 0x190c2fd81a5028e 0x3840c18d270b72 0xafc095805f00eb)) (q (w 0x1b2448586c711d6 0x94439386cb13e6 0x34543802f00d6 0x192202fc0f900c6) (w 0x23ac15f8075004e 0x27cc364890b0d8e 0x2a1c12887270d96 0xc409580f900c6)))) (q (q (q (w 0x17e017800d00be 0x251401f8c430361 0x8641e784b50df6 0x13cc11a8673019e) (w 0xfe00d84d301f2 0xa0441e8e3701d9 0x9440868a130fae 0x224a035c063150e)) (q (w 0x25143a28d050c36 0xf3c25a86fb136e 0x8c41ef85e90ae6 0xfc098814b001e) (w 0x2b4c03584f3046a 0x3e402f801b0336 0x18c0068a8709a6 0x16cc61a8470801f))) (q (q (w 0x148c28c811b0e56 0x24c0958a2d0c92 0x164433403f8b7a 0x1f1c431885d0f12) (w 0x23ac363809e80b3 0x222202fcd05011a 0x17c3c68887075e 0x1f6c0ac80ee80d7)) (q (w 0x1dfc3e887c318ae 0x66c0df805900d6 0x18c007803f0036 0x3454384d301f2) (w 0x21740da8866801f 0x32a02cc7c71056 0x17ec1268e2d18ba 0x132c52b83931582)))))) (q (q (q (q (q (w 0x242c36388eb015a 0x3e400b87270d92 0x192407081f280d7 0x349c24185b9183e) (w 0x27cc03585470202 0x16409587270d96 0x3c0568017033e 0x1ae07c800d150e)) (q (w 0x3c03584fb005d 0x16602c878880d7 0x2344298e3913e1 0x1d62bc80810c9a) (w 0x624621808d0239 0x1c9c15f86c713e2 0x20f471b818080ef 0x1de03b828111b2))) (q (q (w 0x1f5c3e98b250fb5 0x2a1c02c807500ee 0x5742cb8c1e80b3 0x16203ac411026a) (w 0x6c0cd807509f6 0x3e400780ad00d6 0x11a2006c0f5001a 0x1a1c13389f3004e)) (q (w 0xafc0468d0511e6 0x6ac342400f81f2 0x20ac42e886f000a 0x20f2002c4d3046a) (w 0x1a1415f88d90356 0x3e40468d0513e2 0x224c04b8726804f 0x14013888f105e)))) (q (q (q (w 0x16269823501f2 0x51467f815b0319 0x133412240278a36 0x3468e4059811a) (w 0x3e402c82ca80d7 0x34035888d161e 0x3416c800d185e 0x296c187400d8222)) (q (w 0x16628d89df0dda 0x22d445e88f70c69 0x1ae07c883517ae 0x16e28d805b0021) (w 0x34dc16582df1a01 0xbf402440218042 0x21bc26d8a2280ef 0x1c2c3a78077150e))) (q (q (w 0x219c43181030112 0x1043e387891056 0x3407c84d301ea 0x644f680f280ef) (w 0x12407c80f50082 0x46404d8b868093 0x12607a80490782 0x20630c8c4f0131)) (q (w 0x46c656857b0799 0x17ec23e8bc10032 0x18ac07a81830102 0x192403c81548107) (w 0x99c2d485ad054e 0x3e404180e101b6 0x1e744b788408107 0xec126808100f2))))) (q (q (q (q (w 0xd341ed85fb0032 0x3e4020864b0962 0x6b200cc62b01ea 0x250c1378c931c62) (w 0x18ac00c808302ca 0x3e407a8041005e 0x27b460e40198092 0x3d428085150c8e)) (q (w 0x156c607403b8242 0x16c42dc8943102a 0x464089803b0ada 0x1b1c48d88eb0032) (w 0x104364806b1216 0x1245d986cb13e6 0x3e401782bf01ea 0x124543802f00ee))) (q (q (w 0x2e1a00cc00d01ea 0x1154241862b09ba 0x6600680f50032 0x1f1c3c480a910c5) (w 0x10607a801b0077 0x12624d840709fd 0x1241e0811914a9 0x6407a80110093)) (q (w 0x2e0c03780ce8023 0x16d40a5864b07ba 0x3d407c84f30be6 0xc8428389fe80df) (w 0x260c25980e70a76 0x1b340c489b71216 0x1de00d86c70d92 0x38dc1d7817f18b1)))) (q (q (q (w 0x20f43cc88d91196 0x2ecc39382b30fae 0x66c00d810d00ee 0xfa4003407795a6) (w 0x4cc0a580c9048e 0x1e279806f0262 0x1040088a8700ed 0x3400380f501f2)) (q (w 0x159443740118032 0x1e24415886b10ce 0x3340ab873e80df 0x1e54259849313e2) (w 0x8846ea893b0fa6 0x39c18f832118e6 0x26dc485867d00ae 0x1b24475891b0312))) (q (q (w 0x66c15f87270d8e 0x1de00d8a8700de 0x1f5c644845d0eed 0x16c543806f00ee) (w 0x6400d819b0022 0x3400380f501f2 0x101408c862a8023 0x1f6a00cc4570eaa)) (q (w 0xb63e187d1005a 0x117c3b883af0edd 0x16c22f875880b7 0x6c01d802d1912) (w 0x24422d8a870336 0x3d407c80110032 0x16e1468011801a 0x2c82040c1190545))))))) (q (q (q (q (q (q (w 0x12e45dc8c4704d6 0x3d4013835d04a6 0xd6a013c127001a 0x9c0b78a5b0102) (w 0x3d402d801b0c22 0x120442040278022 0x3e43c2883d106a 0x3e400d803b0042)) (q (w 0x3d402d80270022 0x86008800d0cd6 0x17bc17a81210145 0x16c01080110a9e) (w 0x124c1828106804f 0xdc15a82b917ce 0xca40ba84d502b2 0x230c40188d91c6e))) (q (q (w 0x1dc3eb883d0f32 0x840138a8700de 0x3d402d801b01f2 0x164024402189a6) (w 0x34010805b06a2 0xde02d8040804f 0x31ec1d7845f0edd 0x30bc07c8c890596)) (q (w 0x66c00d8011006e 0x16c0138a870042 0x44335800d01ea 0x1d4031400d801a) (w 0x2a92006c111001a 0x1192008c9dd0a26 0x12e42af81490b8a 0x2862010c00d1a0e)))) (q (q (q (w 0xc5c4658b8d120e 0x2372013c7d70502 0x214c10b8283066e 0x2e341248681190a) (w 0x38dc4618027022a 0x21ac1408803111e 0x9e07c84d30fae 0xce36383370065)) (q (w 0x3e415e8c350ec5 0xee0288ae0806f 0x134c07c88eb0312 0x1a44884041822a) (w 0x12600683130042 0x1aac4c789cd0075 0x45426980f90d4e 0x24a428485368077))) (q (q (w 0x3e400e80ff00a3 0x4542678438803b 0x2fcc42e801d0036 0x20ac269823501f2) (w 0x218c4378861000e 0x30c216401d8092 0x15b401480c7079a 0xa6279803102be)) (q (w 0x454002800f0c61 0x6c00384d3046a 0x7040b4400f8052 0x20d44198c431392) (w 0x3e400787e1106e 0x1c00e84d3046a 0x12007c0490052 0x3c41e8243022a))))) (q (q (q (q (w 0x12400380290036 0x42002c4d3046a 0x14407f84c70996 0x2fcc42e8315079e) (w 0x2fc2298766801f 0x22439780ff1b7e 0x15242b1871d11d2 0x15d4006800f008e)) (q (w 0x3e426988670442 0x2f9c2838cf8801f 0x133c04486fb0e16 0x3c008c01b022a) (w 0x218c437886710c2 0x1407c84d31056 0x3214449400f8092 0x3174190401d98e6))) (q (q (w 0x27c4363808d0312 0xafc00e833f0e4e 0x246401c8012803b 0x1dec2b38453079e) (w 0x31cc044894d0e3a 0x134c00680f9119e 0x114c31580128053 0xc8418f8aed05be)) (q (w 0x1c9c64486c70312 0x11c2a48029067e 0x3e415f800d003a 0x5f4582817a8053) (w 0x22f44588893011a 0xc615f88c71016 0x3e4443808d0001 0x3174286817a8003)))) (q (q (q (w 0x2e415f8b4702a2 0xe639386cb13e6 0xe404281570209 0x3442ea82870002) (w 0x246c03589f300ae 0x1c9c36386c90d96 0x3e415f8031067e 0x25403c80b48003)) (q (w 0x158c1e7857701ee 0x1aac52489cd0ace 0x31cc45886d50d4e 0xc621d88cf1016) (w 0x176c278894315d9 0xcfc39386c71236 0x152465682670062 0x13840008047017e))) (q (q (w 0x3401480ff0216 0xafc00280490b3a 0xca000c0f9001e 0x27146a880410076) (w 0x233c4058c73117a 0x45407c82bf118e 0x22a42868cf88063 0x1044c18ae1116a)) (q (w 0x27c436386cd11d6 0x454018833f0e4e 0x142ce80010036 0x3e400782bf0092) (w 0x20bc0be80248003 0x9641b87e1057e 0x1344f8818b12f1 0x14741814031857e)))))) (q (q (q (q (q (w 0x4c09c87a502da 0x27246e04013801a 0x2a0422980130067 0x20dc3f080f90062) (w 0x4e4208575106a 0x5cc2b182230045 0x1344b6871d02ee 0x35c006814101f2)) (q (w 0x2fc2a48cad04ce 0x3407c84af008e 0x3fc41c88370fc2 0x15d401280130066) (w 0x20d441988391082 0x3e400782bf0002 0x182000c049000a 0x1f6c39382210aea))) (q (q (w 0x1f1c3e181ef0fa6 0x3e400280490002 0x143402080bc8003 0x38dc00d80e501da) (w 0x22b445c82431196 0xbc41e88d91bb6 0x1400080f90fae 0x82000c0f50092)) (q (w 0x16f4189854513da 0x3e00381be800b 0x6c601811502f1 0x2184415885d007e) (w 0x4e07c8001001e 0x218400980190021 0x20ac431886f10ce 0x1400784d301f2)))) (q (q (q (w 0x45407e40118002 0x210446788b11126 0x1401f801b01f2 0x1144444013801e) (w 0xcfc0a1805f0d9a 0x1b45164023822a 0x9607c80370a46 0x1bec63b850f0139)) (q (w 0x6c012804d0dde 0x20dc3f08005007e 0x310c4178839106a 0x4c011883301f2) (w 0x3c07c803f0036 0x8e22f877a8027 0x25340114025857a 0x21046398115004a))) (q (q (w 0x31e43b08bd68047 0x1b1c36681891306 0x1d52012c33f0286 0xc63d280e10b2e) (w 0x2d441c080430809 0x16f4018818f0a3a 0x644e48833106a 0x117c3b14031800a)) (q (w 0x8c0128031057a 0x4400980190036 0x4002800f01f2 0x6c00c803e801f) (w 0x1400787c7005a 0xc4a000c0f50002 0x1600684f90042 0x74013400f8002))))) (q (q (q (q (w 0x1602008c11501f2 0xb3c27d886b0aea 0x3c437800d10ba 0x405688670442) (w 0xaa2009c0f91056 0x2e8434386a90b42 0x1d9c06c807f0f52 0x4c00680f9059e)) (q (w 0x20ac43388610442 0x4e00080ad01f2 0x10c4560851916ad 0x7407f857b08e6) (w 0x139c0f0802f0202 0x3416780ad01f2 0x6c27d8010803b 0x4056859d003a))) (q (q (w 0x239a008c013001e 0x38c32485b30096 0x195c41e869d0b7a 0xd8c16282670252) (w 0x1d8c1c0838b199e 0x1b1c1678d2300ce 0x1a1c47589f30d52 0x310c41787a51742)) (q (w 0x20cc42080551072 0x3e400887e1106e 0x4056859d001a 0x1152008c013001e) (w 0x640178029025a 0xcfc6394019801a 0x1d6a00ec9f1138a 0x1dbc57683d90666)))) (q (q (q (w 0x1fc15e801c8043 0x6400d81150042 0x3407c82cf01b2 0x3c0098011015a) (w 0x13c01e40118002 0x101411180e307e6 0x20f4154866d0d3a 0x19c435482090cae)) (q (w 0xe2c1c4834b0252 0x25b439c86870702 0x6146e584ed02a2 0xb3c3b18a81057a) (w 0x1f842ce800d0282 0x3e441c8841106e 0x20cc02a87a502da 0x3c05680130022))) (q (q (w 0x81c071400f8002 0x3c435986a101d2 0x1f403d80d50012 0x62415486d50642) (w 0xd8c05b86c71236 0xaf400281ef0fb6 0x167400682cf0eba 0x8843e387bd0002)) (q (w 0x1f0c26982350fa6 0x607a80f9001e 0x168a002c01f0019 0x5e41e7856b0b1a) (w 0x4c46d08bf91c26 0x13cc00381bf0296 0x1044002801701f2 0x2600080fb022a))))))))) (q (q (q (q (q (w 0x53c4a281730365 0x85c2b180c10e3a 0xce41a08ca10e26 0x3c15b86ac801f) (w 0x8842ba8a0d09a6 0x3e08a84cf01f2 0x11fc2b189e917cd 0x8243898157042e)) (q (w 0xce41a084d31942 0x45407c8221141a 0x2f9c28385388023 0x1cbc39b89b71306) (w 0x3c00882b70bae 0x3e07c84cf0aea 0x462de81cf0c91 0x24032800f1c25))) (q (q (w 0x16743f4886510c6 0x61c00281e701f6 0x420880e10022 0x32ac01580348013) (w 0x3e279800d07be 0x94c05580dd02c5 0x4c4633800f0462 0x1c04380a50296)) (q (w 0x6e400680f909e6 0x44002895f002e 0x1e000841101c2 0x23dc190811f0d79) (w 0xcfc15f800717ae 0x54c08a8009039a 0x61c00281e701f6 0x420880e10022)))) (q (q (q (w 0x14c047400781f2 0xf4433382a90daa 0x24d43a78117021e 0x8842ba8d67141a) (w 0x1f4c0f782bf099e 0x1ef43e382350fa2 0x79c0088187000e 0x104407c80e1000a)) (q (w 0x54c4af80b109a6 0x3d4053800101f6 0x3400081b90822 0x34ac0ca8d1c8003) (w 0xb7c38488010312 0x127403983c10036 0x16245b083cd0b5e 0x24440058651066a))) (q (q (w 0x9cc0928465086a 0x49c28d8d730cd2 0x1600080f9001a 0x1c406f8d730c81) (w 0x342c180150a36 0x2c3c0008167000a 0x461740058002 0x468e4005800a)) (q (w 0x260c0f889d0800f 0x1c2426786bf0312 0x31ec19f801b05be 0x1c6c1828d0006) (w 0x458780050002 0xb62001c001185e 0x22a001c0030002 0x5ba001c0030002))))) (q (q (w 0x1dba002c00d09f2 0xcfc08a816d1912 0x5c45878d390036 0x3e400381a11b06) (w 0x1400682cf0002 0x7b405340058006 0x1fc0c04009801a 0x6c08a8d830042)) (q (w 0x68414b8b0f00ba 0x24002854f000e 0x400680f9059e 0x160008c2f0006) (w 0xc0dc80a70821 0x416c8005001a 0x222 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2011 104)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4008,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2994⟩,⟨⟨Z309,Z4097,Z309,Z309⟩,Z1076,Z2089,Z3445⟩,⟨Z513,(R u18 Z1299 18),Z2272,Z3758⟩,⟨Z650,Z1500,Z2673,Z3921⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4029,(R u1 Z100 1),(R u1 Z100 1)⟩,Z935,(R (R Z1900 u97 97) u109 109),Z3117⟩,⟨⟨Z341,Z4121,Z341,Z341⟩,Z1129,(R u98 Z2152 98),Z3521⟩,⟨Z543,(R (R Z1366 u31 31) u59 59),Z2342,Z3795⟩,⟨Z720,(R u127 (R u95 Z1594 95) 127),(R u61 Z2708 61),Z3942⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,Z970,(R (R (R Z1983 u40 40) u47 47) u55 55),(R u126 Z3223 126)⟩,⟨⟨(R u104 Z388 104),Z4143,(R u104 Z388 104),(R u104 Z388 104)⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z565,Z1403,Z2474,Z3849⟩,⟨Z781,(R u34 Z1720 34),Z2783,Z3963⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4069 u96 96) u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1011 82),(R u104 Z2051 104),Z3333⟩,⟨(R u65 Z440 65),Z1251,Z2253,Z3651⟩,⟨Z616,(R Z1443 u96 96),(R (R Z2615 u55 55) u59 59),Z3900⟩,⟨Z805,Z1780,Z2912,Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),(R u104 (R u98 Z1837 98) 104),(R u126 Z3003 126)⟩,⟨⟨Z317,Z4105,Z317,Z317⟩,(R u18 Z1087 18),Z2106,Z3465⟩,⟨Z522,(R u82 Z1319 82),(R u61 Z2284 61),Z3763⟩,⟨(R Z668 u109 109),Z1512,Z2681,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,Z949,(R u104 (R u98 Z1932 98) 104),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z347,(R Z4127 u109 109),Z347,Z347⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3540⟩,⟨Z547,Z1370,(R u126 Z2369 126),Z3816⟩,⟨Z724,(R u127 (R u95 Z1599 95) 127),Z2733,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4054,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z981 18),(R u104 Z1991 104),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,Z1202,(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨Z588,Z1411,Z2488,Z3861⟩,⟨Z785,(R u98 Z1736 98),(R u126 Z2794 126),Z3967⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4074 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1048,(R u104 Z2055 104),Z3351⟩,⟨(R u65 Z447 65),Z1268,Z2257,Z3683⟩,⟨Z620,(R u61 Z1454 61),Z2623,Z3904⟩,⟨Z812,Z1791,(R u61 Z2931 61),(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4019 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),(R u98 Z1841 98),Z3071⟩,⟨⟨Z328,Z4111,Z328,Z328⟩,(R u18 Z1095 18),Z2117,Z3491⟩,⟨Z529,(R u82 Z1328 82),(R u61 Z2295 61),Z3773⟩,⟨Z690,(R u126 Z1533 126),Z2691,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,(R u104 (R u98 Z1943 98) 104),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z353,(R Z4131 u109 109),Z353,Z353⟩,(R Z1178 u119 119),(R (R Z2191 u47 47) u59 59),Z3553⟩,⟨Z556,(R u95 Z1384 95),(R u126 Z2375 126),Z3828⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3952⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z997 82),(R u104 Z2040 104),Z3318⟩,⟨⟨(R u1 Z415 1),Z4158,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1215,Z2230,Z3620⟩,⟨Z598,Z1424,(R (R Z2538 u97 97) u114 114),Z3866⟩,⟨Z790,Z1763,(R (R (R Z2880 u40 40) u55 55) u64 64),Z3972⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,Z1058,(R u104 Z2059 104),Z3395⟩,⟨Z455,Z1280,Z2262,Z3706⟩,⟨Z630,(R u61 Z1466 61),(R (R Z2646 u119 119) u123 123),Z3909⟩,⟨Z821,(R Z1796 u97 97),Z2958,Z3995⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4024 u109 109),Z88,Z88⟩,Z917,Z1867,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z332,Z4116,Z332,Z332⟩,(R u82 Z1113 82),(R u34 Z2137 34),Z3500⟩,⟨Z536,Z1341,Z2330,Z3789⟩,⟨Z712,(R u126 Z1545 126),(R Z2697 u114 114),Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z964,(R u98 Z1950 98),(R (R u61 Z3149 61) u62 62)⟩,⟨⟨Z380,Z4137,Z380,Z380⟩,Z1187,Z2198,Z3572⟩,⟨Z561,Z1398,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3832⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2753,Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4063,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1007 82),(R u104 Z2044 104),Z3324⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1230 u96 96),Z2240,Z3641⟩,⟨Z612,Z1436,(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨Z794,Z1770,(R u104 Z2897 104),Z3978⟩⟩,⟨⟨⟨Z300,Z4087,Z300,Z300⟩,Z1069,Z2065,Z3418⟩,⟨Z498,(R u18 Z1290 18),Z2268,Z3722⟩,⟨Z634,Z1478,Z2655,Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4009,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2995⟩,⟨⟨Z310,Z4099,Z310,Z310⟩,(R u18 Z1077 18),Z2093,Z3460⟩,⟨Z518,(R u18 Z1303 18),Z2274,Z3760⟩,⟨Z652,Z1501,Z2678,Z3922⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4030,(R u1 Z101 1),(R u1 Z101 1)⟩,Z936,(R (R Z1903 u97 97) u109 109),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z342,Z4122,Z342,Z342⟩,Z1135,(R u98 Z2154 98),Z3524⟩,⟨Z544,(R (R Z1367 u31 31) u59 59),Z2344,Z3799⟩,⟨Z721,(R u127 (R u95 Z1595 95) 127),(R u61 Z2709 61),Z3943⟩⟩,⟨⟨⟨Z184,(R Z4050 u96 96),Z184,Z184⟩,(R u18 Z971 18),(R (R Z1984 u47 47) u55 55),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u104 Z392 104),Z4145,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1197,(R Z2218 u111 111),Z3602⟩,⟨Z571,Z1404,(R u104 Z2476 104),Z3854⟩,⟨Z782,(R u34 Z1723 34),(R u126 Z2787 126),Z3964⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4070 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1012 82),(R u104 Z2052 104),Z3335⟩,⟨(R u65 Z441 65),Z1260,Z2254,Z3661⟩,⟨Z617,(R Z1445 u96 96),(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨Z807,Z1781,(R u61 Z2917 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),(R u104 (R u98 Z1838 98) 104),(R u126 Z3004 126)⟩,⟨⟨Z318,Z4108,Z318,Z318⟩,(R u18 Z1089 18),(R (R Z2112 u97 97) u109 109),Z3467⟩,⟨Z524,(R u82 Z1322 82),Z2285,Z3764⟩,⟨(R Z669 u109 109),Z1514,Z2682,Z3926⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4035 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z950,(R u98 Z1936 98),(R Z3123 u128 128)⟩,⟨⟨Z350,(R Z4128 u109 109),Z350,Z350⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3542⟩,⟨Z548,(R u95 Z1372 95),Z2370,Z3817⟩,⟨Z729,(R (R u95 Z1600 95) u96 96),Z2736,Z3949⟩⟩,⟨⟨⟨Z194,(R Z4055 u109 109),Z194,Z194⟩,(R u18 Z983 18),Z1997,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,Z1205,Z2223,Z3617⟩,⟨Z592,Z1412,Z2513,Z3862⟩,⟨Z786,(R u98 Z1739 98),(R u126 Z2799 126),Z3969⟩⟩,⟨⟨⟨Z244,(R Z4075 u96 96),Z244,Z244⟩,Z1051,(R u104 Z2056 104),Z3352⟩,⟨(R u65 Z449 65),Z1271,Z2258,Z3684⟩,⟨Z621,(R u61 Z1456 61),(R (R Z2641 u119 119) u123 123),Z3906⟩,⟨Z814,Z1792,Z2946,(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),Z1852,Z3091⟩,⟨⟨Z329,Z4112,Z329,Z329⟩,(R u82 Z1103 82),(R u34 Z2125 34),Z3493⟩,⟨Z530,(R u82 Z1329 82),(R u61 Z2296 61),Z3774⟩,⟨Z702,Z1534,Z2692,Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,Z961,(R u104 (R u98 Z1944 98) 104),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z374,Z4133,Z374,Z374⟩,Z1182,(R (R Z2193 u47 47) u59 59),Z3559⟩,⟨Z557,(R Z1391 u123 123),(R Z2377 u109 109),Z3829⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3955⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),(R u104 Z2041 104),Z3319⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,Z2231,Z3632⟩,⟨Z599,Z1428,(R (R Z2539 u97 97) u114 114),Z3868⟩,⟨Z791,Z1765,(R (R Z2881 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,Z1059,(R u104 Z2060 104),Z3397⟩,⟨(R Z484 u2 2),Z1282,Z2265,Z3716⟩,⟨Z631,(R u61 Z1467 61),Z2647,Z3912⟩,⟨(R Z824 u96 96),Z1799,(R (R Z2959 u123 123) u125 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4025,(R u1 Z90 1),(R u1 Z90 1)⟩,Z922,Z1877,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z333,Z4118,Z333,Z333⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3506⟩,⟨Z539,Z1349,Z2331,Z3791⟩,⟨Z716,(R u126 Z1546 126),(R Z2699 u114 114),Z3937⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,Z965,Z1958,(R u126 Z3220 126)⟩,⟨⟨(R u104 Z383 104),Z4138,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1189,Z2200,Z3575⟩,⟨Z562,Z1399,(R (R Z2458 u47 47) u64 64),Z3842⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),(R Z2778 u62 62),Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4065 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1008 82),(R u104 Z2045 104),Z3325⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1232 u96 96),Z2242,Z3642⟩,⟨Z613,Z1440,(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨Z795,Z1777,(R u104 Z2901 104),Z3979⟩⟩,⟨⟨⟨Z303,Z4091,Z303,Z303⟩,Z1070,Z2068,Z3424⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),Z2269,Z3724⟩,⟨Z643,Z1479,Z2665,Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),Z2965,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4010,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R u126 Z2997 126)⟩,⟨⟨Z314,Z4103,Z314,Z314⟩,(R u18 Z1081 18),Z2094,Z3463⟩,⟨Z519,(R u18 Z1306 18),Z2275,Z3761⟩,⟨(R Z666 u109 109),Z1502,Z2679,Z3923⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,Z938,Z1905,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z344,(R Z4124 u109 109),Z344,Z344⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3536⟩,⟨Z545,(R u95 Z1368 95),(R u126 Z2367 126),Z3800⟩,⟨Z722,(R u127 (R u95 Z1597 95) 127),(R u61 Z2720 61),Z3944⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,(R u18 Z972 18),(R u104 Z1985 104),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u104 Z395 104),Z4147,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1199,(R (R Z2219 u111 111) u123 123),Z3613⟩,⟨Z572,Z1406,(R u104 Z2479 104),Z3858⟩,⟨Z783,(R u34 (R Z1729 u2 2) 34),(R u126 Z2788 126),Z3965⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4071 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1021,(R u104 Z2053 104),Z3337⟩,⟨(R u65 Z443 65),Z1265,Z2255,Z3670⟩,⟨Z618,(R Z1446 u96 96),(R (R Z2619 u55 55) u59 59),Z3902⟩,⟨Z808,Z1789,(R u61 Z2919 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R u98 Z1839 98),(R u126 Z3010 126)⟩,⟨⟨Z320,Z4109,Z320,Z320⟩,(R u18 Z1093 18),(R (R Z2115 u97 97) u109 109),Z3488⟩,⟨Z525,(R u82 Z1323 82),(R u61 Z2286 61),Z3765⟩,⟨(R Z670 u109 109),(R Z1525 u62 62),Z2683,Z3928⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,Z951,(R u98 Z1937 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z351,(R Z4129 u109 109),Z351,Z351⟩,(R u95 Z1157 95),Z2166,Z3543⟩,⟨Z551,(R u95 Z1378 95),(R u126 Z2371 126),Z3823⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,Z2745,Z3950⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4056,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z984 18),(R (R Z2010 u111 111) u119 119),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4155,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1212,Z2226,Z3618⟩,⟨Z594,Z1413,Z2525,Z3863⟩,⟨Z787,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2802 u114 114),Z3970⟩⟩,⟨⟨⟨Z262,(R Z4076 u96 96),Z262,Z262⟩,Z1053,(R u104 Z2057 104),Z3357⟩,⟨(R u65 Z450 65),Z1274,Z2259,Z3686⟩,⟨Z622,(R u61 Z1457 61),(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨Z816,(R Z1794 u97 97),Z2947,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z910 82),Z1854,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z330,(R Z4114 u109 109),Z330,Z330⟩,(R u82 Z1107 82),(R u34 Z2128 34),Z3495⟩,⟨Z531,(R u82 Z1332 82),(R Z2298 u47 47),Z3784⟩,⟨Z704,(R u126 Z1535 126),Z2693,Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,(R u98 Z1948 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R Z377 u40 40),Z4135,(R Z377 u40 40),(R Z377 u40 40)⟩,Z1184,(R (R Z2195 u47 47) u59 59),Z3560⟩,⟨Z558,Z1394,Z2435,Z3830⟩,⟨(R u95 Z756 95),(R (R Z1630 u31 31) u64 64),(R Z2751 u125 125),Z3956⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4061,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),(R u104 Z2042 104),Z3321⟩,⟨⟨(R u1 Z420 1),Z4160,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,Z2233,Z3635⟩,⟨Z604,Z1429,(R u34 (R u18 Z2551 18) 34),Z3872⟩,⟨Z792,Z1768,(R (R (R Z2883 u40 40) u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4083 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1064,(R u104 Z2063 104),Z3399⟩,⟨Z486,Z1285,Z2266,Z3719⟩,⟨Z632,(R u95 Z1474 95),Z2652,Z3913⟩,⟨(R Z826 u96 96),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,Z1881,Z3112⟩,⟨⟨Z335,Z4119,Z335,Z335⟩,(R u82 Z1120 82),(R u98 Z2148 98),Z3517⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),Z2333,Z3792⟩,⟨Z718,(R Z1547 u96 96),Z2700,Z3938⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4046,(R Z165 u2 2),(R Z165 u2 2)⟩,Z966,(R (R (R Z1979 u40 40) u47 47) u55 55),(R u126 Z3221 126)⟩,⟨⟨Z384,Z4139,Z384,Z384⟩,Z1190,Z2205,Z3577⟩,⟨Z563,Z1400,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3847⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R u126 Z2781 126),Z3961⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4067 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1009 82),(R u104 Z2046 104),Z3327⟩,⟨(R u65 Z434 65),(R Z1233 u96 96),Z2250,Z3644⟩,⟨Z614,(R Z1441 u96 96),Z2594,Z3897⟩,⟨Z796,Z1778,(R u104 Z2904 104),Z3981⟩⟩,⟨⟨⟨Z306,Z4093,Z306,Z306⟩,Z1072,Z2076,Z3434⟩,⟨(R Z510 u66 66),(R u18 Z1296 18),Z2270,Z3741⟩,⟨Z646,(R u95 Z1484 95),Z2670,Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R Z2990 u62 62),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4011,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z894 18),(R u104 (R u98 Z1836 98) 104),(R u126 Z2998 126)⟩,⟨⟨Z315,(R Z4104 u109 109),Z315,Z315⟩,(R u18 Z1083 18),Z2100,Z3464⟩,⟨Z521,(R u82 Z1316 82),(R u61 Z2282 61),Z3762⟩,⟨(R Z667 u109 109),Z1503,Z2680,Z3924⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,Z940,(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z345,(R Z4125 u109 109),Z345,Z345⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3539⟩,⟨Z546,Z1369,Z2368,Z3813⟩,⟨Z723,(R u127 (R u95 Z1598 95) 127),Z2732,Z3945⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4053,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z973 18),(R u104 Z1988 104),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R u104 Z399 104),Z4149,(R u104 Z399 104),(R u104 Z399 104)⟩,Z1200,(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨Z575,Z1407,(R (R Z2484 u111 111) u128 128),Z3860⟩,⟨Z784,(R u98 Z1735 98),(R u126 Z2793 126),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4073 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,(R u104 Z2054 104),Z3339⟩,⟨(R u65 Z446 65),Z1267,Z2256,Z3680⟩,⟨Z619,Z1447,(R (R Z2620 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨Z810,Z1790,(R u61 Z2930 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R u98 Z1840 98),(R Z3015 u114 114)⟩,⟨⟨Z322,Z4110,Z322,Z322⟩,(R u18 Z1094 18),(R (R Z2116 u97 97) u109 109),Z3489⟩,⟨Z528,(R u82 Z1325 82),(R u61 Z2293 61),Z3769⟩,⟨Z671,Z1532,Z2690,Z3929⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,Z952,(R u104 (R u98 Z1942 98) 104),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z352,(R Z4130 u109 109),Z352,Z352⟩,(R u95 Z1166 95),Z2170,Z3547⟩,⟨Z554,(R u95 Z1379 95),(R u126 Z2374 126),Z3826⟩,⟨(R (R Z748 u31 31) u47 47),Z1623,(R (R Z2747 u119 119) u125 125),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4057,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z985 18),(R u104 Z2039 104),Z3317⟩,⟨⟨(R u1 Z414 1),Z4156,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1214,Z2229,Z3619⟩,⟨Z595,Z1423,(R (R Z2537 u97 97) u114 114),Z3864⟩,⟨Z789,Z1746,Z2859,(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z275,(R Z4077 u96 96),Z275,Z275⟩,Z1057,(R u104 Z2058 104),Z3384⟩,⟨(R u65 Z452 65),Z1277,Z2261,Z3688⟩,⟨Z628,(R u61 Z1465 61),(R (R Z2645 u119 119) u123 123),(R Z3908 u109 109)⟩,⟨Z818,(R Z1795 u97 97),Z2948,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4023,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1866,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,(R u82 Z1109 82),(R u34 Z2131 34),Z3496⟩,⟨Z532,Z1337,Z2329,Z3787⟩,⟨Z706,(R u126 Z1536 126),(R Z2696 u114 114),Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z963,(R u98 Z1949 98),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R Z378 u40 40),Z4136,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1186,(R (R Z2196 u47 47) u59 59),Z3561⟩,⟨Z559,Z1395,Z2448,Z3831⟩,⟨(R Z772 u111 111),(R (R Z1631 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3957⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),(R u104 Z2043 104),Z3323⟩,⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,Z2235,Z3639⟩,⟨Z607,Z1430,(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z793,Z1769,(R (R (R Z2884 u40 40) u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4085,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1065,Z2064,Z3417⟩,⟨Z497,Z1288,Z2267,Z3721⟩,⟨Z633,(R u95 Z1475 95),Z2653,Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4028,(R u1 Z99 1),(R u1 Z99 1)⟩,Z934,Z1894,Z3113⟩,⟨⟨Z340,Z4120,Z340,Z340⟩,Z1126,(R u98 Z2151 98),Z3519⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),Z2338,Z3794⟩,⟨Z719,(R u127 (R u95 Z1592 95) 127),(R u61 Z2705 61),Z3940⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,Z969,(R (R (R Z1982 u40 40) u47 47) u55 55),(R u126 Z3222 126)⟩,⟨⟨(R u104 Z386 104),Z4141,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1191,Z2211,Z3578⟩,⟨Z564,Z1401,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3848⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),Z2782,Z3962⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4068 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1010 82),(R u104 Z2047 104),Z3328⟩,⟨(R u65 Z437 65),Z1235,Z2252,Z3649⟩,⟨Z615,(R Z1442 u96 96),Z2604,Z3899⟩,⟨Z797,Z1779,(R (R Z2907 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨Z308,Z4095,Z308,Z308⟩,Z1074,Z2077,Z3439⟩,⟨Z512,(R u18 Z1297 18),Z2271,Z3756⟩,⟨Z647,(R Z1498 u125 125),Z2671,Z3919⟩,⟨(R u82 (R u65 Z859 65) 82),(R u104 (R u98 Z1826 98) 104),(R u126 Z2992 126),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
