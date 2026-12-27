import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2084043 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128656685744206) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 8265082710607389065360) (lf 3490077)) (node (lf 25840603750407) (lf 132503030849681) (lf 1810525) (lf 3244381)) (node (lf 30238650327059) (lf 102816351084699) (lf 2007269) (lf 10201096216)) (node (lf 8117288054694580748428) (lf 1663051) (lf 133605831098546) (lf 16241680498))) (node (node (node (lf 4764917767) (lf 133055537627226) (lf 4764917767) (lf 4764917767)) (lf 1450153) (lf 14832804051) (lf 3309867)) (node (lf 7600842271574514024582) (lf 6863008549520194945170) (lf 123709890977949) (lf 3342701)) (node (lf 819742003734659206) (lf 139100906021045) (lf 16712016041) (lf 102265050841116)) (node (lf 18144022470673) (lf 5436448781) (lf 942167) (lf 119858981978166))) (node (node (node (lf 92919001391241) (lf 136355146301546) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981793255562) (lf 48934106603545) (lf 3408193)) (node (lf 7674638256168252850316) (lf 2007221) (lf 1794255) (lf 3219847)) (node (lf 32437673615371) (lf 11953940565911115726914) (lf 129207784521898) (lf 102265185058846)) (node (lf 53330676293649) (lf 1504245711217672206) (lf 1711436585662906428) (lf 15369453626))) (node (node (lf 11476787339) (lf 96768768655502) (lf 136903761928345) (lf 3342667)) (node (lf 7748434236364146507923) (lf 16711606441) (lf 15101272273) (lf 9664380944)) (node (lf 120409073868939) (lf 113263121064070) (lf 1657386792527724592) (lf 12215148598)) (node (lf 1400995) (lf 62128917192777) (lf 3350935) (lf 16643981376)))) (node (node (node (node (lf 1335431) (lf 138552290541646) (lf 1335431) (lf 1335431)) (lf 12282355879) (lf 63228026216531) (lf 3473695)) (node (lf 87420906365067) (lf 1466419) (lf 53332555816989) (lf 3473761)) (node (lf 47832447049751) (lf 103366643761306) (lf 15571108038) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 99739700883462732043010058) (lf 136905641320661) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 15369764960) (lf 11208351879) (lf 11208351879)) (lf 1908905) (lf 16443449557) (lf 3522863)) (node (lf 79724190736521) (lf 1482805) (lf 139103322218709) (lf 3457393)) (node (lf 10330573015638421438472) (lf 138551150198964) (lf 136904835670185) (lf 10469687324)) (node (lf 35736342749209) (lf 14832738507) (lf 2039929) (lf 128655075131446))) (node (node (node (lf 900812294115631238) (lf 136355683172466) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234829) (lf 48934106505241) (lf 3522881)) (node (lf 1812111379) (lf 1499191) (lf 1843297) (lf 3473789)) (node (lf 50031738707979) (lf 1745101) (lf 110016824881924623227781164) (lf 10603905054)) (node (lf 88521223381137) (lf 1712209) (lf 139104664395965) (lf 136351925076026))) (node (node (lf 13624500363) (lf 35737416622121) (lf 51133398278171) (lf 3490127)) (node (lf 99516339626131) (lf 100067639099544) (lf 1859683) (lf 128652524994576)) (node (lf 85837127663781805736280084) (lf 5436416009) (lf 132506789224625) (lf 1335360)) (node (lf 10773348927599370633250) (lf 132505178595533) (lf 3547567) (lf 14630469699)))) (node (node (node (node (lf 89070240874630) (lf 1876054) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 133604958691475) (lf 3195173)) (node (lf 96216999387271) (lf 133602945179827) (lf 53332555767837) (lf 3309923)) (node (lf 100615985504407) (lf 35738222026797) (lf 1908841) (lf 131951596797976)) (node (lf 1288047087694594062) (lf 129207314784459) (lf 139104933028053) (lf 15369355310))) (node (node (node (lf 13356032135) (lf 15705350250) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 5973401671) (lf 3424567)) (node (lf 114908697043081) (lf 7852236853) (lf 139103322218653) (lf 3277173)) (node (lf 17044376608787) (lf 175926223011888) (lf 1630362445917470762) (lf 15369207836)) (node (lf 53330676293663) (lf 14027432077) (lf 136905641238745) (lf 138550679928886))) (node (node (lf 2885804043) (lf 1360113478899384334) (lf 66526963769417) (lf 3227973)) (node (lf 12013707411) (lf 12282388647) (lf 1585320401323098192) (lf 85771570872336)) (node (lf 102815008792731) (lf 1630279) (lf 139104396091597) (lf 15369224222)) (node (lf 1008894837821505688) (lf 53331750412361) (lf 139104060407996) (lf 704576))) (node (node (lf 112159850864778) (lf 62125695688721) (lf 1558296054712582170) (lf 3359063)) (node (lf 954862087250813074) (lf 136351522816152) (lf 1876069) (lf 85772107743256)) (node (lf 86322065875085) (lf 14564270279) (lf 132506722107568) (lf 704547)) (node (lf 1876137) (lf 132506252353741) (lf 3457297) (lf 16107044931)))) (node (node (node (node (lf 1543626759) (lf 16643981398) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 7852466261) (lf 3162407)) (node (lf 113811198697611) (lf 102816619585683) (lf 105181121531399715324264476) (lf 3457387)) (node (lf 711652314142883974) (lf 68723839311925) (lf 16712081641) (lf 86871887822876)) (node (lf 10671579287) (lf 1053962173398212746) (lf 9298276040562678857908) (lf 12214337590))) (node (node (node (lf 9740205152083657170950) (lf 16644874360) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167055019) (lf 5839052823) (lf 3506491)) (node (lf 114910844690577) (lf 12148170901) (lf 8265136760400524181660) (lf 3424633)) (node (lf 32437539397651) (lf 581699) (lf 130307900137643) (lf 136349911810076)) (node (lf 53330676293661) (lf 1695823) (lf 136905574121688) (lf 12482953274))) (node (node (lf 9597722763) (lf 96218744414351) (lf 136903762026649) (lf 3293511)) (node (lf 14161207443) (lf 100617260679318) (lf 12986944727638820388896) (lf 100065222246416)) (node (lf 102815008776339) (lf 12027664485213765386246) (lf 1135039063399366860) (lf 136350046027806)) (node (lf 352291) (lf 53331750412305) (lf 3195139) (lf 1876032))) (node (node (lf 43432789811215) (lf 62126769446953) (lf 121510733439131) (lf 3440987)) (node (lf 17044108140551) (lf 1414163272302936090) (lf 958565) (lf 95667712540696)) (node (lf 121508719763613) (lf 14027399305) (lf 133605898215603) (lf 15033172003)) (node (lf 10846928731713944436742) (lf 123709085524113) (lf 3522841) (lf 119860592590926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131955220676686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12282306727) (lf 8855378520966094717072) (lf 3359007)) (node (lf 43432789794823) (lf 132503030800529) (lf 53332555817045) (lf 3318163)) (node (lf 47830836371475) (lf 846779546229620890) (lf 15638225095) (lf 113259898847256)) (node (lf 8117414157133615939732) (lf 50033081294923) (lf 2007157) (lf 16643981347))) (node (node (node (lf 9597689991) (lf 136354072559706) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 16443416787) (lf 3359023)) (node (lf 1187857) (lf 8929061901273753084066) (lf 139103053766869) (lf 3285391)) (node (lf 1253401) (lf 139100906021021) (lf 136905372803273) (lf 10469507100)) (node (lf 35736342749213) (lf 7315628109) (lf 942135) (lf 123157516910646))) (node (node (node (lf 110511187435657) (lf 138554169589866) (lf 110511187435657) (lf 110511187435657)) (lf 1053944578863022218) (lf 53332287348809) (lf 3440961)) (node (lf 7674638256168252850312) (lf 12685058197) (lf 1794207) (lf 3375485)) (node (lf 50029859659787) (lf 1679561) (lf 1941613) (lf 10603724830)) (node (lf 88521357631641) (lf 14027448519) (lf 1711436585126035516) (lf 128655343566906))) (node (node (lf 13624270987) (lf 96218677297294) (lf 1117015867454554312) (lf 3359055)) (node (lf 46731190542357) (lf 16711606425) (lf 15101272225) (lf 119856431841296)) (node (lf 8043492070650799079562) (lf 1646665) (lf 1657386792259289136) (lf 12482723875)) (node (lf 1466531) (lf 53331750363153) (lf 3449251) (lf 16912449600)))) (node (node (node (node (lf 1204363) (lf 14630469718) (lf 1204363) (lf 1204363)) (lf 11745419399) (lf 50033618214931) (lf 3490079)) (node (lf 96216999387275) (lf 63225878470707) (lf 68725718605909) (lf 3490145)) (node (lf 87421443301523) (lf 102816283967642) (lf 15571108006) (lf 10201374744)) (node (lf 1302559) (lf 99740291179273090748661770) (lf 136905641320629) (lf 11677466670))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 16443482325) (lf 3162419)) (node (lf 97316511015053) (lf 4094074931) (lf 123709890928797) (lf 3482023)) (node (lf 88520954929289) (lf 138551150149788) (lf 9150666052578913616040) (lf 119857237147676)) (node (lf 53328528793625) (lf 15906480331) (lf 8121131097) (lf 131953610063926))) (node (node (node (lf 900812294652502150) (lf 138555109113976) (lf 900812294652502150) (lf 900812294652502150)) (lf 1433647) (lf 66526426882073) (lf 3547567)) (node (lf 1812127763) (lf 3691405351) (lf 53332555800657) (lf 3539325)) (node (lf 85232590957988797898440714) (lf 1876173) (lf 139104396091627) (lf 119857371365406)) (node (lf 123705863938201) (lf 53331750412365) (lf 139104597410012) (lf 138550948364346))) (node (node (lf 1155085) (lf 62125695688745) (lf 50033349713947) (lf 3539279)) (node (lf 99516339658901) (lf 136351657132200) (lf 13060808269526108487714) (lf 131951059927056)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 132506990739664) (lf 1335363)) (node (lf 1384611) (lf 114912858316945) (lf 3383707) (lf 15033172035)))) (node (node (node (node (lf 1105927) (lf 15704342614) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 133605361344659) (lf 3260709)) (node (lf 113809185431687) (lf 102816485367955) (lf 68725987057741) (lf 3342697)) (node (lf 100615582834823) (lf 35738222026781) (lf 66528037642313) (lf 133051108442136)) (node (lf 1288047087694561294) (lf 129206509461643) (lf 139104933028021) (lf 131953073193006))) (node (node (node (lf 7305658333200028598407) (lf 16108003440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026554891) (lf 5973401623) (lf 3359035)) (node (lf 97317584773261) (lf 7852171285) (lf 139103053717661) (lf 3309941)) (node (lf 17044376608779) (lf 175926223011872) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 35736342732825) (lf 15906611405) (lf 16712114409) (lf 12482773050))) (node (node (lf 5033287691) (lf 1360112928808026126) (lf 66526963769369) (lf 3260741)) (node (lf 14161191059) (lf 12282388631) (lf 1585320401323098144) (lf 86871082516496)) (node (lf 102814874558611) (lf 47834058006599) (lf 1135039063399416036) (lf 128653464518686)) (node (lf 1008894837821505680) (lf 62127843434569) (lf 1139544861982818492) (lf 14630469696))) (node (node (lf 112160656171146) (lf 35737416605713) (lf 1558295504352788506) (lf 3424599)) (node (lf 954862087519248530) (lf 1531963) (lf 827491) (lf 86871619387416)) (node (lf 121506572230805) (lf 15638012103) (lf 1990771) (lf 1335382)) (node (lf 1876149) (lf 123709085556881) (lf 3178773) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 16912449622) (lf 2617368583) (lf 2617368583)) (lf 1384615) (lf 6241820693) (lf 3211559)) (node (lf 96217938911367) (lf 133603213631667) (lf 123709890978005) (lf 3506539)) (node (lf 819742003801809042) (lf 68723839311917) (lf 16175145161) (lf 10469269532)) (node (lf 720663361889681550) (lf 5436448843) (lf 991347) (lf 12214362166))) (node (node (node (lf 84122371432583) (lf 16913309820) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 12617969311018801217558) (lf 3522875)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 1843419) (lf 3449251)) (node (lf 50031738724379) (lf 614467) (lf 129758144512202) (lf 138548935098396)) (node (lf 35736342700049) (lf 1504246261309063238) (lf 2072701) (lf 119859250413626))) (node (node (lf 10403029131) (lf 96768768688294) (lf 136904298930377) (lf 3342663)) (node (lf 12013756563) (lf 12282405017) (lf 15101305049) (lf 102264245534736)) (node (lf 102815008776331) (lf 13893181639) (lf 1974385) (lf 138549069316126)) (node (lf 417827) (lf 62127843434513) (lf 3227907) (lf 15704342592))) (node (node (lf 43433863553039) (lf 62126769446929) (lf 14698569931) (lf 3473755)) (node (lf 30238650343447) (lf 1414162721943142426) (lf 1876195) (lf 100065759117336)) (node (lf 121506572181645) (lf 15638143177) (lf 134156727894226) (lf 15033720928)) (node (lf 100617059377319) (lf 132505178546321) (lf 3244315) (lf 123159127523406))))) (node (node (node (node (node (lf 1138823) (lf 133054732320846) (lf 1138823) (lf 1138823)) (lf 11342766215) (lf 1728595) (lf 3408159)) (node (lf 43433863667727) (lf 131953275027624) (lf 53332555817037) (lf 3375457)) (node (lf 30238650327047) (lf 103366643826858) (lf 15638225063) (lf 10201251864)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 112434528969722038816768052) (lf 16644333688))) (node (node (node (lf 11208302727) (lf 138553095848026) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 14295916693) (lf 3408175)) (node (lf 44533509398541) (lf 8929061900174174208146) (lf 139103053766861) (lf 3375473)) (node (lf 10330573015638421454868) (lf 139100905971869) (lf 136905372803241) (lf 10469531676)) (node (lf 53328528793629) (lf 7315496973) (lf 712759) (lf 12214640694))) (node (node (node (lf 110512261177481) (lf 133057014022256) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 66526963769431) (lf 3473729)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 1695903) (lf 3391869)) (node (lf 50031738740763) (lf 1745097) (lf 68727060930667) (lf 10603749406)) (node (lf 88521357631633) (lf 13893165199) (lf 139104664527069) (lf 131953878499386))) (node (node (lf 11476885643) (lf 1450033) (lf 1008925627771322520) (lf 3408207)) (node (lf 10182981059645553156114) (lf 16711590041) (lf 15101206689) (lf 123154966773776)) (node (lf 1286173) (lf 5973352521) (lf 132507057856721) (lf 12483584058)) (node (lf 1859747) (lf 62128917192721) (lf 3482023) (lf 13825065027)))) (node (node (node (node (lf 1335435) (lf 15033172054) (lf 1335435) (lf 1335435)) (lf 12282290311) (lf 102158438002440724053245970) (lf 3522847)) (node (lf 113809185431691) (lf 92487031301390908245950482) (lf 68725718605853) (lf 3514795)) (node (lf 100615582834835) (lf 1548349) (lf 15570878630) (lf 15369175064)) (node (lf 17044242358287) (lf 99740291233316286277107722) (lf 139104664576213) (lf 11677491246))) (node (node (node (lf 11208417415) (lf 136354475212896) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 14832803989) (lf 3309875)) (node (lf 114908697059469) (lf 7852171315) (lf 139103322218701) (lf 3506545)) (node (lf 7969714099905612644488) (lf 35738221944865) (lf 1925227) (lf 123155772080156)) (node (lf 35736342749201) (lf 14832771277) (lf 8121032793) (lf 133053121708086))) (node (node (lf 1006739467) (lf 1360113478899417126) (lf 66526963769429) (lf 3178821)) (node (lf 3422773267) (lf 3691307031) (lf 53332555800609) (lf 3383707)) (node (lf 87421711769747) (lf 1876181) (lf 132507057873101) (lf 123155906297886)) (node (lf 123705863938193) (lf 62127843434573) (lf 139104597409980) (lf 548928))) (node (node (lf 86321394720907) (lf 35737416622097) (lf 1558296054712647754) (lf 3211601)) (node (lf 117108525703317) (lf 136351657132184) (lf 16309379299) (lf 136349106503696)) (node (lf 103914654638235) (lf 5973286921) (lf 132506990739632) (lf 13825064995)) (node (lf 1482915) (lf 132505178595529) (lf 3326217) (lf 1876035)))) (node (node (node (node (lf 1006706695) (lf 16107044950) (lf 1006706695) (lf 1006706695)) (lf 3288670217) (lf 119860996235410) (lf 3309861)) (node (lf 96217938927759) (lf 133603213615283) (lf 53332555702301) (lf 3359083)) (node (lf 100615985488019) (lf 68723839311931) (lf 66528037642281) (lf 136349643374616)) (node (lf 1288046537603203086) (lf 981897982156300426) (lf 139104664330421) (lf 136351119769646))) (node (node (node (lf 1122313) (lf 16242221170) (lf 1122313) (lf 1122313)) (lf 90068884478223274941366282) (lf 5839151175) (lf 3391803)) (node (lf 114910844559501) (lf 1482931) (lf 139103053652125) (lf 3252619)) (node (lf 32437673631771) (lf 1441187618913386528) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 35736342732817) (lf 15906480269) (lf 16712114393) (lf 12482797626))) (node (node (lf 5033385995) (lf 97318524510375) (lf 136904298930389) (lf 3293509)) (node (lf 10403111059) (lf 12282290327) (lf 1585320401323032608) (lf 10939924496)) (node (lf 102814874558603) (lf 47834057990151) (lf 1080994218402152652) (lf 131951999451166)) (node (lf 1008894837821472912) (lf 44535523123217) (lf 3162371) (lf 15033172032))) (node (node (lf 1171471) (lf 62126769446957) (lf 14832853203) (lf 3359067)) (node (lf 1237015) (lf 1414163272303001642) (lf 860261) (lf 10200834072)) (node (lf 103914386186381) (lf 14564335817) (lf 134706483716275) (lf 14630469667)) (node (lf 125356406538402) (lf 132505178579089) (lf 3375385) (lf 16912449603)))) (node (node (node (node (lf 4764852231) (lf 14630559834) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 7852433429) (lf 3309863)) (node (lf 113811198697607) (lf 133602945163411) (lf 123709890977997) (lf 3539307)) (node (lf 819738705199775878) (lf 68723839311901) (lf 16175145129) (lf 10940022812)) (node (lf 1318945) (lf 6241755211) (lf 991319) (lf 113261912113206))) (node (node (node (lf 92918464454791) (lf 131957099724906) (lf 92918464454791) (lf 92918464454791)) (lf 129205167022219) (lf 1777753) (lf 3350935)) (node (lf 7674566190327676371080) (lf 1548469) (lf 1843407) (lf 3539321)) (node (lf 32437673615379) (lf 680003) (lf 129758144512170) (lf 10940039198)) (node (lf 53328528744465) (lf 1504246261309063182) (lf 1711436585663037532) (lf 123157785346106))) (node (node (lf 11476770955) (lf 792729753094504590) (lf 123709622395033) (lf 3162443)) (node (lf 14161240211) (lf 16711606453) (lf 15101305041) (lf 9664200720)) (node (lf 120409073901723) (lf 113812943986823) (lf 1657386792527921232) (lf 11678277678)) (node (lf 811043) (lf 62128917192781) (lf 3293443) (lf 16107044928))) (node (node (lf 25840603750411) (lf 97318524493969) (lf 14698569883) (lf 3490139)) (node (lf 47830836387863) (lf 103916399648939) (lf 1908965) (lf 102264782405656)) (node (lf 121508719730829) (lf 15638012041) (lf 134156727894194) (lf 1876003)) (node (lf 96218610196615) (lf 132506252353681) (lf 3375389) (lf 13825253454))))) (node (node (node (node (node (lf 1204359) (lf 136353267253326) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 50033618231379) (lf 3440927)) (node (lf 81605370723237347941498886) (lf 131953274978448) (lf 68725987057755) (lf 3408225)) (node (lf 47830836371463) (lf 103366643826842) (lf 15637995687) (lf 119856968712216)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 139104933028083) (lf 16912769148))) (node (node (node (lf 10134610055) (lf 15033213024) (lf 10134610055) (lf 10134610055)) (lf 1384585) (lf 14832836821) (lf 3457327)) (node (lf 82209907429036952849072136) (lf 8929061901273685835922) (lf 139103053766813) (lf 3408241)) (node (lf 10330573015638421454856) (lf 103916332548252) (lf 132506789159081) (lf 113260167282716)) (node (lf 18144022437905) (lf 14027432139) (lf 1684412238985347126) (lf 15369420854))) (node (node (node (lf 110512261243017) (lf 136355548954736) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 53332287348761) (lf 3506497)) (node (lf 1543675923) (lf 16443154581) (lf 123159933730974) (lf 3416479)) (node (lf 50031738707987) (lf 1876169) (lf 110016824868412175078228012) (lf 113260301500446)) (node (lf 88521357598865) (lf 936862535504150670) (lf 139104664527037) (lf 133053390143546))) (node (node (lf 13624369291) (lf 35737416622125) (lf 1794139) (lf 3457359)) (node (lf 86321931657363) (lf 16711491737) (lf 1013430876934635680) (lf 15369109520)) (node (lf 85835946946058649289785356) (lf 7047094345) (lf 132507057856689) (lf 524323)) (node (lf 434217) (lf 101553901283135817486237712) (lf 3514795) (lf 704579)))) (node (node (node (node (lf 1335443) (lf 827478) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 133605361361107) (lf 3178789)) (node (lf 87420906365063) (lf 102816619602099) (lf 68725987057749) (lf 3539297)) (node (lf 87421443301511) (lf 35738222026805) (lf 15168225446) (lf 128653061865496)) (node (lf 1288047087694594070) (lf 129206509478091) (lf 139104664576181) (lf 11677646894))) (node (node (node (lf 13355901063) (lf 138553498501216) (lf 13355901063) (lf 13355901063)) (lf 58827026571307) (lf 5973401683) (lf 3359031)) (node (lf 97316510998665) (lf 4094074901) (lf 123709890863261) (lf 3539313)) (node (lf 1269787) (lf 1441187618913386528) (lf 1630362445917470794) (lf 10469810204)) (node (lf 53328528793617) (lf 15906513101) (lf 1693419988130267224) (lf 136351656640566))) (node (node (lf 1812062219) (lf 1360113478899417102) (lf 53332287332377) (lf 3195205)) (node (lf 10403094675) (lf 1396146124410372118) (lf 53332287299617) (lf 83572547584016)) (node (lf 87421711769739) (lf 125358554317000) (lf 139104127639757) (lf 10604027934)) (node (lf 123705863905425) (lf 44535523155985) (lf 139104597278908) (lf 13825065024))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 1558296054712647706) (lf 3162451)) (node (lf 117110136348821) (lf 136351657033880) (lf 1089999767986790562) (lf 138548129792016)) (node (lf 121506840682651) (lf 14027399367) (lf 132506990543024) (lf 13825761358)) (node (lf 1482921) (lf 132505178595473) (lf 3211535) (lf 15704342595)))) (node (node (node (node (lf 4764803079) (lf 16241279062) (lf 4764803079) (lf 4764803079)) (lf 7046832169) (lf 5973385299) (lf 3326245)) (node (lf 96217938911371) (lf 133602810945683) (lf 68725987057693) (lf 3391851)) (node (lf 100615985488007) (lf 68723570860061) (lf 13282196222757233557544) (lf 138548666662936)) (node (lf 10805829783) (lf 1053962173263995018) (lf 9150688575524852891828) (lf 102266795671606))) (node (node (node (lf 40134926082057) (lf 16643981413) (lf 40134926082057) (lf 40134926082057)) (lf 102816082649227) (lf 5839151127) (lf 3473723)) (node (lf 114910844559497) (lf 12685058227) (lf 9298167940976811344076) (lf 3277175)) (node (lf 50029859676187) (lf 175926222913568) (lf 130307900334251) (lf 133051376877596)) (node (lf 53328528777233) (lf 8707854109071898132620) (lf 16712016089) (lf 113262180548666))) (node (node (lf 5033517067) (lf 97318524510351) (lf 123709622493337) (lf 3342661)) (node (lf 12013723795) (lf 100617327796375) (lf 1585320401054597152) (lf 95667175669776)) (node (lf 120409073885339) (lf 12027628456416746422278) (lf 1135037413930598604) (lf 133051511095326)) (node (lf 319523) (lf 62128917192783) (lf 3187075) (lf 827456))) (node (node (lf 25840603766799) (lf 35737416572945) (lf 14832853147) (lf 3391835)) (node (lf 17044108140563) (lf 1414163272303001626) (lf 893029) (lf 10939990040)) (node (lf 121506572230797) (lf 15638077641) (lf 134706483585203) (lf 14631067738)) (node (lf 1368103) (lf 132506252353737) (lf 3424537) (lf 13825130574)))) (node (node (node (node (lf 2617434119) (lf 15369715802) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 14564368595) (lf 3326247)) (node (lf 7600770206283894702214) (lf 133603213598867) (lf 139103322218715) (lf 3309933)) (node (lf 819742003801809030) (lf 103916399665309) (lf 16712016073) (lf 100066027552796)) (node (lf 18144022470681) (lf 7315497035) (lf 991287) (lf 12214517814))) (node (node (node (lf 110511187370119) (lf 133056611369066) (lf 110511187370119) (lf 110511187370119)) (lf 837765199679471754) (lf 53332287348821) (lf 3375425)) (node (lf 7674638247921714299016) (lf 1482901) (lf 1843359) (lf 3187075)) (node (lf 50029859659795) (lf 811075) (lf 129758144315562) (lf 100066161770526)) (node (lf 53330676293657) (lf 1504246261309030414) (lf 1711436585663037500) (lf 12483076154))) (node (node (lf 10403045515) (lf 96768768688270) (lf 136904298930329) (lf 3244363)) (node (lf 14161436819) (lf 12282306713) (lf 15101304993) (lf 113259361976336)) (node (lf 120409073868947) (lf 13893165191) (lf 1657386792527921200) (lf 12214255651)) (node (lf 1368227) (lf 53331750395921) (lf 3326211) (lf 16241279040))) (node (node (lf 43432789794827) (lf 132503030849705) (lf 990912328639266970) (lf 3539291)) (node (lf 47832447000599) (lf 103916399583387) (lf 1941733) (lf 10201071640)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 134156727763122) (lf 1876131)) (node (lf 11745435815) (lf 8855446076609906966728) (lf 3391773) (lf 15369617486))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2a2a3c4f70a8d 0x1b72138c27104f6 0x9c613886d704de 0x201c36bc3d70775) (w 0xd3a3c5c847105a 0x1b34301484d86ea 0x63c428c63f109f 0x2156366863e90a7)) (q (w 0x63a42bc8510669 0x1f240d88859828a 0x192242dc8230eb2 0x217619b86498bd2) (w 0x182c19b85e70c8d 0x2186097830690bf 0x142235cc6bb0d71 0x1b34311486389da))) (q (q (w 0x219e0d884d690cb 0x18ca434c84f0d09 0x1a0c30a46338d9a 0x21ae1a081e90caa) (w 0x188a436c21b05b1 0x87c295486f90aa 0x21ce2ce884090e3 0x98a306c5e90c19)) (q (w 0x8b418448758472 0x188c0c8824f025e 0xcda43bc5eb0c06 0x1aac304487984de) (w 0x1674423487b8c4e 0x21fe2ce882c90fb 0x642440c59d0fc1 0x16743c74883828a)))) (q (q (q (w 0x16943d748858f2a 0x167c3cf48878b3a 0x93a444c8871032 0x6b4372488b8462) (w 0x18fc19b488d8362 0x78c14f8010911f 0x183c35f862a9123 0xcc2315c1e9051a)) (q (w 0xb042cc4893862a 0x9ac28a855e912b 0x225e012804a84d7 0x218244cc87b0321) (w 0xccc0c88861861a 0x17ac2f2863f0c12 0xa8244dc6230c4e 0x18cc31f489d856a))) (q (q (w 0xc5419982f5113f 0x152c2b548a18362 0x2296104850a9147 0xcd4453c8510325) (w 0x17ac30181929153 0x1b1436386868c07 0x22b629185b89157 0x1e62457c7730021)) (q (w 0x169440d48b18b4a 0x1a3434548b38f62 0x135445bc647116b 0x199a45dc3351173) (w 0x188c12846678d56 0x188e19a863f0bd6 0x1a142f58663077d 0x19a63468668917b))))) (q (q (q (q (w 0x1cfa2f1c5e30c61 0xb9c16f87590b3e 0x22fe43484d48c63 0x230636286c70c81) (w 0x1a2c2f386470669 0x231636686749187 0x179c31c48c78d0a 0x18d636386349193)) (q (w 0x232433e48cb8c0a 0x1dde3bb80109193 0x1e82466c8c50d85 0x42467c80b0b4a) (w 0x1dec00847698ed2 0x1d963b280108ef7 0x234625684a9069d 0x234e3ab85a10e91))) (q (q (w 0x42313c5e50c4d 0x18ba3bfc34f0efe 0xa2417b462f8d9a 0x13fc28085ca91ab) (w 0x19ce35d867291af 0x212a338c6cd0ce1 0x48246cc81b0b3a 0x22c43e848db81aa)) (q (w 0x1cfc2d287489163 0x1d863b0801091bb 0x1ec2314c5e90c51 0x82416c48df8b4a) (w 0x1296252834e91c3 0x182a362c6c70d89 0x21fc40645e78bce 0x20443b981f48c17)))) (q (q (q (w 0x21fe32683408ee7 0x238e27f85010b99 0x1e1e41d878703e9 0x23963dc859d0f91) (w 0x239e3a4859d0eb1 0x185a474c45f1111 0x15f22f0c1e90bc2 0x23ae27d86178a02)) (q (w 0x23b618380650609 0x2034477c5a50f45 0x23ce2c3857c91e3 0x198a47ac4ed0a79) (w 0x23de34286638d9a 0x11ba47cc6c70ced 0x161c2dc48fb8812 0x23fe333860891fb))) (q (q (w 0x146440a4901877e 0x24162a8856e9207 0x2042480c9010325 0x1432483c8390b3a) (w 0x82413149098412 0xc54189873a9217 0x1cdc18987c6921b 0x243e42f81928f8f)) (q (w 0x3ca3aec75d0021 0x2446067842d02e6 0x3ca3b7c76f0021 0x8dc12f42b98572) (w 0xdd41bd85709227 0x245e2f286a8922b 0xbb2366c6cd0d29 0xcda176c2ef03de)))))) (q (q (q (q (q (w 0x18405d42ef84da 0xebc2ab491980ba 0x7c411485710ada 0x1a5642a86949237) (w 0x2304199491d8666 0x155e27f8556923f 0x248615a82bd060d 0xbda491c63f0665)) (q (w 0x249e1998925913e 0x183c494c6bf0ba9 0x8cc495c1e90006 0x1754001422f845e) (w 0x1b1435342338bae 0x175e2c185be8bab 0x1e52353c89f05f1 0xd3a3cac7c90462))) (q (q (w 0x17a431d43ed87da 0x19403385408bd3 0x18403185408c77 0x1aa42f28644913f) (w 0x172a354c3370bcb 0x128c252492d8a96 0x24be3558698894b 0x86412f49318c6e)) (q (w 0x24d614582f69267 0xbe249bc2310a65 0x1a5a498c5331262 0x146c2b546978d8e) (w 0x193435f866e9273 0x197635f865c8cdf 0xe261a083890c9a 0x9bc3c9826d0dd5)))) (q (q (q (w 0x15142e147938496 0x24f62a285609277 0x1c8a24ec49d069d 0x116c1a7493f862e) (w 0x250e14482d89283 0xc9a4a2c421069d 0x126c24e4947856e 0x14442c185b88937)) (q (w 0x252611d8262893b 0x170a37bc6f70021 0x19322f5c5eb0d86 0x19361a080031252) (w 0xd3a0f5c1eb0021 0xa6c16c492987ee 0x253614d830a9297 0x253e405813b0e51))) (q (q (w 0x25460f88045069d 0x134a4a9c37106c1 0x1a3435648c39186 0x10ae215857a8d5b) (w 0x1b624aac2290b71 0x134a4abc78900ee 0x63a4acc18f10d2 0xa6c2c0495b81fa)) (q (w 0x257e363860492bb 0x25861bb836f0a19 0xcca465c8cb05f1 0x15dc2cb4963863a) (w 0x17ac33a45978576 0x151429745eb88da 0x259e28c857092cb 0x19da4b4c43309a5))))) (q (q (q (q (w 0x11c442c867792be 0x101c326495f828a 0x115c1a7440b8816 0x11544a0445788ba) (w 0xfc61f8892888bb 0x24a61c2813708e1 0x1a6634c86ab0cf5 0x25061c2853508da)) (q (w 0x6444b5c86909ad 0x63a4b6c07907b2 0x8c025496f826a 0x11c2011c0c50182) (w 0x24cc1314971890e 0x11bc46384d29267 0x177c31e866092e7 0x1a2a330c0030716))) (q (q (w 0xa6c2be468b8d5a 0x2240e3819a8d5b 0x23de47b83ba92eb 0x25ac0c7497789ae) (w 0x25ee1eb855c92f3 0x25f6101851d0a15 0xd024bfc3d109ad 0x23042e146578cae)) (q (w 0xc540df83331183 0x260e11e88909303 0x258a434c869031d 0x2616269868f0c92) (w 0x63a4c3c3d70ac1 0x86c28549898212 0x142a4c6c5211317 0xa442be498f8406)))) (q (q (q (w 0x141b049918b16 0x19441a04993872a 0x15f406f84148ca3 0x142c0188360932b) (w 0x143a4ccc509132f 0x21c4287499b86be 0x14642dc48718a12 0x267e2c385ca933b)) (q (w 0x15fa4d0c14505f5 0x6024d1c58b0522 0x51423849a581e2 0x195632a8340934f) (w 0x15ec2c082bb0b31 0x26ae1fa856e9353 0x135a337c66f0681 0x1a3433e48bd917a))) (q (q (w 0x19d642a86748cfb 0xe52251c4a30b95 0x215629e853b00d2 0x15aa4d6c3c909ad) (w 0x1e40c849af8a32 0x225e10e88969363 0xa9215cc0d10571 0x77c10742a583c6)) (q (w 0x13be0f284ee841f 0x90a11fc1e1047d 0x784120424383c2 0xa9e0f182a68483) (w 0xa82151c1e30545 0x140444a42a183c6 0x16662808598912b 0x14aa2aac4ff0aa9))))))) (q (q (q (q (q (q (w 0x13fc2ac452b89fa 0x154e27f85528ab3 0x165a44ec1e31139 0x76411a45978a02) (w 0xd6619c8358846b 0xe2a1c6c33b0719 0x13d428b438b8676 0x145e27c858489eb)) (q (w 0x1522146c1db0519 0xcf4206454989ee 0x75e0eb81f8881b 0x13aa0fcc33906ad) (w 0x25c4a441dd83ba 0x13ae0ed862a86af 0x8ba2c2c33b0cc1 0xcf420541d983b2))) (q (q (w 0x102e2ee8002845f 0xa2eec5df0005 0x176c00145d98bb2 0x176e30781e88007) (w 0x7a22efc61103d1 0x18540f4460f8c26 0x1846327834083d3 0x169a1a0c6530681)) (q (w 0x1b1c2ff45a78d6e 0x17de35d85f68bff 0x18022f8c6ab0be1 0x192c2fc46018d1a) (w 0x184e35f86188bf3 0x177a2ecc6c10bb1 0x1b0430845df8d82 0xe35a80028c23)))) (q (q (q (w 0x183a30ac6b50ca1 0x1a8c1a0460f8d46 0x186634186588683 0x1952205c6830815) (w 0x18f42f6462b8d06 0x187e31e861e8bdb 0x422eec63d0bb9 0x7b400841df83be)) (q (w 0x7960f2801083db 0x420f0c1e10021 0x1dac00841e383c6 0x192e39e80108c7b) (w 0x42327c7810021 0x1e1400846518e3a 0x4636a80108ca7 0x7d2004c00903e9))) (q (q (w 0x3c0fa400d801a 0x13cc19f81dc801f 0x7d627d84ee83bb 0x25b2277c4230b2d) (w 0x18d417b4597835e 0x1966169889c8cab 0x1986006800903c5 0x902341c3130665)) (q (w 0x904185468d80ca 0x195632a86048d47 0x1602215c4210855 0x642211c57d0846) (w 0x1ad61e086ab91fe 0xc1a35bc67708e5 0x1740c046bb82a2 0x41c08185dc8d7f))))) (q (q (q (q (w 0x41c11746c18326 0x170c4668470820f 0x1b1e18b848d0276 0xcd236ac5891339) (w 0x36420a471d9182 0x1a6634c84728e7b 0x248a3b5c2650669 0xc5442c8781909e)) (q (w 0x3c004875c8f0b 0x10142bf475d801a 0x25263c0818e9183 0x1e4355c6ab0779) (w 0x1e41ed86aa92db 0x150c132871c8d57 0x1c7628c856b0ae2 0xcca4d9c4550da9))) (q (q (w 0xe142f549b58c92 0x19dc23745eb8a8a 0x26e60768182936f 0x77a4ddc3230b9d) (w 0x152c42a49bd8052 0x27060d3895a937f 0x172a4e1c5450ab9 0x271e2c889c58aaa)) (q (w 0x272609b848d08dd 0x3c24e5c2c50ba1 0x33e0c48185019e 0x1d724e6c3a90a75) (w 0x6e4461475d8f22 0x1036337840c8f23 0xef436b801d06b1 0x12d41a7401d87ae)))) (q (q (q (w 0x19be2e883598966 0xcca4e7c22d11e9 0x15142de49d1837e 0x275628d850893a7) (w 0x15aa4ebc40508dd 0x15b24ecc37306de 0x26a24edc56f06ee 0x13b429d49a989da)) (q (w 0xa442c7857c93bb 0x15341c8853a93bf 0x1a4e2f086928723 0x278619988b709a5) (w 0xc544f1c9b50d1d 0x143c1b9850a93cb 0x15fc2e4830693cf 0x27ae189879093d3))) (q (q (w 0x21524f6c2c50b31 0x27be27689dd0752 0x228a45fc8bf031d 0xc221bac37506f6) (w 0x146c45149f182aa 0x23fe47f83bc93e7 0x13524dbc9b7031d 0x1c7638e83c913c6)) (q (w 0x172a4fac031041d 0x27d428449f78aa2 0xad415249f58a16 0x147c28449f985b2) (w 0x14241b8899893f7 0x118422c834e93fb 0x109c1d6884c88b3 0x213618a833288c3)))))) (q (q (q (q (q (w 0x173a4ffc3150669 0x1422500c5930642 0xa6416c4a038a22 0x16f424e855c940b) (w 0x1a1c3628689122e 0xc7c1478306893b 0x1d76170875c940f 0x282629282210ad9)) (q (w 0xfc44514a0b8a96 0x127624e84d49147 0x27d248fc91f0b81 0x104c2c04a0d931a) (w 0x283e252899e8827 0x28461b8837b10c5 0x1c72509c51f0b71 0xb743ae4a15862a))) (q (q (w 0x22143c785a50f12 0x221618689b48ebb 0xc1a4dac0fb031d 0xf5c4e14a178536) (w 0x162c14a857e9387 0xd3c2a8899e9433 0x26564ca857a9437 0x284a50ec0fd121d)) (q (w 0x15c1c44a138b0e 0x287e2a884588713 0x21aa510c38f069d 0xb8c5064a238426) (w 0x271e4e3834e944b 0x289e0c881330d81 0x9d613a82790bc1 0x145a514c1090325)))) (q (q (q (w 0x11c2515c62b0d66 0x10645154a2d8cfa 0xac62e185bd0562 0x1a3a1f4c3e907d9) (w 0x8842b843ed90ba 0x9402444198a32 0x28be15b82a08093 0x652518c29f0615)) (q (w 0x28ce0a284710cee 0x266a51ac44509ad 0xd7c286499b841a 0xe4c11f4a37841a) (w 0x27ee1ad89fa9473 0xbe251dc891060d 0x163c2e74a3d9192 0x2906334869a947f))) (q (q (w 0x15442e585b10ad5 0xdec112852a8b63 0x291609d846e9487 0x982523c4ed10e1) (w 0x166c3d74a498416 0x1ec4191871e9497 0x135a526c4870912 0x5343b04a4f87da)) (q (w 0x294e116824e94a3 0x29561df843109ad 0x230a4c2c4971309 0x78252bc31d092e) (w 0x13b42a04a59805a 0x297618b85c294b7 0x1eb2528c14f14a1 0x114c4f04a5f8b42))))) (q (q (q (q (w 0x4f40a085dc94c3 0x99c13485da94c7 0xc5435389fe94cb 0x4fc0a1840a94cf) (w 0x12bc255834e8287 0x29a624489ea8957 0x2412535c30f0665 0x9a40f4490587ea)) (q (w 0xadc1854a6d84ce 0x3c006876094df 0x55c1844a718f4e 0x29d618f830894e7) (w 0x280a538c00914e1 0x6fc3cc4a0389d2 0x10a420f857a94ef 0x29e604882608853))) (q (q (w 0x98253dc4ed0851 0x10522b4c5050ad2 0xadc2e74a7d883e 0x2a06121826294ff) (w 0x1cf2541c1ff0a15 0x231c236473d883e 0xeac1ca48c789a6 0x29c2542c5410a7a)) (q (w 0xa7c1834a718f4e 0x3a40a98182950f 0x8ac1be80229513 0x15644ee4a8b818a) (w 0xa542c5857c951b 0x2a460ff825a951f 0x2a4e18480db0609 0x1c6254ac1370321)))) (q (q (q (w 0x7dc1284a97836e 0x1a9e35383349533 0xa820f1c0d703c5 0x2a6e2c0857b0576) (w 0xc3418a83070f71 0x7840ef8262953b 0x143c10f820e953f 0x6fc383420f8a12)) (q (w 0xc4c0da83349543 0x2a9611f85409547 0x13621bdc37b0a19 0x16e226cc93d0d16) (w 0x932345c583087a 0xac287486f90de 0x24541a74aa78052 0x14005811c9553))) (q (q (w 0x2ab628c850a9557 0x150417e84750b9d 0x37c4ca889d08f6 0x10a42c3857d0af6) (w 0xad427e866085fb 0x37c17e89550b72 0xbf62c3857d0af6 0xeae29e83ab0a81)) (q (w 0x1b8423dc5a50db1 0x1ec04286d2955f 0x1d1c03b86de9563 0xf6c2b14ab19562) (w 0x1d0c0d786dc9567 0x4d43934ab58faa 0x203255bc7b70e8e 0x125c2694ab98b4a)))))))) (q (q (q (q (q (q (q (w 0x13042db89fc9577 0x1982214c429132a 0x15f406f8955056a 0x15ec21485b909fa) (w 0x1f3c04287428853 0x34004864e8b6f 0x243b2464f906a 0x96a3b2c7c1001a)) (q (w 0x3400481e103be 0x96c02f89bc957b 0x3c3b249bd84be 0x26f654989bc8ecb) (w 0xc2255ec00f1579 0x3432549bd937a 0x1d4400787510012 0x340078768957f))) (q (q (w 0xb62560c7d90012 0x2252561c2070226 0x1da2562c57d0846 0xebc2ab4ac78136) (w 0x2b2e2b685711593 0x1da2563c097158d 0xca566c15902b6 0x279c1b04acf86be)) (q (w 0x2b4e276850e95a3 0xc1256ac4ed0a15 0x8845484ad7857a 0x2b6e210841495b3) (w 0x200a56bc2b515ad 0x1cea1f2c3d907ca 0x15c256ec4870912 0x198c1de4adf87e2)))) (q (q (q (w 0x2b8e2a5856c95c3 0x42572c3850775 0x2b9e04d8095012e 0x2b7439584971049) (w 0x2bae2c385cc95d3 0x2ec06183b100e5 0x2bbe1d9855495db 0x2662578c2391509)) (q (w 0x15fa579c34709fa 0x1d4a57aca8701ba 0x2bbc2e74af78a8a 0x8e45654aef8b9a) (w 0x11e456d4af984b6 0x2bf625d841495f7 0x29e257fcaa71491 0x78455f81fd83fa))) (q (q (w 0x22c0ef4b01846e 0x2c0412f825b0122 0xfcc1fc834e9603 0xddc2b283fe87e7) (w 0xb41304565875e 0xd242004b03804e 0x1694171873e8803 0x1352582c74911ce)) (q (w 0x1841214b0787ae 0x2c2e56c8b0984c2 0x29ca586c2210436 0x5c01c4a738646) (w 0x29c26b83bf06da 0x272c496401787b2 0x14642b640398a96 0x164c19085cc86db))))) (q (q (q (q (w 0x1d5c2d1873e9397 0x25542c382e1161f 0x1d4423084189623 0xb8446e44619622) (w 0x2c4e16e88dc9623 0x11865898461157d 0x2afa58ac5a50e7d 0xaf42e74b179622)) (q (w 0x2c5c58dc5931633 0xe143a5446188c2 0x2c761c28470962f 0x173a58fc3fb069d) (w 0x79c1464b21864a 0x102c30e862d03ae 0xbd417c801b019a 0x2194319824d049e))) (q (q (w 0x33611883310c7e 0x18cc127804f05f1 0xcc4066863f10ca 0x8c4298404f8462) (w 0x162c4c68abe819b 0x148428541e789da 0x18761868186851b 0x18b61b080070829)) (q (w 0x239a591c265017d 0xb444f341e783ce 0x13b40f38428964b 0x146c1a741e791ce) (w 0x12042e84b278a9a 0xeac2ac853c9653 0x1f2422586fc8a7b 0x2cb61bb852a9657)))) (q (q (q (w 0x2cbe222844b0e11 0x2cbc38a84471059 0x203422987049663 0x15dc06f82a488a7) (w 0xd2420142a58576 0x114c40c4b33868a 0xe144214b319662 0x1c0c22387f69087)) (q (w 0x2cde1da8070966b 0x60c0c485d100b6 0x89410f82609673 0x2cf62928aca9677) (w 0x244a4dac19f1369 0x7fc55e4b3f812e 0x11942dc4b4189f6 0xd1c280834d09fa))) (q (q (w 0xc2411b81e29687 0x7043a641e3860e 0x1e72446c88d0da6 0xf5c26b4b45810a) (w 0x2d262ca834e968f 0x22ee18981b91175 0x2d2e1a1834908c9 0x114a446c88d1569)) (q (w 0x16342514453965e 0x2a2618f8a888947 0x2c9a330c00f0cc1 0xcf42064ab589fe) (w 0x13e627c8a2a881b 0x47a515c1b914ad 0x2bd208dc11b000e 0x6fc530411f853e)))))) (q (q (q (q (q (w 0x1d963e0876494af 0x166621185990af9 0x1f0643184ed132d 0x1bba4cbc8b509a5) (w 0x1c9a530c80907b2 0x96a57ac6d107b2 0xe9c1ca4b099612 0xd2c27f8854964f)) (q (w 0x15b25a6c4fb165f 0x24ea5a7c4fd09fe 0xa7416c4b518d8a 0x15142984b53822a) (w 0x142c4f3852a96ab 0x2774034823e96af 0x38c4354b5991ea 0x13d634984f481c7))) (q (q (w 0x1a4e37283db0ff5 0x2a7a5adc4b10b9d 0x3c3294a9f801e 0x2d7641c8009001a) (w 0x11ca568cad10a1d 0xe1429a4b5f870a 0x2d8e06a816296c3 0x12a47fc38511fd)) (q (w 0x3541834b6586fa 0x2da629b856c96cf 0x7925b5c29b1589 0x13ec004800d001e) (w 0x2dbe147866096db 0x58a5b8c00f03bd 0x19e549830900ce 0x4c609981310bb9)))) (q (q (q (w 0x175649d85d51279 0x98a5b9c28104bd 0xa6c1824b758122 0xc0e0a9830296ef) (w 0x2afa5bcc30d0609 0xd741e34b7b857a 0x2df644f887486bb 0x1d4a5bfc20315a1)) (q (w 0x2b645b64b8183ce 0xb845b64b8395ae 0x45c37b4b8585ba 0x3c37b4b87822a) (w 0x1c34004870d001a 0x2e2e21c81929713 0x2e36007800903c1 0x1dba5c7cb6d0b31))) (q (q (w 0x1ffc007800d0012 0x2e4609a872a8edf 0x27d25c9c1911106 0x8c44984b958a32) (w 0x2e460a28b909263 0x1c125cbc38512bd 0x1dea07dc10901f6 0x1dee006800f0012)) (q (w 0x6240c1805b00e1 0x4ec0a2871880b7 0x2e6e09b87209733 0x1bf43a080fd0f71) (w 0x1bec07e879e973b 0x21ec44140fb81f6 0x340084b9f849e 0x1dee414877a9743))))) (q (q (q (q (w 0x2e7a327c00f0c9d 0xfbc2b8482980ee 0x2e8e04283c0973f 0xcca5d2c1351369) (w 0xed42ac4ba78352 0x9b403b890e9753 0x168c2d288169757 0x140427e85b8975b)) (q (w 0x1e4c13887dc975f 0x2ec6110828484e3 0x204439484af08ad 0x2f411182849767) (w 0xa6c2bf42238182 0x2ed604a8b72850b 0x202a51eca3d08e1 0x2ee60a28bb78b3a))) (q (q (w 0x63c07a88d505b1 0x18fc10d884f0c66 0xaa41878a6b05e2 0xbb609182ed0352) (w 0x17cc1b480e50251 0x1442ee82330cae 0x22d40c882f909ae 0x120c42786330bee)) (q (w 0x190c3238489090a 0x6a41998a570c7e 0x21aa072c0f901ee 0x16bc17883670422) (w 0x120c2e785830582 0x134c26b8481090a 0x190c32386b9116a 0x144c40a41298b52)))) (q (q (q (w 0x7a41e1862b0ae2 0x144410b821b0a1a 0x160c16085af05e2 0x120424284830b9e) (w 0x1dc440787e70b52 0x9dc043421784ca 0x17642ed8a650bde 0x3dc07c80530466)) (q (w 0x23140c78191134e 0x134c34786850c1a 0x1f43c740878352 0x1d42ed82610466) (w 0x84410d80f701f2 0x1834178818f0322 0x85c2e786bd0582 0xcdc13280870902))) (q (q (w 0xc54188881b0252 0x6a409185a9061a 0x1dc440787e70772 0xccc0728852810f) (w 0x1dc4406880b010e 0x114c0d487e7101e 0xbb40c584c70246 0x21e2ce85a91772)) (q (w 0xc4c40d8b5b0e51 0xc3c02740e5862a 0x293a07cc59b0b3e 0x642094c80d1662) (w 0x20a210bc14500ee 0x43c0cd42ed8462 0x16be03b874886cf 0x195a2ecc27d0ee5))))))) (q (q (q (q (q (q (w 0x25fa2f7c493091e 0x6c0eb445188a2 0xc1a00dc24d049e 0xdac26b45f38526) (w 0x151a1b5c3e10aba 0x2cec5ab4245848a 0x2143a445478a16 0x190e0a988ae8abb)) (q (w 0x6a35cc9e7069d 0x63a309c5db0c26 0x13043fb46bd81ea 0x21ae21e88669053) (w 0x187c34f82450035 0x11341d186570c56 0x135c26a85150a26 0x245c45a85630ac2))) (q (q (w 0x2eb2122c6450c8e 0x13b440b43a389da 0x135a289c8190b36 0x245c45a85630b5a) (w 0x273a28ac6450c8e 0x22c48945ad8a86 0x1a7e5538ad08c3f 0x1d2246ac4970e51)) (q (w 0x2782489c80b028a 0x8ca2d5c91f0b56 0x7fc146491f8282 0x1dcc4bfc4ed051b) (w 0x2ad42b749cf8b16 0x20544818aca93c3 0x151448e8530949f 0x51425d880a94cb)))) (q (q (q (w 0x2d6e13f8772956b 0x22241d189cf0851 0x1e7a4e7c8130f3e 0x273e4e78bb9975a) (w 0x1c7424384c11015 0x121c1c44bbb8362 0x29941b58493091e 0x20542a2893b12ca)) (q (w 0x203c3f383b91776 0x21ac4ce436b8362 0x16fc370858307b2 0x26bc2b885430502) (w 0x2d6c1b643898a32 0x160c2c585bf0a86 0xf24433843d133a 0x1a2c43343898712))) (q (q (w 0x270c1eb85bf0a22 0x1a2e1c488150a8a 0x13a42a285d70af9 0x1fdc5dd836b102a) (w 0x1b1448b88b50d16 0x190432286470d9a 0x6c419988890c7e 0x117c07d436b901a)) (q (w 0x1e4427899d0326 0x1b8431f858b035a 0x9fc14088930ee6 0x14644d98adf04ca) (w 0x1a6429745d79022 0x12ec4058145070a 0x15f42bf84e9080a 0xb9c3b946998a8a))))) (q (q (q (q (w 0x19245d3870510d7 0x160c2c585bf0d96 0x175c40a85450d32 0xdac44484bd0fee) (w 0x273c3e88749062a 0xdae3dc879f175a 0x1c743208b511029 0x175e0d884870666)) (q (w 0x2aca34cc71d1029 0x2c1c34c49cf84f6 0xccc32388b51112 0x42c0a6819a8d33) (w 0x160421184148217 0x8b45b9881494cb 0x293a559c53512ca 0x1b0c449893b04ca))) (q (q (w 0x2acc34e86cd0c92 0x13b440983851112 0x2540858a6509d2 0x6e438286e10e52) (w 0x1a640ce81bf0382 0x13143fb83150b76 0x202c25f880d090e 0x1ee41b587d10986)) (q (w 0x1fda1b5c79f175a 0x1d41304ab3898a 0x2eee25f880c96a3 0xe2440983a30a79) (w 0x222441485bb0d16 0x7dc116825c8713 0x64c16782f500ea 0x18fc427862f0c66)))) (q (q (q (w 0x1e7c38280fb174e 0x1e7a317c31504bb 0x245c32086c50712 0x8b432388b50c8a) (w 0xbdc0a2880b05ea 0x99419a863f0c66 0x1ee41b58289062a 0xe2425d880c8713)) (q (w 0x18cc17b81451016 0xa2413283350c7e 0xe263dc831506d6 0xfec22c86d5069d) (w 0x21aa345c96707ea 0x1b561b58889056a 0x1c140d483890c5d 0xdac14487b90daa))) (q (q (w 0x1e7c5d687490fa2 0x121c18a86988713 0x1f44261880b1566 0x18be1c487b91776) (w 0x1b8404a810b1139 0x6fc0e087290e0a 0xe243e8836b0372 0xe245dd862f033a)) (q (w 0x641b2864c86d7 0xe84026841d018e 0x63c26984d50b82 0x1b0c0b581690322) (w 0x18cc30085e7116a 0x4d424b82f70c72 0xc943b94019862e 0x31e19987d0809b)))))) (q (q (q (q (q (w 0x20621c4c8b9066d 0x88402646018b3e 0x150c594462f9036 0x245c45a856109aa) (w 0x222234cc6450c8e 0x161c44446d585ca 0x180245cc5cf1053 0x22e440d46018b0e)) (q (w 0x15fa594c36b1173 0xb9c44449d793ae 0x11362268656977b 0x275e30288f913ad) (w 0x2ef636a8bbd0ee5 0x24a25dfc2bd064d 0x276c2524bc18cee 0x23062c388c09787))) (q (q (w 0x180631786010b9d 0x213c42c880b094e 0x99440d83370c7e 0x213c4da462f8f3e) (w 0xc4c09a832f0c7e 0x1d24132862f0e52 0x86c130432f8f3e 0x213c0c980750c5f)) (q (w 0xc3402683330c7e 0x2f163e8836b1036 0x202c0a289d710b1 0x20a42e78481094e) (w 0xdac40d87b9178a 0x2d04584482981f6 0x3ec197882893af 0x1f445de87050e92)))) (q (q (q (w 0x2e9a414c7b906d6 0x4d44da884f0c7e 0x1c1441487290626 0x1f443cf87b9177a) (w 0x10c06148298e92 0x13451f8772977b 0x2f162448a44947f 0x2ee25e3c54b06d9)) (q (w 0xc941504bc99052 0x173c173804c8543 0x206c5dc88890b0e 0x251c2e74bcb86d6) (w 0x2f2c5dc88890b0e 0x251e1b58bc91036 0x174c59bc1c9166d 0x34415d8183030e))) (q (q (w 0xa9c151800b01b6 0x60c59b81868547 0x2a6c00580db01a2 0x173c2e88575054a) (w 0x20a440b40d18546 0x1e7c3dc82890516 0x3ec1978bac8547 0x9743cf87050e92)) (q (w 0x19545d2425d8e92 0xc3445c42a5826a 0xa8c4a387d104ba 0x1e7c5d687b906d6) (w 0x105c1cd864c84bb 0x4040828053054f 0x269c23784d309aa 0x19f445a88591106))))) (q (q (q (q (w 0x51417b86390bce 0x12c44058363101a 0x203c3f384a706b2 0x12043a487711022) (w 0x174e09a8924865f 0x31a326c52315bd 0x1e7c19787290ba6 0x14415340c78e92)) (q (w 0x134c26a8101020a 0x64417d89a708de 0x18cc46288b5031e 0x51431f8647109e) (w 0xbec46489a6854f 0x414119805100a6 0x5140c781910202 0x7241fd8bbc80a3))) (q (q (w 0x9dc13c86e1102a 0x64402880750bb6 0x5143b8880f0fce 0xe141f3405184ca) (w 0x9d4336823504ee 0x195c308862103d2 0x15c20b839b0c56 0x269c23784d309aa)) (q (w 0x18d447c868505f6 0xcdc0288605109e 0xd8c4068145054e 0x129c1ac84b11016) (w 0xc44189830f0e52 0x204440787e7018e 0x1f44125879f0ee2 0x288a028c4810e92)))) (q (q (q (w 0xb3c2698311082e 0x29ac19b839b08de 0x23e42f18685174e 0x181c42782a7117e) (w 0x51442c895f0c0a 0x12c44058363101a 0x203c3f384a706b2 0x14e24087711022)) (q (w 0x14c39483130549 0x974028870501f6 0x206c3cf87b90546 0x1463a487d106d6) (w 0x132029c27d147d 0x23a42c38b2912aa 0x12c40d487051112 0xdac40d81a30e52))) (q (q (w 0x1f4402881b1101a 0x1463cf8bad0e92 0x22ba02bc3f309cd 0x180440d40c780c6) (w 0xe8c19289d6820b 0x22242c388f30b9e 0x8d61b5881b0f3e 0xa241458817020a)) (q (w 0x9761b5879f0f72 0x2eb43cf836b0209 0x2a4402641058f3e 0xbd42c3822d0b9e) (w 0xdac40d87b91112 0x18fc3198105175a 0x1f443cf825d0666 0x9760e08bba820b))))))))) (q (q (q (q (q (q (q (q (w 0x97437080531759 0x9d607a819a80a7 0x42c11a82a101a1 0x67412e86e1012a) (w 0x1e7c3e8810500a6 0x14e1b5881b00a2 0x14c38281bf1775 0x2eb43e88051020a)) (q (w 0x2ca45d640538f3e 0x14e029830d0f3e 0x173a068c4891175 0x14c5df41058b0e) (w 0x8d64f18b0680a7 0x222402981051759 0x14e1b5881b0f3e 0x1b8412e83d90711))) (q (q (w 0xa86132828104bb 0x15545d683a31329 0x1343b985930b9a 0x12d4150825d04fa) (w 0x97613284810966 0xf6440a82810dc1 0xc4c0dc88bb046a 0x1204132825d0e52)) (q (w 0x276c2e285b8846b 0x25ea12ec523122a 0xc3c27a8aeb0a86 0xccc1238279061a) (w 0x2eb43248917066e 0x203c583868f0d12 0x21aa13cc5a90ee2 0xa8e38282a185ca)))) (q (q (q (w 0x97440a8279037e 0x1204408835906c6 0x205c14488c084bb 0x231449a82f7178a) (w 0xc4c0dc89230c66 0x8d412e8729129e 0x1fdc405880d1112 0x14c26284c3097e)) (q (w 0x1e7c3dc87d100a2 0x2c32028c36b1036 0x1b82029c22915c6 0xb2c17a42358d56) (w 0x9bc40a425d849a 0x9742d685be84f3 0x190443286330d8a 0x2eb444983150c7e))) (q (q (w 0x9bc4818a0c854b 0xe8c2148583054a 0x1e7c3c7881b175a 0x2194319825c854b) (w 0x97431f889284bb 0x9bc52742a7862a 0x204c11882a704ca 0x1e7c3dc8889054a)) (q (w 0x1f4440d80510f1e 0x20544818b9e854b 0x4f609e891e854f 0x205213ac07504e9) (w 0x150c132826f06da 0x204c1188531049a 0xcc2167c4e909da 0xd3a12ec25d0c7e))))) (q (q (q (q (w 0xdb448a841f0aa2 0x9941378815133a 0xe8c409823104ba 0x204414488f30afe) (w 0xe8c17e432f8b0e 0xa9c4fe436b8f3e 0x205448186e1133a 0xb3c132826f04da)) (q (w 0x18dc313892f049a 0xdac409823105ea 0xb3e2c3879f065e 0x26741b68a1f0e09) (w 0x9bc31f881513a2 0xbd412e863304ca 0xcbc1b588130462 0x1e7c3dc88110b0e))) (q (q (w 0x203415280510f1e 0xbf212ec79f175a 0x97444442fd89da 0x265c34d425d8fa2) (w 0x204c38280cd037e 0x13a4276843d08b2 0x129c28f89950b72 0x12042598359096a)) (q (w 0x161c57581050a86 0xc345d6880d1022 0x97444483130e52 0x1e3c3cf87b90fa2) (w 0x15ba12ec2a500a2 0x205437083fd0a96 0xcbe132826f04da 0xdae276858d0d71)))) (q (q (q (w 0x1ca21c4c0fb0e91 0xc3418981050962 0x1e7c16582ce896b 0x2e9c15142cb896a) (w 0xb2c17b86330c7e 0x1d243e88ab5096a 0x1e3c3cf87b9175a 0x222412e82a500a2)) (q (w 0x93a028c25d097e 0x8b4533425d90f6 0x2bfc485813d04ca 0x1f9c5688aa70026) (w 0x14410487b90ee2 0x64c0418a62827b 0x31c23f42a3831e 0x298c48580130902))) (q (q (w 0x228417b822d025e 0xb64144829d0af2 0x21fc09e82a301ea 0x13043fb84510bde) (w 0x121c249848f1016 0x18cc45a85ab0412 0xccc31f8647109e 0x1dc440787e70362)) (q (w 0x20643dc8315101a 0xad43b9401380a2 0x44416f820905b2 0x202c2438a570e0a) (w 0x203400987490986 0x14440c87b9062a 0xf04118838c8027 0x197400f802104a6)))))) (q (q (q (q (q (w 0x17bc43f814114c6 0x21422881910326 0x123c40584c10fee 0x22d42d584870926) (w 0x191c42788650cc6 0x1f9c0d883330c7e 0xc544068771101e 0x4c3c788190f72)) (q (w 0x23c45740219036 0x28b2063c19b12ea 0xbdc55286390702 0xa74063812f029e) (w 0x1ee42898ac50512 0x250209ec0510222 0x2b1407084e9080a 0x31c151c29d01ce))) (q (q (w 0x8c41c28a3d025e 0x1ca4370813d1026 0x16ac0ce81b90382 0x121c52b87050222) (w 0x131426187f71016 0x4c3c780210e92 0x206c18a880d00a2 0x202a009c8190f72)) (q (w 0x166c40b40218986 0x4e40c8013018f 0x206209ec4ed15a1 0x82152c8170b36) (w 0xb843b942cb890e 0x14400982cf85ba 0xe361fa8b1e8027 0x1dca247c2cf00a1)))) (q (q (q (w 0x8b448544b58506 0x4c3e844f580ea 0x220c27a82f88027 0xaf42e644f5828a) (w 0x14e13f80528b5b 0x1dcc2d6c2c10b59 0x11d404345d38a96 0xb6c2bf85cf0e0a)) (q (w 0x1ee416082b5057a 0x176e3b9808780a2 0x206406380531032 0x2aca2f1c8150e92) (w 0x1b8416d812907b2 0x2034132828116b6 0x824584412980a2 0x14402985d30c03))) (q (q (w 0x4c3e885e30252 0x176a029c48f102a 0x1452094c0c70442 0x1d2426287f707ae) (w 0x203413283370252 0x174e16f87728253 0x21c06345db85b6 0x144c45240879032)) (q (w 0x14404387730452 0x26c2898ad08bc7 0x1d24262820904c2 0x206409480510bc6) (w 0x1d2404387728253 0x14541eb87f7098a 0x20644068265066e 0x145608688ae810f))))) (q (q (q (q (w 0x2c34043860100a1 0x14c00987d10252 0x263a029c48f0f1e 0x13b44ef40878452) (w 0x178e1fd89388253 0x92c063854b16b1 0x180600980531032 0x1fdc47a8a3913b9)) (q (w 0x9142af83d70a86 0x18fc3228865122e 0x144164880f0fce 0xdaa122c52d0496) (w 0x17442e7836b8a9e 0xc34189872906b2 0x279c2888245066a 0x20443b982030a16))) (q (q (w 0x13b413785bb0f72 0x223a122c0510252 0x91440c462190ca 0x203430080c7102a) (w 0x206402980130fa2 0x1f9c186804e848b 0x1ee402882c90ee2 0x33442e869c8c03)) (q (w 0x13a430085cd0a86 0x1443dc858f13be 0xe7c2a446018ae6 0x1a5c1cfc0cd0a6a) (w 0x1a8430d801b0c4a 0x13c18885e10bbe 0x1474101850b09d2 0x3e430087730422)))) (q (q (q (w 0xb243b8880f0fce 0x1ee411888190b76 0x31c2b9855b00a2 0x4e427540f99032) (w 0xe7a09cc2f505f2 0x1a8409c8637125e 0xc942f084e90e52 0x1dc440782a913be)) (q (w 0x8c42dd80510592 0x33209cc5730f72 0x142c2a184e9123a 0xaa628e82030ada) (w 0xe7e28d83fb0ae1 0x17342e785511289 0xa442c781390afe 0x1ee440882a90ee6))) (q (q (w 0x4e61cf855b00a2 0x173c2a8858d069d 0xc4c39483590ba2 0x1ee409c8811061a) (w 0x99c37080c7073e 0x3e4132826d04d2 0x13a07cc8131032 0x6a09cc26f0b36)) (q (w 0x8c42ef861b0c42 0xd6c1c083c68037 0x174427483590a6a 0x1d40fb854316ae) (w 0x222c126826b0fee 0x1b3448b83c907ae 0x18fc322869910ca 0x204400d8211066e))))))) (q (q (q (q (q (q (w 0xc44186826f0462 0x4e41898729061e 0x1441648819102a 0x1f9c40787710f72) (w 0x1f44122881301f2 0x123c0298013101a 0x13616f804c8037 0xb6c10385d904c1)) (q (w 0x42c0cd814f115e 0x1dca029c111012a 0x144c40b89df010e 0x3e640c80510b36) (w 0x66c097894305f5 0x222c126807503ee 0x178c33741398462 0x18a42f48138848b))) (q (q (w 0x20541b1801c8273 0x1744122861906b2 0x166c0ee85430d22 0x19ac34e85350a66) (w 0x26e41a7401d9022 0xe7c097855106b2 0xcb440a82f9048a 0x17a409c826504de)) (q (w 0x204c1188385003a 0x1ee4408881901f2 0x14c3c7804d0222 0x130c40584c50fee) (w 0x6fc38281c10dc2 0x1440ce81b90e52 0xb8c40681b10e92 0x14400d81bf0e0a)))) (q (q (q (w 0x4e00987d1101a 0x12ec3a484f51015 0x18cc02887b9097e 0x4c426863f109e) (w 0x1f443dc881b062a 0x1e040c8401b8f1e 0x1d240a28085003b 0x12ec25f87f71016)) (q (w 0x1ee418a8013097a 0x12ec489404d8fa2 0x13400d4053897e 0x214441401b9036) (w 0x3e6293834e809b 0x176209cc29d0825 0x82413082d9056a 0x21407a86e10f1e))) (q (q (w 0x220c42c89b100ea 0x202c3fb8051109e 0x1d243e889230f72 0x12f43dc8053097e) (w 0x28fa122c0130976 0x20642a580c7161a 0xe1413e823484d7 0x28fc1b588131612)) (q (w 0x31c02882091022 0x202c3fb826b102a 0x14c25f87491032 0x174407284bb097a) (w 0x1ee418987290962 0xc3400d80130fa2 0xe1449b4235848a 0xcbc54c836a84d7))))) (q (q (q (q (w 0x1a5c313826b1026 0x64440b86050c12 0x8d43c780850b36 0x1ca425885d10a86) (w 0x914186831301ca 0x6c3e888111032 0x1fdc25f874900a6 0x4c25d880b097a)) (q (w 0x14200dc48f0f72 0x1d240d487050bb6 0x1f4400d8013097e 0x6e25f87488027) (w 0x14e2ce85a11091 0xc7c53840e58536 0x121c1f684d2846b 0xaa611b89f0848b))) (q (q (w 0x201a17dc59d1045 0x10c41df430f8b3a 0xcbe2ce86ec865b 0x2400681df05b1) (w 0x2d721accb6f001e 0xf6440343c78b3a 0x104e26984d5088a 0x123e16d82df078d)) (q (w 0x14745cf44f5910e 0x149e260879c8a27 0x52a2a4c32b060d 0x642001c0030bf6) (w 0xf64293414b90a2 0x21a2293c6d90f42 0x178e4b984d3086e 0x178c2178433136d)))) (q (q (q (w 0x17ee1738a708bc7 0x18343318b8b077d 0x2402300c68f0d0a 0x180426b84330862) (w 0x1304293879d00f2 0x149e2d286d908ce 0x169430cc2e50bf5 0x1702312c4f50c43)) (q (w 0x1dc4544637890e 0x13d417186248c73 0x195627683aa8c4b 0xa32ec5a514bd) (w 0x2dd2001c07f0106 0x15e4214407f8472 0x169453840838aee 0x1c64261872a8aef))) (q (q (w 0x19be56e84970af3 0x98a344c5190f55 0x9b431c46a1813a 0x134c22286ec8c73) (w 0x2bd451a46b98826 0xf5c375478f8e72 0x25621f2c3e50dbe 0x148428646eb826e)) (q (w 0x111426088229053 0xc1a209c4d30826 0x1bea0b7c17902de 0xa0c2b841798b4a) (w 0x98a1f7c3ef0a4a 0x2d1439f48698416 0x3ec07f86f290d7 0x21ee042819281ff)))))) (q (q (q (q (q (w 0x7ec130489381fa 0x345c648a184fa 0x3c00681629173 0x2306510853a9177) (w 0x1224464c1370bc5 0x244e32482ee9203 0x8644fa491f8d1e 0x24d631f82ee924b)) (q (w 0x1f408083a10b09 0x25c40b584d50102 0x22d42eb8a95031e 0x191c42788c50bfe) (w 0x1dc4199863f0c82 0xc7409b880d0912 0x189415043a18e52 0x175e14186608b0b))) (q (q (w 0x24de423854b1081 0xd6249cc2df0011 0x1baa4a1c2df05b6 0xa6c06346eb8912) (w 0x226c5298304818f 0x1dc06385ab061a 0x226e40d848704da 0x1ca44a2c31d0b55)) (q (w 0x222444d86e10392 0x1f440ce881b090e 0x161444449479032 0x22bc1608938929f) (w 0xc1c47685cf02a6 0x166c40b829b02de 0x206440881d30646 0x13044058749128e)))) (q (q (q (w 0x1d742c28625101a 0x2c8a0b7c94f098a 0xc340b5833500d6 0x23b404685ff0c7e) (w 0x22bc302884f0792 0x44c086818f117e 0x12240ce80f50256 0x202c0e48729026e)) (q (w 0x250c26287490982 0x5bc2cd88170536 0x20343e88819129e 0x1ae2c286251022) (w 0x23618288ed0481 0x1e3a095c8350c9d 0x9020b7c6b90912 0x13bc23f80690a72))) (q (q (w 0x55c2e783070ba2 0x1a653984a70646 0x261a23fc5a11009 0x198418344ef84de) (w 0x235a3c7c8e30d73 0xd2e1a5834d0972 0x9421acc8e306b1 0x12e631f8865059a)) (q (w 0x2c1c402c8b710f1 0x52e0a58962902f 0x22fe33088b90615 0x143243bc8770c7d) (w 0x2f0454a49398a22 0x22e445d830a928f 0x21de43b833692b3 0x134c09883cb0899))))) (q (q (q (q (w 0x22d40c8845109aa 0x4c631f8647109e 0x195a226cbc30ba1 0x21da248c4950922) (w 0x5a24ac26d00f6 0x1dcc32282110be2 0x1254186831f066a 0x114426a85ef0bda)) (q (w 0x1d24489866b0d1e 0x1f9c0ce81230386 0x1ec40683d9101e 0x251200bc26d0fee) (w 0x5c0e987290596 0x1b843e8880d033a 0x70c03484c6802f 0x74c0cb894280d3))) (q (q (w 0x253c00b881b00d2 0x1ac2c288191022 0x16aa00bc6250eba 0x206440d831d092e) (w 0x214186887680d3 0x219400f82508247 0xcd4454863f0262 0x232098c0850246)) (q (w 0x1134063c54b018e 0x9bc40a82651022 0xc842e941978eba 0x67409881970597) (w 0x1ca43b8880f0fce 0x1d740e387490392 0x7c2ee84908263 0x94422880cb0266)))) (q (q (q (w 0x213c43288b50322 0xcd4454863f0c8e 0x174200fc0850246 0x20541658819018e) (w 0x4c4240801f04de 0x1ca4263874900d2 0x206400b81c9038e 0x1dc440687d10fee)) (q (w 0x1ac0ce87e7101e 0x1614312875d129e 0x1cac4a28824802f 0xc540848638803f) (w 0x1e84371882500d3 0x1a43de406b8f76 0x1a641787a30dca 0x1e5a063c1450bc5))) (q (q (w 0x121c46f40cb8b4a 0x1ac03480cb018e 0x130400b875d033a 0x1ae26088ce80d3) (w 0xbf413682ed0f51 0x32c2d2865d0db2 0x674009875d00d6 0x2c5400b801300d2)) (q (w 0x1a626280170026 0x31c24485a50e3d 0x23bc26080cb119e 0x1a40e48b150026) (w 0x5c009819d098a 0x48e2618b1480d3 0x62c263852711dd 0x342098c013033a)))))))) (q (q (q (q (q (q (q (w 0x1b6438f83d904da 0x70c2d2879d0f42 0x32c091875d098e 0x5c00980690262) (w 0x48e00b801311de 0x1c7c04281350295 0x16943ce873f0f62 0x1a2c41f41318196)) (q (w 0x2f1c422414b907a 0x1d520a5c14b05fa 0x52a0cbc26f08c2 0x9bc17c85a10462) (w 0x18d431f833504ca 0x4d40c88605109e 0x1cfc38f80850626 0x32c2d287a70f3a))) (q (q (w 0x7243ae819d0262 0x4c0348123038e 0x5c0098887002e 0xf4424840699162) (w 0x22d4513886709a6 0x191c19b40cb8bce 0x10cc30088668247 0x4c61ec885f0326)) (q (w 0x912034c2e300d1 0x23920a5c44504da 0x208a128c069002e 0x1114534401f803e) (w 0x1bb442f82168597 0xcba10bc2fb0b3a 0x85e10b82ed84da 0x1224226c59d0e71)))) (q (q (q (w 0x85c0e482fb018e 0x4c3ae819d04a2 0x182c2608069002e 0x4c4403421780d2) (w 0x62c558859d0dda 0x85c00982ed033a 0x4c600b875d00d2 0xc3a128c3130899)) (q (w 0x4d400e42ed810a 0x944176859d0e72 0x67447281310392 0x1a400b80130eba) (w 0x76034860b042e 0x7403484c511cd 0x1b7c1368a688263 0x130c0e387270ff2))) (q (q (w 0x1d1c3db84450386 0x247c0b741c9900e 0x130c0e387bb0db6 0x5be0ce87410386) (w 0x1b8a10bc1c311cd 0x94637686d10596 0x167441180d10e71 0x74c261825107b2)) (q (w 0x4c40b781c9042e 0x1d740098069003a 0x71c47340d1802e 0x1a400e80d10263) (w 0x9b4098832e81a3 0x5c009875d01a2 0x1a4305801d00d2 0x34610c856c803b))))) (q (q (q (q (w 0x7400980691101 0xe143744017802e 0x1a64278934803b 0x4243d041318362) (w 0x424538416f9016 0x64c17282e70ee6 0x2abc0d880770262 0x1e1a098c2e30eba)) (q (w 0xb7c16d8b5d0296 0x21da0a5c1b105f6 0x6c40a581c78646 0x1d7403b826d1112) (w 0x20640e3889a8297 0x9b403b814b1016 0x52e3ae88890362 0x52c0e3c32f0dc1))) (q (q (w 0x149a098c4c10262 0xb8c187414b8362 0x131c3fb814b0393 0x2eaa098c18b0262) (w 0x2a520a5c1b102de 0x1c7c091c1230bce 0x1dc0a585a50362 0x1304098875d04da)) (q (w 0x1a454a414b88f6 0x202c394807700d3 0x1d74260814b0dc2 0x2eaa0a5c1310362) (w 0x1fdc36f879d0212 0x52e3ae814b0362 0xf8c248885f144d 0x74e209844510ce)))) (q (q (q (w 0x1dd43f4872b1046 0x1dc13681b1103a 0x48c22642178eba 0x1a3c13684c1042e) (w 0x6c43ae80771226 0x202c0348728842f 0x1d7403b82e3042e 0x1b42034c4c10362)) (q (w 0x1a437086e31202 0x201a034c1b10982 0x244c34782e303a6 0x1b7c393846704da) (w 0x1f943b687fd1562 0x52c03484c70fee 0x6c43ae818b0262 0x4c645c830480d3))) (q (q (w 0xd3c1f5806f0445 0x13b421489fb0b12 0x7e4117843a8297 0x1a141f083dd0ce2) (w 0x74e24384d309b2 0x10fc43f83dd0939 0x196c0e9843d0886 0x4fc2a282330bba)) (q (w 0x121c0a585e30f52 0x1e6c3af87a50f4e 0x1d7403e808100ea 0xbf4577407d8ab6) (w 0x1f43d883230b0e 0x6c43ae855b04de 0x1f632e85a500d6 0xc7c09fc2950119)))))) (q (q (q (q (q (w 0xfbc5ca8b6d09da 0x293408287b08297 0x1eaa0e9c481090e 0x178c0c6814b00fa) (w 0x1ac2d2865d03a6 0x21e41f3407d8362 0x11b41cd86110cda 0x1354221843f085e)) (q (w 0x23e431f868509a6 0x6c40c98605109e 0x21e40a587aa831b 0x6344b4868f0c92) (w 0x1e943cd81d300fa 0x1d7403585a50cba 0x12d2035c0a30362 0x1ac150407d85ca))) (q (q (w 0x52e40284d280d7 0x233c38f81d31191 0x13040d885a50cba 0x63600b806900d6) (w 0xb940e9c9550ee5 0x1ca4244814b087a 0xa9a0a5c5871016 0x2eb40a5881500fa)) (q (w 0x202c3cf83a11036 0x1d7400b806b031a 0x222426080690362 0x1f62d2879c80d7) (w 0x1ae035814b8fee 0x834567418d85c6 0x7e601d81130126 0x79210bc1550c85)))) (q (q (q (w 0x130414d8a6503f2 0xa920fcc15302aa 0x7e60fc822f80a6 0xa6c2cc82df16d9) (w 0xa940298251940e 0x1e3a029c1f904a2 0x281c029832305be 0x1c0b1405383f2)) (q (w 0x178c17d41f9800a 0x9461528ae90362 0x7a150cb6d16d5 0xb6c150401f95d2) (w 0x1304097825105be 0xa96112850c8543 0xd2c16f82db1175 0x14c260818b0542))) (q (q (w 0xa86034806b031a 0x1ca2153c3c70ee5 0x7c09b82cb889a 0xb6c2a4829b04a2) (w 0x63402984c10362 0x7e150806900d6 0xb6c128c66112b1 0x14c00f834b05be)) (q (w 0x1a40c584c1031a 0x7243fb401f80d6 0x1dca00fc06b003e 0x2484029c2e70aee) (w 0xee4263888902ae 0xf1a034c18b003e 0x174c16f8157140e 0x1a41718157140e))))) (q (q (q (q (w 0x62c00f83b9098e 0x240078ba080d3 0x63619088be80d7 0x212a0e4c2bb0cc1) (w 0x18fc2ce873912c6 0x6c40978191109e 0xd6416981308543 0xb7c16d8333061a)) (q (w 0x213c31f82a111ae 0x6c409784770322 0x1522098c75d010a 0x161409882db01ca) (w 0xee42638069129e 0x191a072c01f0316 0x1fb439884450196 0x2d7419984f10efa))) (q (q (w 0xb6c3c7830d031a 0x161409880e505be 0x131c3ae80850362 0x1a40c5801f0772) (w 0x7e4a785db129e 0x602034cb6d1729 0x188400940cb80de 0x10c06240e5803e)) (q (w 0x3ac19281828263 0x39617180e48543 0x2102169c487018d 0x123c00942ed8f2a) (w 0x7e00f80e51112 0x243a02ac0550715 0xbee19b80e58972 0x23c2197c3130da1)))) (q (q (q (w 0x7c41682e3003e 0xd6614185128697 0x7c406859d0695 0x23bc171860a803f) (w 0x13b45bf434b901a 0xe6e114898a8717 0xe8626084c50e95 0xe843a384c30ff1)) (q (w 0x1cfc26187a08743 0x6e40e086d0878f 0xfae17188e487cf 0x26aa209c6a509dd) (w 0x1a2c32e44458a9a 0xa54183444d8db2 0x11ee14a866088a3 0x1f04276851d0846))) (q (q (w 0x11145a7839f069e 0x65e0cb88e6891f 0x200a248c31f157d 0x2a1224ac8010a8a) (w 0xc7c3b9449d96da 0x22e4006849c8973 0x222224ec4c3098a 0x3c328405380a6)) (q (w 0x1d9226cc00d0012 0x241c4a144ef864a 0x2c1408884f185c6 0x253c1f5894f003e) (w 0xb94173806887d7 0x15f406f889c80d3 0x169422640df8af6 0xb8c3d5444d969e))))))) (q (q (q (q (q (q (w 0x144c171844c8a27 0x4ec39c45278b4a 0x15b624084b3147a 0x3b4144841101c1) (w 0x1ce417a808f0ca6 0x4ec2f4819b12ea 0x9ac498869d025e 0x16342b685cb0a86)) (q (w 0x131440383850462 0x173c259873881c3 0x24b217ac30d0626 0x384420893713de) (w 0xd3c2c682f51046 0x1bb4088839f120a 0x2224483822f108e 0x167426284c30a4e))) (q (q (w 0x65c136826f04ca 0x9bc132852681c3 0xfac179801304da 0xa8c32941978eba) (w 0x66c4ba8739011e 0xe1451e812f0276 0x201c26188230462 0x1272047c111098a)) (q (w 0x13b4562897d0522 0xc54243808f1082 0x8bc41188470dda 0x65c44488d9120e) (w 0x9b4137859d0986 0xfac179801301c2 0x2c1400b801f0eba 0xb8c0344017803e)))) (q (q (q (w 0x1b342a1841280d3 0x13a4186853515d6 0x8c41c280df009e 0x1e742c382fd0f52) (w 0x19741e3875f0f36 0x13142d085a505e6 0x1694034851305c6 0xa0c1728a70809f)) (q (w 0x28540e086d9089a 0x162c02940698b4a 0x17543d484ed0852 0x121c03487ab07ae) (w 0x19741e3879d062a 0x13c17185a51166 0x4c00b84f5098a 0x7c3ae83eb05e6))) (q (q (w 0x13e11f8a84802f 0x5e00f80171609 0x1e8a00fc1490815 0xd2a029c5a505c6) (w 0x15d42e64017802e 0x14bc1168543060a 0x1a627481f50a6a 0x22c200fc147003d)) (q (w 0xd0c523408f802e 0x38611889a081bf 0x23a0cbc1a50dd5 0x16743e8408f85c6) (w 0x5c04782a38fc2 0x23e0aa8768802f 0x1aaa17ac2251171 0x29921a5c385026e))))) (q (q (q (q (w 0x1b421f5c661001e 0x29920d7c1a5035e 0x130c1f5440b8cc2 0xadc162857c8823) (w 0x10465b68410856f 0x1b4a209c661171d 0x22e20d7c1af152e 0x11365b68a85165e)) (q (w 0x2bba24ec1a10e59 0x23b40b144b38b1e 0x6fc3ee4163860e 0x6ac37f44f58e22) (w 0x6fc37945138362 0x2db420545278362 0x243bb440b801e 0x1c522b6c00f001a))) (q (q (w 0x25aa2bbc59d01fa 0x207c2b6458587ae 0x1ae373806a8adb 0x1f4456082dd1101) (w 0x16ae17088808b33 0x16662cc85d38fa2 0x256a2eac8d51035 0x1ce22edc703156e)) (q (w 0x125c40445dd892e 0xe5c1ae45e38e4e 0x1c5c223881a86bb 0x17762ee884a872f) (w 0x208a187c30f0fed 0x104c32745e7976e 0x17b643e88148827 0x18060c886771639)))) (q (q (q (w 0x3c2308c151140d 0x10b60bf8185085a 0x252a310c66111e5 0x5144124625804e) (w 0xf6457046438f96 0x245b8464f8d0a 0xf5c381465b801a 0x1c8409b87ba8cdb)) (q (w 0x1a2e1488b888ce3 0x1a964b788590e55 0x1362355c899049d 0x125c57a44d98e62) (w 0x111c40a46e994c2 0x111c3dc46eb8e22 0xde402547718dfa 0x2d92025c0bb0182))) (q (q (w 0x92c138422b8456 0xde60888b8684e3 0x13ba07fc2c901fd 0x70c08544ef8646) (w 0x19be2dd866e8217 0x19323bac0d716cd 0x14041b5464d868a 0x18e60d6863886d7)) (q (w 0xd2a3bbc1ad1755 0x69400c434b8342 0x1a629680688033 0x10023bec1b91309) (w 0x4540f04401868a 0xd441bf478f822e 0x1fb624f89948f2b 0x1ee2401c0fd12dd)))))) (q (q (q (q (q (w 0x67c39a47b99656 0x77c56848058eaa 0x77e004800d001e 0x112c387481d96da) (w 0x1fb446b483f9026 0x1cd21a6c501069a 0x1fb638887551006 0x6bc372849d0e99)) (q (w 0x20543f687c4835f 0x1fb64028710893b 0x13ac30d800103ad 0x332000c1db0bbe) (w 0x84c00084f309ee 0xbe412982470556 0x189c118888b01c2 0x181430486350d2e))) (q (q (w 0x176c3a34001828a 0x2e645c8874a819b 0x214000804c81c3 0x144c29387428003) (w 0x2fc03681d0809b 0x6f436e40bf8186 0x2b1c0e08ae683af 0x1ecc0df86fc83b7)) (q (w 0x94e1eb8ae48427 0x6943918153011d 0x782047cacd0e86 0x69618483070532) (w 0xaae0ac81510ca1 0x1bfa275c86f0669 0xc3419941d783ae 0x13de0458b7289e7)))) (q (q (q (w 0x16a2edc2bb14fd 0x6fc36745df83aa 0x2c743a3461b8382 0x6e415546358ea6) (w 0x1b72047c08f02b6 0x56e1f38723036e 0x22e2155c2b90259 0xf9e13082630442)) (q (w 0xc2a328c24115ad 0xcbc36d430b846e 0xede2a983b6865f 0x15aa197c32f0665) (w 0x14ba2a9c4fd09fe 0x3fc1c448058d9a 0x8b45bc85be81ff 0x16fe2f283308713))) (q (q (w 0x179609682bf01e5 0x1b42422c3151479 0x68c368486780f2 0x514237486f835a) (w 0x21f603c86ee90ef 0x19de42c867710ed 0x1c8c37f819f0e85 0x22660d486f09117)) (q (w 0x226e09d83171479 0x12da44ecaa10fa5 0x135245dc343068a 0x193e1ec807b0c9e) (w 0x1b9245fc58b1339 0x186e30d87090376 0x14bc4e183511405 0x198c366891715ca))))) (q (q (q (q (w 0x15141eb86c30d92 0x1962364c3851276 0x233458e40d781ae 0x2bdc3aa46599276) (w 0x22660d188989193 0x242a466c38512c9 0xc4c49148d580ca 0x23ce140826091bf)) (q (w 0xf5c3aa49018412 0x75c3ea49138e8e 0x8c44a041d78c36 0x248e2e2857e923f) (w 0x1d7217bcb9905ed 0xf5c27a49099212 0x1bcc0d9871889eb 0x28ea445c88b1132))) (q (q (w 0x11ec18348998552 0x24b61058a7888f7 0x902498c8910d45 0x54c0f0493580da) (w 0x24de5bb8a1700ca 0x14c24a0c15303c9 0x20064048801092a 0xc12414c1ff1051)) (q (w 0x2264448815303c2 0x5544a048998552 0x251610d850c9283 0x205a4a7cab1049d) (w 0x251c3ed4817837e 0x6d436949598e46 0x6c43ac495f8e32 0x6c439f482d905a)))) (q (q (q (w 0x1b34034496f8f46 0x2c5c3a940698d0a 0x18865b6862092e3 0x19650b806516ed) (w 0x2122437c86f12bd 0x1eb22cfc59f0b46 0x249a2cfc59f1496 0x212610482d90512)) (q (w 0x286a493c3e70eb9 0x3fc39f495f91ae 0x123444d40fb81f6 0x26542c583ea81ff) (w 0x25ce110840a9137 0x193429185b90b16 0x13ec468845d175e 0x12a4256849f132a))) (q (q (w 0x251c390449f8b0e 0x148e3dd87b70f86 0x251e0c788591735 0x64a2d7c5af0dc1) (w 0x19c2a0497b80f2 0x39443c40678472 0x1702072c08504de 0x22143474985863a)) (q (w 0x261e16082e8910b 0x2132095c2e10255 0x21450e485190a2 0xb743d6498b84de) (w 0x4ac3d6498f975a 0x4ae117898f175a 0x103620b842f0819 0xf2e1e5848509a9)))))))))) (q (q (q (w 0x64a20bc1350321 0x1de03b825d84ba 0x22e23d6c2dd045d 0x2c08c498f85c2) (w 0xb742164997800a 0x16162c2887a9343 0x63a2c8c5911339 0x32607b81250192)) (q (w 0x3de036814f0301 0x22f24d5c60d0325 0x115c27348bd87ae 0x121c23649b7839e) (w 0x270e47c84729373 0x152650c89e90a91 0x3249dc30d1275 0x25524ebc2371266))) (q (q (w 0x143a4edc43d0b06 0x57c263450f8412 0xaa4033415982b2 0x12f425d84bf15e2) (w 0x1d4042892680cf 0x10642708954924f 0x27a61c2884093bf 0x27c60098a010ee5)) (q (w 0x2a7a1d4c3a90729 0x22e2501c00d0012 0x412506c2e705ca 0x6a44494a1b8646) (w 0x287e1f8856a943b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459641490674747247342876098591),(1,14955417426364607916704153666395979791),(4,125356406538375),(6,125356406538379),(7,125356406538387),(8,657604719695413264),(9,1523798),(11,15033811097),(12,2535548817783202240660741470543901),(13,15100198942),(14,8633724794875492786192),(15,122407096840672632358789126),(16,10671046742),(17,515043509127709532471063355532),(28,1139543212648267957),(36,900812295659192457),(37,435805674616520401644369838214),(38,86871619936289),(39,71032730812578761679421578),(40,12483739734),(41,1121519462786007127),(42,12175328513094859710491),(43,68917073743777711762178193),(45,66498447197151379519078544),(50,1094478076094898315),(51,8670987651866951114927),(52,106697038655912803757285450),(53,98967321968656),(59,14508844018487257410486289),(62,113261912186958),(63,8670811983992216232071),(65,136905506840755),(67,15168102569),(70,1053945679448522926),(71,6899798441129268748321),(95,4543774787472882811956385713053832),(99,29319845736439718850330655),(100,86448526675461624815624211),(101,66498483964537087903039633),(102,5801279234161443803774831741747232),(103,544757697290793403921059741836),(104,1085497268139008167),(107,12483715223),(111,74962367014719950161551558),(112,981871590654828571),(113,136125575894832257351907518491613175422997),(114,34155069282441135797829663),(123,66496823753066854013345931),(124,8892380107599735521449),(125,100066162573335),(127,4612095886679368613917),(130,1139547611231649980),(131,16617195862012035563948715911994859530),(133,716158662683549838),(141,100066162573463),(143,1099011912359174291),(145,27505460689152772346716174),(148,1139544312159592629),(149,1982578),(152,62871559003799853940744332),(156,1094498968963309715),(158,1094503915893080198),(159,8966171565502290632878),(161,122407096840658888262115334),(165,13825917006),(172,1008919578779279507),(173,85771571437601),(177,65893393987040002270527634),(183,981884780364947479),(188,100065759387672),(198,9335079425928473149594),(203,3579078226246335963158),(210,6936818045460759527558),(215,1008893188419747873),(227,16644177936),(228,134705476690088),(233,1121530462130831446),(235,123155504037921),(236,2170465435547780508135207559380998),(237,6457076578413041164321),(238,23757471843),(239,1026944973680312488),(240,94018043199622),(241,6936818041062713122950),(242,124804368777350),(243,133606434652190),(244,14905419600110310195234),(245,92918531571846),(246,99515601338502),(250,16242262243),(252,981871590655615111),(254,792729753027223687),(263,1017922379652120710),(265,837753100084658209),(267,842259452384034902),(273,72543223806126719480479884),(277,128103306305670),(279,2031858),(281,14351864145614343323654),(282,6973711533059362496566),(287,102266259726474),(288,128654538793098),(289,128655344099466),(290,37782510941183410327388192),(296,68916815340722097963122844),(297,100949475383920686996774982),(302,14508844018487257410486286),(309,109411771653779054783848495),(312,131951059410991),(314,720663361888641039),(316,1080911193931391023),(322,1099011913835569335),(326,136904365695145),(336,76472675473257231524511897),(337,2031680),(338,108863530803366),(339,16644473000),(340,846779546028187787),(341,534854176644378894203255701640),(344,517249969341432039186687935647780430217282),(347,133605830926517),(348,116560246309013),(357,16644276252),(359,16711606358),(361,37782510941182860168790047),(374,9150639005139001606187),(375,1441187618040840209),(378,1049464069583937707),(379,94906506713487256108621874),(381,19647073926784454924427278),(382,1139547611231772854),(385,6936818042713054355603),(389,842270998598467723),(391,16644685902),(406,12322825909438941618190),(407,96720928460606464999030800),(416,14794739153262386675778),(421,34156102417216046910119953),(422,1139544311757291745),(427,1058442130840871051),(428,132505044066449),(430,4746623651983399795855580090941575),(435,5903674260600472584327),(437,9335156016812308390054),(438,136905372827824),(442,1139543212648243401),(444,824246153117777944),(445,119310502117542),(452,114854852747382799903588395),(453,8966176078997254119558),(454,1085492868750647441),(456,1085496717980950733),(459,1134990677303369817),(461,1851561),(463,132504641470609),(464,6040436766),(465,15772442679),(468,995415378242396298),(469,129207784546474),(475,623994323983075669076700905612),(483,100061598367774),(485,12986944727088460570656),(498,1080977169931051089),(499,1026919682832384142),(500,1085492868750647503),(501,8966144564797327704232),(502,194068164771872),(503,1121528812259319953),(504,1085492869623087313),(505,1026944424327389329),(512,1008923428546789520),(517,1094500068407804072),(518,34458075608697675058839570),(520,1094500065857568927),(521,9298276031213608435826),(523,10551803340134145040398),(524,136905372598441),(529,133605831123122),(532,136905574211810),(533,133605831188693),(534,465519862336850895076083253388),(546,1085496716571312273),(550,8670951612624034660490),(552,1094478076094881946),(553,123155503849561),(555,1026944424662892697),(556,1121521666105114777),(558,1121521666642092236),(560,1139547611096924190),(573,8966144543904526303386),(575,133054732099662),(583,73451135930691425047806097),(584,6973711525362110013470),(586,8855491110951476633678),(589,1026944424931451080),(590,708174244883314844925967597600),(591,9335174031211086225629),(593,1139544312226996437),(594,1139536064883155144),(597,1026944424931295389),(601,9335147007963584495797),(602,1085466478122246230),(604,851283145185796182),(620,98967322066972),(629,19647258394225192691089440),(631,1139514620849135674),(632,102816619372694),(633,175934544551968),(634,8855121755855695503393),(635,1085463728873414795),(636,297140974714950986839901093940),(647,124258102993071),(649,83569393541151),(650,6752197464743073595478),(651,13724918087124272185396),(657,38884340952089902338576044580126580750),(659,711652310518341665),(661,1117024664621220008),(670,1135039063265132714),(675,9150666048727065870478),(676,616567589962067704939780735130),(681,16175112400),(682,131957302051020),(683,138554371817676),(684,138554573168844),(686,711616025426518031),(690,1067481219825541326),(692,8892380107049778143374),(694,119858848399450),(699,1116976276310319127),(700,85767947010076),(706,279803768576604364068803043350),(712,1139547611097399509),(715,3579064710499651502097),(716,1499200),(719,16644980918),(723,1801505829296980022),(725,100616656052288),(726,16980476085),(727,711647911733485583),(728,76473745654662473696542925),(731,927828388952268815),(735,202864257892400),(745,12282306624),(746,1134992874514653270),(747,8892357563211104788625),(748,810745251450986582),(749,139102986346675),(750,9298275991627162722397),(751,4543804506497413230058005593227408),(752,15089887040847405711394),(753,9298086840441269624910),(754,534854175943384603354314457224),(755,16644784218),(756,3547451),(757,309519165923766794971811274812),(758,16644964464),(759,123315045737123898500644930),(760,3481873),(761,846779546430816403),(763,3449113),(764,3547417),(765,1121496374854230070),(767,3416349),(768,264946977058585738679398121486),(769,1860004240370614286),(773,16644833376),(774,3547423),(775,14794739135668052885538),(776,842273747780231325),(777,50180385215554181418736295569766285346),(778,14647165200672710262850),(779,133606032556210),(780,136901412724790),(781,1008889889078911009),(782,8117274542246028476477),(783,842269899086766219),(784,9335174031210213441704),(785,19647258394225192422604814),(786,8965959893569615552647),(787,3481903),(788,3547439),(789,14942313105852063088706),(790,8043735295270669844679),(791,96768768680078),(792,92919337000990),(793,3383611),(794,856725236946700783730016108570),(795,14020088509750865256508),(796,2398346971400487747601),(797,129207784136843),(798,80273610948675),(801,9298140900131283918875),(804,3547457),(805,711649014735487006),(806,9187564041576979701936),(807,29319845682389375690997777),(808,1053945129290023050),(809,1116972981198831736),(810,133606435037354),(811,15052993570294320398402),(812,309519165923766794971609792538),(813,125356406538407),(814,16241836119),(816,125356406628520),(817,3383631),(819,3481935),(820,3514703),(822,7600743167640612773912),(823,702630267856855070),(824,8043618171433854951451),(825,3449175),(826,2842945),(827,27808651527885493341773846),(830,3514715),(833,1441187618846146589),(836,1121524412534620214),(837,8965941876972217106456),(838,128654538793115),(841,8265069165717538734161),(842,2974017),(843,3416427),(844,794833976715789493584905240608),(847,124258639724687),(848,932341341542989959),(849,8633918497494601515146),(850,86446239585456102966550550),(851,19647258443765338347929626),(852,202864257794080),(853,14508844018487257410519054),(854,1099011914909311159),(858,23879015370781403396653070),(859,1292583126337929242),(860,8412562077157919359130),(861,846779546229530781),(862,1288112508703596570),(863,66497229585940075653529739),(864,8296213655892576140887563882840074),(866,3416445),(867,4612172457219889520669),(868,309519165923789313520307920956),(870,3383659),(874,12215296153),(875,12322934001327489499206),(884,76169927396920719559073873),(885,1080947480969617497),(891,684627416971264024),(910,616566981956874076480680198176),(926,119861331779735),(942,1425454),(944,819735405792378934),(946,102266662355002),(948,80273610948672),(949,1441249191900184608),(951,113261778632782),(952,837753100084912186),(953,12080971862),(954,103366643605651),(955,292759816382890001),(957,123157383282784),(958,563003285641371677),(959,7822338331537795268742),(960,157784281153568),(962,37782289463144990367801366),(963,138550546071676),(965,827018908498896205596313862214),(967,824252750724522122),(968,29319845722916825407553565),(969,1080943079768596527),(970,8560262142083443261511),(982,16241844405),(988,1116994972370542650),(992,1094503917638238408),(995,8929061886975671803965),(1014,8855148809893817745441),(1024,896344759624742151614636867626),(1025,86441406101644783734988825),(1026,1860046026913366090),(1035,34155733486838174628306969),(1038,125358151467176),(1044,136902486646953),(1046,9150593953745940783137),(1055,1053925883809448025),(1057,9298212923638247186507),(1058,309512818472836928721450778650),(1060,453138950417373309717425946650),(1062,1441220604597854240),(1063,3383583),(1064,1292601816894627872),(1065,1445673074652561430),(1066,8707921672962785788108),(1067,1292568831210160160),(1068,10551947470165694996502),(1069,5801383230797183359292692140400662),(1070,238048629882912),(1071,157784281055264),(1072,102816283074587),(1073,133606435258566),(1074,3383599),(1075,5756032712776511356943),(1076,96218677100679),(1077,7600878300365559554063),(1078,100617260703894),(1079,711654512695713825),(1080,9150666049830000328902),(1081,136355146186839),(1082,1058448728514674830),(1083,12765561280206010277919),(1084,1441214007527989280),(1085,10551893420373096783894),(1086,9297807599670978142223),(1087,14315123807345938333762),(1088,16643711040),(1089,10551947470165694996494),(1090,194076486410272),(1091,16644489303),(1092,2031798),(1093,86871888822305),(1094,123155906691105),(1095,226503757791264),(1096,1094477525801844870),(1097,86441406191725022686732313),(1098,138555110105300),(1099,109962371203209),(1100,8965964399368870273158),(1101,75264598415575463453425832),(1102,981868288160776225),(1103,129207784038539),(1104,824254950418817166),(1105,76473450479742294387597524),(1106,127558516924591),(1107,1445673074652528654),(1108,19647258394216945615552526),(1109,3121505),(1110,1121530463808848073),(1111,80273610948694),(1112,1491008),(1113,16912924796),(1114,3514721),(1115,2892097),(1116,125356406562984),(1117,1135030266232520905),(1118,34155733468823776454246414),(1119,1121529914053034165),(1120,71335294353922738880110792),(1121,29319845722916825407553568),(1122,3383643),(1123,29319845736440270149992480),(1124,8855491084563197567006),(1125,1292566082363932698),(1126,109412398870107956041179215),(1127,14631223386),(1128,1139536065151606984),(1129,16241639454),(1130,824254949479268491),(1131,16980418780),(1132,16913465468),(1133,819742004003135622),(1134,12215107614),(1135,1855518784564232221),(1136,100617260753046),(1137,16980418748),(1138,16644522042),(1139,16644292638),(1140,123709622239385),(1141,16309330098),(1142,103366643826827),(1143,123157516910679),(1144,15033876576),(1145,1085463728604979342),(1146,133606502391978),(1147,1589814654229102662),(1148,3416411),(1149,12765664863547799822362),(1150,1139547611231748312),(1151,10588913033502559690766),(1152,1085468127255470222),(1153,136904834941014),(1154,1139543210634641553),(1155,2031845),(1156,127556637876270),(1157,100617059385486),(1158,1134992872366907451),(1159,2398292919958622093326),(1160,121508115734677),(1161,8855364983771751915550),(1162,132505715417264),(1163,3481969),(1164,6494024117452704669832),(1165,1135039612953428137),(1166,199565723009056),(1167,264948790484262719457119920175),(1168,12550840474),(1169,9335147006313444819122),(1170,8560307163784455504039),(1171,8412526036809249185807),(1172,104576031414278396255133725),(1173,2028404384168011861222355525255174),(1174,96768768483463),(1175,3481963),(1176,73450877460084016599351430),(1177,96218677321870),(1178,8633859946850014077069),(1179,8965964399369407144070),(1180,13288915049),(1181,14020376745075893166172),(1182,13577366650333239574576),(1183,702630265642000443),(1184,1022419930287661190),(1185,1026923531659845782),(1186,15570878633),(1187,86445058993852977741291542),(1188,2398346963154150572054),(1189,1094477526070509718),(1190,1094477526070542490),(1191,91281500151110780208930858),(1192,954875282531164297),(1193,119310837670022),(1194,136905573990569),(1195,6715398548333900587023),(1196,4746470112355399432226868566417422),(1197,10551929440923711389721),(1198,1094498968359362743),(1199,76473745663681218024734920),(1200,14027399334),(1201,1441220604597633053),(1202,13356005721448725102666),(1203,136905372598448),(1204,12986944727638752886807),(1205,1292586425275514912),(1206,24181431311140196295327761),(1207,8264961087019841667105),(1208,8634058098081557733406),(1209,1094500068407804081),(1210,5866758253904959512715),(1211,29319698112943136233275424),(1212,29319698112917294823981078),(1213,10551893412126692392977),(1214,132506319249577),(1215,1121529913650045097),(1216,37782916796576828725092377),(1217,8966176068551625236614),(1218,14020088509750529499165),(1219,134702389592216),(1220,10551929453568162258970),(1221,279800745929950883774311161881),(1222,16711958697),(1223,1121521663823216811),(1224,1121529913046130869),(1225,8043708269824413597895),(1226,1099011914909565140),(1227,86871620378763),(1228,127558517113032),(1229,124258706972807),(1230,136905574195416),(1231,1139547611231781084),(1232,5050785512078297151168913534501004),(1233,1121529911972389045),(1234,4462655053787590042416666524139660),(1235,12765561280205473407007),(1236,76171477315286115313942738),(1237,1950076232918024206),(1238,1585381974309797920),(1239,136905372827856),(1240,10551893412126692425745),(1241,1121529914053107925),(1242,10551785325185745502233),(1243,68917073743773313178738833),(1244,12765709902292852555850),(1245,1139544860908806301),(1246,846779546095444138),(1247,76473450479738995181469900),(1248,10551929440373620023313),(1249,1878051077896093722),(1250,9335151511563212128460),(1251,626472924366164552817562976456),(1252,12765709898993713274909),(1253,1139547610761617589),(1254,1062978719844114637),(1255,13577312602188029632529),(1256,1441205211435073561),(1257,14020088509751939129436),(1258,132506319397062),(1259,8412557569709665534091),(1260,132506990485703),(1261,136900540014681),(1262,133606502392010),(1263,1121530463808921769),(1264,8892389117547769364656),(1265,194068164870176),(1266,1589839392301080608),(1267,15168250022),(1268,9150638968849547518027),(1269,29319845722916825340444701),(1270,1135043461982617789),(1271,8966180598542350631118),(1272,1139547609687720022),(1273,1139543212648169673),(1274,1044959370579132584),(1275,1139544862318362829),(1276,8929061901822569136274),(1277,136904365957321),(1278,127558517203150),(1279,11806479192865622065184),(1280,1139547609687875765),(1281,1026919682832400526),(1282,842273746773524627),(1283,842273747780214938),(1284,136905372827817),(1285,1139547611097555113),(1286,136904499880089),(1287,76473745663678469782593736),(1288,133606435135689),(1289,1139547611231617225),(1290,616566981956874076480680189984),(1291,1094478076094898330),(1292,1121529911972421813),(1293,9335174031209676628125),(1294,86441406191734919298015257),(1295,8892393620598714802388),(1298,1121523865732104345),(1300,10551929453568162258958),(1301,4612122915974116933661),(1303,851282596369686674),(1304,1094477525197996179),(1305,27808651491856696255627278),(1306,12987052816778589241376),(1307,127557241856135),(1310,27808651491857247890653210),(1312,2974031),(1313,1117024664621359281),(1314,12765561280206010277917),(1315,74962367014719950161510598),(1316,96768768458887),(1320,6715331001493094449206),(1322,871610736541905742518072639502),(1323,4464548965583463874585),(1324,770207355635908746),(1325,133606435012778),(1326,14020088505352482938909),(1328,9298086833846011830353),(1330,1094498968896159890),(1333,1441187618846318624),(1334,122105197422654854925770786),(1335,851283146058317978),(1336,100067639099446),(1338,842272647530389658),(1339,819708462119526425),(1341,133606435135701),(1342,119861331779730),(1344,8633913992245169733770),(1345,127558516859049),(1346,8670987648019868237962),(1347,1094478076094660755),(1348,8117409665079062012051),(1349,70427603630808318149271692),(1350,9298253519816232632522),(1351,1121529913046163637),(1352,96768768688297),(1353,103366643761299),(1354,10551947455322220896270),(1357,8966135548799832473746),(1358,6567734513308464062525),(1361,11806208973588706598929),(1362,8670987639222433071242),(1363,15167774855),(1364,8892357583554284716208),(1365,100065759912075),(1366,136905372745894),(1368,927828394320977935),(1369,10671013966),(1371,7600896314770914394139),(1372,15033172023),(1373,12987070831177165439005),(1374,1026919682899566760),(1375,98967322083358),(1376,12080971840),(1377,824256600088977543),(1378,1135043461848514738),(1380,138554371817681),(1381,1135039612953886896),(1384,124258639724678),(1385,133606434980006),(1386,133606435258534),(1387,12550840490),(1388,11745444009),(1389,121510666330258),(1391,8892375604000980631728),(1394,12322906976431257542726),(1398,53198639723788536736989320),(1399,1139544862251368636),(1401,15369781454),(1402,7600761199081552486428),(1404,76171219011303095710113958),(1405,121510196109458),(1406,123709286932626),(1408,463043982848657011876903919646),(1409,96768768532615),(1410,10604453918),(1411,12987016787981905813536),(1412,1053944579198673062),(1413,8633913992795529748646),(1414,128655344132265),(1415,133053122068510),(1416,136900540350494),(1417,136901345656862),(1420,139104597278901),(1421,139104932823221),(1422,12765628834750780792858),(1424,1139544860908757149),(1426,124258304319667),(1427,981899631557959818),(1430,1117024664621293736),(1432,136354475475033),(1433,1080981022584717456),(1434,927825092632322126),(1436,76472675504782428916056208),(1437,128104850071694),(1438,9298280541963685331113),(1439,842269899086880907),(1440,1022416083272196263),(1441,136904567423128),(1443,12987016787981637378080),(1444,9335156008563756302517),(1445,123159866613912),(1446,129207985979598),(1448,96768768655375),(1449,1094475325906346131),(1450,13356005721448725102634),(1451,1117024664151195814),(1453,1085466478122491990),(1454,136351522816120),(1455,12765628834200420999194),(1456,13355924648408021327914),(1457,8043492070650799120522),(1460,8892389116999019921579),(1461,9298276039463032807607),(1462,15235186856),(1465,1085463728873414798),(1467,1094478076094898346),(1469,103915124408350),(1470,8670987630975357599883),(1471,1017926777765699718),(1472,133601266843678),(1473,124807120543914),(1474,16711966903),(1476,98967322034200),(1477,10551929462364255281166),(1480,981870484633411611),(1481,86446239585456102966550542),(1483,264946977058585753522872246294),(1484,711654509138894875),(1486,837756402310529047),(1487,1085495067438088337),(1489,12322780866295170981919),(1492,138554573168781),(1494,1982519),(1495,16711983320),(1496,16107577518),(1497,8302030247994227081244),(1498,1085463728873529489),(1501,10671095894),(1503,12685099164),(1506,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084043,get4 s2084043 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084043 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f44c68a0b03e9 0x1adc44145258a4a 0x14943b74883828a 0x1dfa505c99d0b26) (w 0x34004855113f6 0xfa44d78b6d001e 0x149428085931416 0x1cb21f4c99d0b22)) (q (w 0x14963ea87bd0d06 0x164635289470f75 0xe9e29d83a710a9 0x14264cc836f0a11) (w 0x26522c9c4bd061d 0x12f44f784a90b8a 0xa12352c4ed0976 0x54c532477f912a))) (q (q (w 0x27be13d8560935f 0x2df415b81ff0019 0x12f42768a8500ce 0x142a033c2390976) (w 0x1a7e5ab869f1676 0x1fda145c28b0f39 0x202223fc4bd08fe 0xccc426830d020a)) (q (w 0x1e7417187029417 0x1c9a510c98912b6 0x282c18988090962 0x213c31f8333109a) (w 0xb8c03e4a0b9442 0x282c0d4807d8e06 0x5142c987f70f9e 0x1fe425f87470f6e)))) (q (q (q (w 0x282e23f84bb097a 0x1e72510c1a912b5 0x27f43fb85a5170a 0x2882511c593097a) (w 0x1924306833310c2 0xe2440048618352 0x202424a869d0d96 0x1fdc43087ce8713)) (q (w 0x15d41c484bf0e8e 0x16e42c184e909da 0x164c23f8a2311fa 0x1fdc03e84bd1416) (w 0x1dba03ec4bd0b26 0x16e42c5807d0736 0x164c25e847f1446 0xe2627686ac80fb))) (q (q (w 0x1dba0a5c4bd0295 0x1f4114814b05ba 0x63a03ec4bd0b26 0x1684405447f886e) (w 0x3f44bd44959042 0x4dc4da48018de2 0x21865dd87489043 0x26d6048803b0185)) (q (w 0x26d445782170be5 0x22e2154c2810552 0x20444de82a90452 0xaa60ce82810ae2) (w 0x17ce0dc81a310c1 0x1f4415489b58e52 0xed411c85568553 0x10410f80c504b6))))) (q (q (q (q (w 0x1ca418f83230ee6 0x67415487d10be6 0x96e14085710ade 0x42c1308a590335) (w 0x5445da8095167e 0x6e40d887290e92 0x96c1fe880d0fa2 0x96e140819d0026)) (q (w 0x1f440df81a910c1 0x96e12d87050553 0x26da2abc4bf002d 0xec22280c502ee) (w 0xaf415a8217011a 0x15c411487731242 0x674408801707fa 0xaa4382801304b6))) (q (q (w 0x1f42154c7d1136a 0x29d43b944458be6 0x314060804100c2 0x136c096406180da) (w 0xec05580270312 0x26dc0bb89208157 0x2ac05e85f380de 0x2ae075831f0076)) (q (w 0x2ac10b85f302fd 0x1d240d4870501d6 0x1f440ce8811097e 0x4c15484b5063e) (w 0x155c3a440ab87fa 0x20340df81b10e0a 0x2ae3e8825b0156 0x2ae05584450e51)))) (q (q (q (w 0x78c0bf80a90259 0xaa616f888884b7 0x96c18f877305ce 0x11143948013033a) (w 0x136c065845684b7 0x39c12d80a08be7 0x1ca40d48705115e 0x96e3e88749088a)) (q (w 0x4c2065c4af0195 0xc7c25584dd0bb2 0x4c6408817f0302 0x5f402181e30259) (w 0x176431748618956 0x4c44308a890ee6 0x20442f9825b0026 0x1c1445780e7097a))) (q (q (w 0x1f4425f87490352 0x17660ce84450e52 0xfe41b082291289 0x204454489b70ee6) (w 0x4b2317c0e70196 0x12ac0be80430eea 0x17cc00984bd0c5e 0x6a438288af01ce)) (q (w 0x20440ce84450e52 0x18be3e884bf0e92 0x18bc0c084dd0445 0x39c2f9825b0bb2) (w 0x1ca40ce8811115e 0x1c1425e80ab088a 0x1f4425f87490352 0x13745d880608447)))))) (q (q (q (q (q (w 0x2ac0ce81810262 0x1ca403681a90e0a 0x12fc3a48013088a 0x9f45d841318fa2) (w 0x3ac1f9877300c2 0x2044111813101da 0x1ca400980ab033a 0x1d240d48705088a)) (q (w 0x1432030c7d1097e 0x2ec2098c45f1486 0x88e05e80c50122 0x18401d80ab033a) (w 0x6a438280ed07e6 0x1ca43e884bf0e92 0x26da12dc811088a 0xfcc12d806f02f6))) (q (q (w 0x1114394881101da 0x12fc3a481a90e0a 0x8a4286425b8fa2 0xb401787730bb3) (w 0x96c2f9812d1242 0x6a438280610076 0x67440884bf0e92 0x111439487d10026)) (q (w 0x245c49c856280c3 0x9bc04281950c12 0x2d418f818884b7 0x96c3ae8b0307ce) (w 0x3d4016802f004e 0x20441e484e1025a 0x1f40978815033a 0x6a4382803b0156)))) (q (q (q (w 0x85c3e881510e92 0x4c222872900c2 0x26dc0378222805b 0x2ac0ce8811005a) (w 0x1d240d487050076 0x18410b87d102a2 0xb600984450e52 0x5dc09680270179)) (q (w 0x6740168bb309ba 0x1d240d487050076 0x18410b87d102a2 0xb600984450e52) (w 0x139c01580290261 0x5cc1f980bd018a 0xec01680ed02e2 0x5443a481a90e0a))) (q (q (w 0x6744088061042e 0x1ca43e880130156 0xc7c4eb402d888a 0x42c08788af03c6) (w 0x155c0a880950336 0x6fc0d887050e92 0x1114394802d101a 0x67440880130fa2)) (q (w 0x20340e087d0805b 0x1f42030c02d0dc2 0x1b8425f8749035a 0x134a016c061005a) (w 0xb041754061890e 0x14742b840ab8b6a 0x204c2d287a88263 0x18e4166862282e3))))) (q (q (q (q (w 0xd6437085af04da 0xb418682bd0ee6 0x7b20b9c749102a 0xbea0bbca1901ba) (w 0x114425a4217810a 0x156c28c8b9f02e6 0x89c05f4173975a 0x14341e1835f1122)) (q (w 0x2fe14a87730a42 0x22cc03089db0c6d 0x14418683230972 0x2fa111c889005a) (w 0xc1c116824d03ee 0x5cc5d882230612 0x63c410812f0e52 0x213c43286c5116a))) (q (q (w 0x18fc320864700ea 0x1ddc19b890f0dc2 0x130438280fb119e 0x1fdc25e880d002e) (w 0x2224016818b042e 0x92c028879f175a 0x1a6424388b2817f 0x1fdc43c83d7160e)) (q (w 0x2fc3a4802d098a 0x85e40a8173901a 0x175c24789350859 0x93c03d86e1038a) (w 0x1fdc19b863f10ca 0x204410b8017098a 0x2a1c05f87490496 0x21743478307052a)))) (q (q (q (w 0x1445d68309045a 0x1d24010802d0f3e 0x2fc3a484bf017e 0x1ee20c82e88043) (w 0x5cc26a88150792 0x5c26188cf0912 0x8439484bf101a 0xc1c14a885d0d1e)) (q (w 0x1e7c5d68889005a 0x2fc3a4824b00a2 0xf2415e807a8043 0x122458384d5102a) (w 0x233c3fb82230e52 0x203400b84c3098a 0x2fc3a4824b1112 0x191c45a86410d8a))) (q (q (w 0x12fc016830d066a 0x6a0b9c0bf0e92 0x286403d401b817e 0x11bc26a84050792) (w 0x18fc32388c5116a 0x1fdc40b8337102a 0x122400b84c50e0a 0x1ca4467801b101a)) (q (w 0x84097815102ba 0x92c05f874902e6 0x2eb4444802d00a2 0x217433f401b8f3e) (w 0x25fc54787728043 0x2014342407b89da 0x14242a184d509d2 0x2d6c4b3836d0792))))))) (q (q (q (q (q (q (w 0xe1423684051432 0x2fe28c87f7005a 0x2fc0aec07b1025 0x1ca205fc02d0042) (w 0x121c244881b1436 0xfb458341738902 0x5cc05f8815042f 0x130c26288cf0fee)) (q (w 0x6c3ae8889005a 0x2fe3cf8bad00a2 0x20a411b835f03c1 0x92e23d8309150e) (w 0x7fc41483c507cd 0x6c3ae88891022 0x11bc2028a190ee6 0x6c3ae824b025e))) (q (q (w 0x2044444879f175a 0x86016802100a2 0x11bc0c781010819 0x1ca41f083dd026e) (w 0x1b1445a822309aa 0x1904323884f118a 0xc3419a88c30c7e 0x203c23384c70042)) (q (w 0x1d243cf85a3005a 0x1fda010c80d017e 0x8440584c1042e 0x259a010c80d005a) (w 0x10f41e488bf16b6 0xfb401684d309aa 0x22240168021102a 0x6c3ae879f175a)))) (q (q (q (w 0x28345b94021901a 0x26c403a80fb0dc2 0x20440168191031e 0x26b2080c8890e92) (w 0x27c447e8419087a 0xc7c23d4217805a 0x2b2c4088b5b04fe 0x4bc03d82170baa)) (q (w 0xcdc31f884f0202 0xb428c885d0d1e 0x13043fb8481017e 0x203401081731016) (w 0x14400d875d1112 0x57203dc79f175a 0x150c4cf88b3127a 0x1fdc1eb84810ac2))) (q (q (w 0x22240b9880b0982 0x1aa43cf8bad00a2 0x2034010807b102a 0x8600d875d005a) (w 0x151440d89cb0ee5 0x1abc2af807b8a86 0x1444290890310ba 0x122c2de40bf805a)) (q (w 0x23f431585831166 0x2a3c4fe869103a6 0xf4c1e684e903ba 0x203c03d85610a5e) (w 0x1fdc1c285a30fce 0x2fc25d88cf097a 0x84408806702e2 0x222400d875d175a))))) (q (q (q (q (w 0x1b2c34e80510f3e 0x40608f8a7c80f7 0x28642c588bf057a 0x20444d98adf16b6) (w 0xd4449383c082bb 0x1ec0f781ff1052 0x12f43fb83850cd6 0x2fc0ae8815119e)) (q (w 0x1d24408806702e2 0x1d7401084bb097e 0x22243cf8bad0036 0x1914324891700a2) (w 0xd8200dc02d066e 0x5c23240218056 0x6e00d87d080f7 0x1e7c5d684ed1319))) (q (q (w 0x2cf413c40bf9112 0x148413288fd0fa2 0x205407287d082bb 0x12fc56f87f70e92) (w 0x1484408802d097a 0x205413787d081cb 0x994072807b122a 0x6c3ae80bf02ba)) (q (w 0x1ee444879f175a 0x246c0828885042d 0x20343e8826f102a 0x57403d8455084e) (w 0x9943cf8bad005a 0x1d7444485210036 0x3ec4d5407b817e 0x14c404a869d0e92)))) (q (q (q (w 0x205413d85450dc2 0x23f417388b3167a 0x1d41e2802b12a6 0x5c4274822d04c2) (w 0x2a445a088290fa2 0x148403d897f051a 0x2eb4444802d03de 0x1ee00d82650f3e)) (q (w 0x7b205fc9870b71 0xa5415e811f11da 0x1b8449687730b16 0x1f4400d826504f6) (w 0x22243cf8bad00f6 0x107c55440e580a2 0xebc3b98a19117e 0x576408836d12ce))) (q (q (w 0x1ec0ae80e51029 0x144444879f175a 0x1dca00dc01b04ca 0xaf4046407b80f6) (w 0x1ec54783a3052a 0x1444448bad0036 0x11f420a401b8f3e 0xc1c2c0842301ba)) (q (w 0x1572028c295056e 0x11c203dc07d097e 0x82c35040e58912 0x12a428d8ade82bb) (w 0x152c346417391a2 0x74e2d68ad71242 0xa5423d8afb0afd 0x105210bc11f03de)))))) (q (q (q (q (q (w 0x88e210847901ba 0x6a126c31f1579 0x197400d424f8b42 0x9e62d2801a84b7) (w 0xade21f84430cad 0x392166c44709ad 0xabc49540e58276 0x49410a8015048e)) (q (w 0x64c09383370192 0x91e07d890e802b 0x1a0a157c4ed1509 0x5419942fb8346) (w 0x1cac4d38720802b 0x13b411743598e32 0x1f840d187388747 0xb41e9c59d0787))) (q (q (w 0x103628987d487db 0x21d21e6c3cd0c55 0x107e11c825f0432 0x1aea216c1130a29) (w 0x215c4d844438646 0x9c44a7444584f6 0x1d340d4840c88a3 0x4aa026c04d0e12)) (q (w 0x111c36744798b42 0x123e137893c8917 0x19b225ac6eb1055 0x1a4c4154513837e) (w 0xb8c5a143e587ca 0x15ec23a89948a2b 0xf5c59a442b8856 0x105c3ad451b896a)))) (q (q (q (w 0x244a298c7cb0e76 0x27222abc3c90ade 0x2314427813708fe 0x11fc0f388c888ff) (w 0x18fc32086c50b86 0x287a0f3c48d08f2 0x14643a6854308aa 0x79c38e85c3133a)) (q (w 0x1d444c2831d0b06 0x11fc36287590e86 0x12342ce863f0c82 0x1ab407f87b283cf) (w 0x2774276822d0702 0xdc09340ff91ea 0xb8c21e86ff01fa 0x1f6c2a287dd133a))) (q (q (w 0x13e4358860f01fe 0xacc2a185830a2e 0x170412483a5083a 0x12340b581690b86) (w 0x1f5c3e687670fc2 0x5dc4c74037826e 0x2ddc50b806503f2 0xdc18683170f66)) (q (w 0x11fc2fa85fd0d86 0x1f843cc87d90e86 0x16940b281e712c6 0x119c2ce85a108f2) (w 0xb8416e840a806f 0x16943f087990fb2 0x119c07fc59d08f2 0x5a642786bc82cb))))) (q (q (q (q (w 0x1520b5c0610f45 0x11b423785450cbe 0x10fc21782b10c2a 0x134c58383dd07c2) (w 0x19fc34786cb09aa 0x1e943cd859d0b42 0xefa02ac4870b4a 0xa341f5417787b6)) (q (w 0x2e2c1e041e7951e 0x1a7434d860d0cd2 0x19c3d48385119a 0x1e9c23c84bd0f3a) (w 0x24ec12541f98b4a 0x22f4343879d0d8a 0x2e2c2198969025e 0x15430681930322))) (q (q (w 0x11e40fc87a3090e 0x16943d3859d0f5e 0x286408088be83f3 0x9fc53882350b16) (w 0x7e43d586891596 0x79c27484ed0f52 0x1ebc2dd846708f2 0x4062d287a70b3a)) (q (w 0x9944b982e5048d 0x16ec23385191596 0x1e9c2ce87af0e7e 0x7e62d2847909da) (w 0x2334123c07d0f45 0x9bc42e869d00aa 0x13b43d481f90f56 0x7e62d2847909d2)))) (q (q (q (w 0x7e4547898d0815 0x11e423381010eba 0x1e9c2ce87af0e7e 0xfbc3ce41018b4a) (w 0x7e63ae8957010a 0x7e40ff827f15f1 0xc3444c41f98a42 0x1e74324835f066a)) (q (w 0x1b645aa80790d3a 0x1ea4132827d045a 0x20a4274826104c6 0x11e40f381ff083e) (w 0x7e43d580750f4e 0x16942dd859d0f5e 0x50c081818e83cf 0xc6c30981e903b2))) (q (q (w 0x18a430683350632 0x15412341038c92 0x11e456a87a90206 0x9bc3d2875f0f36) (w 0x30a0a1c5a50f56 0x123c3d183c9039a 0x1e6c08186af00aa 0x9bc2d287a50ebe)) (q (w 0x2ea41d9861c80ab 0x13ac0a980d3069e 0x7842c084231182 0x260c4fd822d047a) (w 0x1540b884ed0a7a 0x7dc10c8205043a 0x204137879d0286 0x79c3ae8957010a)))))))) (q (q (q (q (q (q (q (w 0x84429081f90f56 0x1ebc23c85bb08ce 0x1d42d287a70b3a 0x2a3c276813e80ab) (w 0xcdc34a8b548103 0x292445f82650f56 0x47c1828a7d045a 0x13b43d480811132)) (q (w 0xa545478a1909d2 0x15453882350b16 0x1ebc38f810100ea 0x119c2ce85a50e7e) (w 0x213c4ad405588f2 0x248438a863f025e 0xb6c13283370eb2 0x8241308b8507ce))) (q (q (w 0xb8444d408189f6 0x1ab42118501112a 0x167404041018536 0x40e27684788103) (w 0x4fe10182bd1171 0xaf44cb82df0815 0x1a8c4a6813f1296 0x4fe23c829b011a)) (q (w 0x3d419988530eb1 0x102a0a1c94b170a 0x4bc0a18203057a 0x40c046830d027e) (w 0xa6c2ce80750102 0x2502040c4fb08f2 0x16745c28739041a 0x23623c85bb0202)))) (q (q (q (w 0x25041328b030481 0x243c0328b7709da 0x3d418687590e72 0x2344a58143170a) (w 0x404040859d025e 0x1d62046c4790b76 0x2e1407a8333114e 0x248445c41039296)) (q (w 0xc34081813f8436 0x2040468a17129a 0x11e402a810109f6 0xdc2dd84670b3a) (w 0x15d416c405582ca 0x16745c287c88103 0x23602a85a50f2e 0x1d92080c3b91415))) (q (q (w 0x912081c97d05ba 0x1f14452875d04de 0x1e5c2ce87c90206 0x28943b841438b4a) (w 0x229408087bd0286 0x16743e485a50f2e 0x262c17186fc8203 0x1f243a087970f6e)) (q (w 0x1f14452875d0202 0x1e5c2ce87c90206 0x14843b241018b4a 0x1f2404689910202) (w 0x11e42d280550f2e 0x1c5202ac1650b3a 0xbc4a5408d8b3a 0xa4312402f8062))))) (q (q (q (q (w 0x4fc5b686168203 0xaf410d829b129a 0x40e14d82d9142e 0x2b7a0a1c85f1441) (w 0x13fc45c40f981f2 0x1634207857e82cb 0x1d0c0d086dc83b3 0x19320d0c86f0e46)) (q (w 0x67c40141e7868e 0x3de0e280f6833f 0xd32065c1cd0195 0x1fb424e41c589f6) (w 0x7de02f88d483d3 0x1b220fcc09713ad 0x9b403b4205890e 0xdb4564896680ef))) (q (q (w 0x8761908b6c8423 0x173a0b0c1610615 0x9945a8421d843a 0x1ad421a89c2846b) (w 0x1e455f423d8c0a 0x46416c424580d6 0x3c32d80090cc2 0x11345a6800c8233)) (q (w 0x92643e875a848f 0x1c1a125c44712ed 0x13542238397090e 0x84c3de426d89ae) (w 0x21c10d80808427 0xac62ed86608103 0x15aa159c55910a9 0x15341d3856f05ea)))) (q (q (q (w 0x18ec18442f58756 0x3442854309950a 0x89454840d18a3a 0x5143db430b9506) (w 0xbc218cc7470ff2 0x2d7a18dc8e1002e 0x19c40c8434d828a 0x18c1cc43979726)) (q (w 0x1c005809e80c7 0x1c7a1d2c0f10733 0x210c41243a7826e 0xee641687e08767) (w 0xef217ac2f5137d 0x7f21dec52f1482 0x8942b543e184fa 0x4bc08143eb8ade))) (q (q (w 0x2d0458543ef81ea 0x162c2c7884a881f 0xaf408f8162883b 0x1f2a08fc2950582) (w 0x107e4868721063a 0x1502226c58f1641 0x2bb20b2c53b02ca 0x13d426841d183a2)) (q (w 0x6d4372447f89a6 0x56e0ad872d0faa 0x10a20dac41f0f65 0x12760b2848f8b16) (w 0x134c26b83d10bdd 0x13ae345871287a3 0xbde38c831305ed 0x196032824116ed)))))) (q (q (q (q (q (w 0x2c3a27ac27d157d 0x22640a9800b034a 0x2c040d2c0071116 0x239a27cc4f50c62) (w 0x124644584911622 0x192a27cc1ef09f1 0x1244496861f034a 0x69624881a489ff)) (q (w 0x13d41478295161d 0x2e14473428f89fe 0x11ec0ab8a6511ba 0x1d440d2828f11a6) (w 0x2c14445849109f2 0x1c644458962834b 0xf34572428f8e86 0x77421a84070d22))) (q (q (w 0x1d2c1c288cd08da 0x2314366828f0942 0x1b2c36186490cc6 0x16e43ad858313a6) (w 0xd8c171851f11fa 0x12042b9874f0e8a 0xa6c2a4428f9702 0x19643a08405025e)) (q (w 0x151418e86c70bd6 0x1d2c3ad8719070a 0x1d4424d88d10956 0xa3a1e6c7430902) (w 0x1f45c083cd08b6 0x1d543a488dd11ce 0x1b641a587a8851f 0x1d2a1a5c7ab0e3e)))) (q (q (q (w 0x12520a1c7d30286 0xd43ca43cd9426 0x273c05381770a22 0xf6c48b85f10cce) (w 0xf342f3403584f6 0x12ec40f88d109b6 0x9ee15f812c814f 0x1d5c11689230a7d)) (q (w 0x18d417c82890702 0xbdc23884050812 0x1d0c522813b0626 0x18cc24087190e82) (w 0x41c0ca4289918a 0x2e641c3838306c6 0x1c841ac88d110ee 0x1cbc38d87310e4e))) (q (q (w 0x120425d84bd097e 0x4c462884f0962 0x1a9447d87de820f 0x1f3c09b89290fb6) (w 0x120425e87230fa2 0x1c7a17bc0a70962 0x1694165835985c6 0x88400743638962)) (q (w 0x3d4061827b0bca 0x68c54a818f00ea 0x7141b1800f826e 0x137425484b108f2) (w 0x213c05384db09be 0x1ca21c1c8c505ee 0xbdc1c18811001e 0x137c26e84a90962))))) (q (q (q (q (w 0x231442780a709b6 0xa3c24f88e6801f 0x1d2423c82f7897e 0x942007c4bf001e) (w 0x1dd40b143838442 0xf3625f8b04870f 0x12b4258805900e5 0x24840c686b880b3)) (q (w 0x4bc09b8b990e42 0x35c155418d8442 0x10242bf873681af 0x14fc23785c5080a) (w 0xe14302873311f2 0x120451981950702 0x101e13d84d88557 0x2ec439082570555))) (q (q (w 0xad446d854b060e 0x1ccc26c82db0b5a 0x65430288f9163a 0xc3420380f5004e) (w 0x1ca439387230662 0x88413280750902 0xb6c444418d831a 0x68c19b42ab85ca)) (q (w 0x6341558ac10663 0x16406282650442 0x137c26e84b1097a 0x18fc05384bf09b6) (w 0x3e1a383cd001e 0x342f282db0241 0x88403980050016 0x12fc00780bd0186)))) (q (q (q (w 0x137425684a90962 0x3e1a384db09be 0x204202cc57f08f1 0x71441a80738b42) (w 0x3e007818d91a2 0xa1e0f88553050d 0xaae427863f0661 0x16940e382e30db1)) (q (w 0x99409180790dc2 0x12fc05384b10342 0x1f7a198c07d001e 0x101e4ac85a10d4a) (w 0xcc43e886dd00f2 0x3c25881a100fa 0xcc624084bf014e 0x1f3c03c89f312b1))) (q (q (w 0x137424084bd0dba 0x234425884bf0342 0x3d4155818e8813 0x1d7413f8a0304f6) (w 0xcc420481231562 0x136c26f84bd026e 0x12c425f81a1014e 0x1374007828704ca)) (q (w 0xe0c07a827a8247 0x12ec427810712f6 0x68405384db09be 0x1e426e8287097e) (w 0x12f4393800f0da2 0x48c391888f0962 0x99425884bf0342 0x18fc5514107801e))))))) (q (q (q (q (q (q (w 0x1d0c38c87410512 0x88415a8abe8247 0xaae1108b7b070e 0x9ec2f288b91525) (w 0x48c1108b7b0556 0xa1c08387490da6 0x12ec25e84bf04ca 0x137c26e84a90962)) (q (w 0x41e00780a709b6 0x9ec15c8911060d 0x86c32d4123825a 0x238c15f828784c2) (w 0x8b429f89588557 0x1f41388451066e 0x68426e84810ade 0x12fc25e8ab10962))) (q (q (w 0xae42e280588573 0x182442786270c7e 0x12ec25e8ab1072e 0x4c25884bf0342) (w 0x1d7419382aa8573 0x34c00583a90572 0x12ec25e82bf01e6 0x34e05384a90962)) (q (w 0x1c7c3cc86830f2d 0xcba079c2d50b4a 0x10d40bb42ab8eee 0x10243d987dd0cee) (w 0xaac3ec86dd0f9e 0x3cc130875d1562 0x182442786670c7e 0x34c09680f5128e)))) (q (q (q (w 0x120425e801301ae 0x29c26d84df0952 0x12c425f800f0342 0x1f3a069c3cd020e) (w 0x68424087d1080e 0x12f43ae8ab10962 0x8a412840d7897e 0x1e4c373857103a6)) (q (w 0x1d740d0833705de 0x11e4081871e81e7 0x1ca407a8109025e 0x213c54a81930322) (w 0x2ac406b80f30c7e 0x137425d84bd0eba 0x35e25884bf0342 0x3ce25883630e51))) (q (q (w 0x3d413d82450edd 0x3cc09b8a95031e 0x86c0d084bd109e 0x137c26d80d704c2) (w 0xf3406984bf0962 0x3ce053800f020e 0x238c0918b63027d 0xaf41998ac08247)) (q (w 0x3cc31f8123061a 0x98412f821b046e 0x41c1e680d301ae 0x136c26f84a90976) (w 0x12fc00781a1014e 0x241c00640d38962 0x27c16d82e305be 0xe642f280270242))))) (q (q (q (q (w 0x12c425e800f01a6 0x12fc26d84df0952 0x1d0414488de801f 0x11ba04fc7190e86) (w 0x213c4628591086e 0x2e6400984810976 0xb2a069c4b1097e 0x12c4069863f0d06)) (q (w 0xd445187c481a7 0x26c403c86090a46 0x7cc5d782ea806b 0x4dc5cc872081af) (w 0xdf447e888881e7 0x136c11380d711a2 0x35e007801308f2 0x4c23c81c511a1))) (q (q (w 0x27c0698880820f 0x12f425880130342 0xd436d40d3897e 0x3cc06987b70f66) (w 0xdf402181a1013e 0x35c1718107068e 0x12c424084bb097a 0x12fc26d84dd0952)) (q (w 0xd6009800f014e 0x942053c1ed04a1 0xd40c68347008e 0x12fc25d84b1001e) (w 0xb04111805881a7 0xb6c149801b060e 0x12ec05380d30642 0xd1c25f80350962)))) (q (q (q (w 0x3c0c6803f008e 0xc8415a8162807f 0x12ec01f800b04a2 0xd1c25f80350962) (w 0x3e007818d008e 0xd65c880f30f75 0x1dca01fc4790025 0xb8400d404788f2)) (q (w 0x11e0238479045e 0x284c17840a785ee 0x71400788d109b6 0x167417640d3808e) (w 0x1d7406bcab10d56 0x23945cb884081e7 0x4c2ce85e70aee 0x48625d807d020f))) (q (q (w 0x99413f828301e5 0x120425e812101f2 0x3c44584ad0952 0x4c0698047038a) (w 0x12fc25880a7006a 0x161c4aa40a78976 0x105406c894a81e7 0x48644482850406)) (q (w 0x3cc05384a90976 0x48e26d804701a6 0x1941c381fb05b1 0x48c2e488890536) (w 0x12c425d84bf014e 0x136c02380d301e6 0x29c3528046814f 0x11c3d6825a808f)))))) (q (q (q (q (q (w 0x29c2c78216814f 0x34e02381f30642 0x120404f8107061d 0x1c1a04fc0131116) (w 0x4c445809f0286 0x27c01a88e6813f 0x12cc24f817304ca 0x12c400784bf097a)) (q (w 0x12ec02380d303e6 0x29c3528047057a 0x1ce417d87c8801f 0xc343e381050b3a) (w 0x213c31f800f0666 0x12ec01a801312b6 0x4c2d084bf1116 0x27e2d08012808f))) (q (q (w 0x414053c2bd0c41 0x167445887e10b56 0x11c04f87df01a7 0x11e009800f11ae) (w 0x27e08282e1014d 0x16742d287150df6 0x11c23c801311ae 0x26da023c013001e)) (q (w 0x48e0d0810787e6 0x235c472868301a5 0x18fc1658013001e 0x12ec0828397109e) (w 0xf4c01f800f177e 0x3c5df81050026 0x9f4060413f807e 0xebc1da81c7039e)))) (q (q (q (w 0x2143ae8079020a 0x174409f807500fa 0x11c01f800f177e 0x50c08381c68287) (w 0x1f403c810511ae 0x2efc2e7858d027e 0x102c023803f001e 0x12ec5df85cf0b1e)) (q (w 0x4fe01f800f11ae 0x35a0a1c27f01f1 0x1d7407c810704ca 0x15442c681230286) (w 0x17442e781050a96 0x235c25e81ef064e 0x12ec01a8013001e 0x4fc01f8047097e))) (q (q (w 0x35e1fe89b6808f 0x235c205858f1631 0x11c01f84bb001e 0x237404f88e6808f) (w 0x235c02380f991a6 0xfaa023c4bf001e 0x1174079412387e2 0x60a09fc00f11ae)) (q (w 0x15b419285cf058e 0x1b8c03a81cd1142 0x28744bd81930eba 0x5143d087d30352) (w 0x12ec25e812f0632 0x11c25f8013001e 0xc9416085ce8287 0x22843ae41639582))))) (q (q (q (q (w 0x1d43cc85b70dba 0x12fc46b80f882e7 0x5cc0b140f9801e 0x50c51081951382) (w 0x12fc00984bd01fa 0x50e07c800f008e 0x14bc17684e90615 0x210412183850a66)) (q (w 0x80c040836b132e 0x222418785e70816 0x17442e781050a86 0x4c2ce844d11ae) (w 0x213c34b863f09e6 0x12f40a181a90c0a 0x11c06980f9097e 0x3c46b8013007e))) (q (q (w 0xb8431040f98976 0x167407c86fb0e2a 0x3c226801311ae 0x4fa07cc047007e) (w 0x50e007899f0a9e 0x3e600985a501f1 0x16943cb809f08f1 0x3e4009800f11ae)) (q (w 0x41a04fc0f911ca 0x235c0c48b3900de 0x11c04f81cb001e 0x102c154809e81f3) (w 0x864010850c820f 0xed405e80c5044a 0x1112010c343075e 0x12ec0834163835a)))) (q (q (q (w 0x1b62083c00f11ae 0x11e20b9c799035a 0x3e2083c013020e 0xc9407585cf0b2a) (w 0x11e023809f001e 0xfc07cc0f30c41 0x27c023810708be 0xc1201fc00f11ae)) (q (w 0x94415888b909de 0x96a023c2f311ae 0x235c07c809f85c2 0x3c01f8a01008e) (w 0x233a07cc4bf0976 0x8446e85a50696 0x1f423c813f0286 0x172c4ef89bb0036))) (q (q (w 0x12f42da82e1044e 0x12fc01f800f0976 0x280402380f909c6 0xfc00784bb097e) (w 0x222c06b81a08043 0x3e6010822e81af 0x2522069c0d30fa1 0xa6c09b886d01ea)) (q (w 0x239c16588890bce 0x8446b80d701a6 0x11c191830d01f2 0xfc25d800f0642) (w 0x154409140d7897e 0x11c46b80d70692 0x12ec007803f0642 0x5a431f40d7897e))))))))) (q (q (q (q (q (q (q (q (w 0x68c1998081026e 0x239c16588890bce 0xbe01783608103 0x642083c2030bb1) (w 0x21ec084816f074e 0x202091c0850036 0xc8c18680f90042 0xfc25d8321008e)) (q (w 0x34c00785cb097e 0x4fe00780f911ae 0xd2409f85c70241 0xc8402380f90042) (w 0x12fc01f84bb001e 0x213c0918b808243 0x1d72091c3330c7e 0x14b446b812300ce))) (q (q (w 0x4842aa838900fa 0x12ec00780d70b8e 0x3e41868323097e 0x8e456c4123807e) (w 0x1d540d18734827f 0x5a62df85608287 0x5a4137813f0eb9 0x6844db83c90286)) (q (w 0x150c2aa81231116 0x11c191830d11ae 0xfc25d800f0642 0x35e09080d7097e) (w 0x8406b80810b95 0x11c191830d01f2 0xfc25d800f0642 0x3c46b80d3097e)))) (q (q (q (w 0xe1c436408181f2 0x12ec44480d38536 0x8444440d7897e 0xa6c4d78a168243) (w 0x8429b80d70242 0x3e42e7858f008e 0x174425f84bb007e 0xc22010c00f0102)) (q (w 0x12f401083050aea 0x2042e7803f0976 0x27ba010c0f9001e 0x88458140d787b6) (w 0x21b403280d3126e 0x11c01081210536 0x3e404085cf0b1e 0xfc00784bb097e))) (q (q (w 0x1d6422586f2801f 0xfe1608b188043 0x1f8418981351091 0x63c07a87390f92) (w 0x11e39c87c9026a 0x11c3d789890025 0x11e39c87c9026a 0x206400b819f0e29)) (q (w 0x1d740428807097a 0x1ce43e48417008e 0xdb41d78966808f 0x3cc5d780a68103) (w 0x35447040a7820a 0x21c5ab40d3853a 0x6e437f4087841a 0xada07cc6f10e12))))) (q (q (q (q (w 0x27344df41218d82 0x5cc39f41238a96 0x29ec508834e827f 0x5a60fe88908287) (w 0x1b407882c30309 0x514239416f8016 0xaf41a485de82e7 0x10542108425023e)) (q (w 0x2b0c25e84c507ce 0x81c04e829b050a 0x47c16083e6823f 0x1c3a08fc207013a) (w 0x63640987531442 0x141a1837706b9 0xb8416e8008832b 0xbc20d0c4bd0a2a))) (q (q (w 0x141af81070ca2 0x6840e2c4bd002e 0x13f408f81f48397 0x1c0e58a371336) (w 0x2b4c117411f8982 0x47c106835f0397 0x1d6208fc99b170a 0x7120e7c7150352)) (q (w 0x716106835f0396 0x23cc51b81950a55 0x714103807f1142 0x68408f80930982) (w 0x2e405a817e80ff 0x37406c81028127 0x2d614d895d14ca 0x2e6553820b0a8d)))) (q (q (q (w 0x36643c88b7168d 0x29ba08fc2c904f1 0x6560f181f9046e 0x2ab20e2c3af13b9) (w 0x22e20e5c65b16da 0x7ee16c8221056a 0x29920fec447118d 0x9540fd42078522)) (q (w 0x47e08f87ae83f7 0x14f2112c32316ed 0x82450242458472 0x9be0d3897a84a3) (w 0x9e6121892105e1 0x215213dc54304d5 0x2662144c5650ad2 0x78a144c28916d2))) (q (q (w 0x66c1448243063e 0x7fc37b8b89029a 0xfd426284c3125a 0x23cc1fd88971232) (w 0x3e45da8281012a 0x186c3848527033a 0x30c012822a8487 0xa0447982430ae2)) (q (w 0x149c30d8095033a 0x4540bc422b8e12 0x1bdc0a6819b0487 0x304012806d0513) (w 0x67407c82610186 0x149c30d80950e0a 0xc9445d42a98e12 0x534074817f0302)))))) (q (q (q (q (q (w 0x66c4858aaa81d3 0x225c07486f7029e 0x25426180af004a 0x9612a827d1712) (w 0x1c140ce828901f1 0x186c3848527012a 0x9405e806d0416 0x186c04a819d01f2)) (q (w 0x9615487090a4e 0x1c340cc81fb02f1 0x9413182a90e0a 0x1c24293861b012a) (w 0x66c1bc8178815f 0x1c140ce8005015e 0x1c24293861b012a 0x2f6569812a815f))) (q (q (w 0x782074c1790e09 0x232144c14f029a 0x45415e805d1342 0xa240cd80e906f2) (w 0x2e240128263015e 0x67407c82a904fa 0x149c30d80950e0a 0x2bbc25b40258e12)) (q (w 0x61407782c7075a 0x130c1ab82bd0126 0x12c5c4820900da 0x1bdc08e806d1142) (w 0x674012822b01f2 0x149c0cc861b012a 0x90c382404b8e12 0x12e38485270096)))) (q (q (q (w 0x66c0a7814d0ded 0x25407c819d0096 0x12e38485270c36 0x168c1ff81c50255) (w 0x7ec01986fb06de 0x98c1308a81016e 0x1459380950e1a 0x54410584c50986)) (q (w 0x2540ce80f90336 0x1c24293822b0c36 0x5e2012c04b004a 0x12c012805d822e) (w 0x9638485270e0a 0x1c24293805d0e09 0xb6417084ea8097 0x16742d287150df6))) (q (q (w 0x12e02587050b42 0x1c14025820d02f1 0xe2c4c884108097 0x11e4262870d09da) (w 0x169437d859d0e2a 0x1c2429387050096 0x24e243884480bb 0xc34497827b0b99)) (q (w 0xe1458e8a3d0cf6 0x113420840af8462 0x161c17080af0902 0x84c11880930e2e) (w 0x9437c80f90e1a 0x1bec2ce871508f2 0x1c3c1c287050b4a 0x2274262870300ba))))) (q (q (q (q (w 0x24e38485270986 0xb84308800d1261 0x1bec02e809302a2 0x11e42ce85a50e2a) (w 0x9438280f90e1a 0x17638485270096 0x5e430882e10821 0x1c1404687050e1a)) (q (w 0x149c38280f908f2 0x11e438240938e12 0x120c242887e815f 0xe0424e808c816f) (w 0x167428c871481d3 0x11b4462868508fe 0x218c1078b7f01d2 0x1c1448f870f09da))) (q (q (w 0x10d41a886f90e06 0x8cc34881dd016e 0x1bd41a98355003e 0x1c0c382870b0e02) (w 0x7e2b98149028e 0x104205bc8f709a1 0x1bec4d189670506 0x1c442ce85a50e2a)) (q (w 0x11a405b83c90a26 0x2274386840508d6 0x131438187050986 0x9d421d40b78a4e) (w 0x19e433386730782 0x2aaa074c46d0cf6 0x224532819b05ae 0x4f42768aa50016)))) (q (q (q (w 0x1c0c1c083850e1e 0x1c5417086fa8113 0x11342ce85a50822 0x3a424084870e2e) (w 0x1c14386801f016e 0x4bc05780890e06 0x149c26184c5113a 0x10bc236401f833a)) (q (w 0xeea05bc66511f2 0x133c26680b70862 0x84c0578089003e 0x3e402e812f0126) (w 0x1c1444e819d0c36 0x12c01284c50e06 0x7e38485270986 0x1e43ce40258dfe))) (q (q (w 0x1e4403404b8db2 0x14040e4405d8dda 0x24e20e812a8113 0x2222057c9250a15) (w 0x2de06a80db11c2 0x57432981f71111 0x36e0e787e081ab 0x264074c90b1111)) (q (w 0x574518865281df 0x8ba077c0ef0b3e 0x3be07780f9929a 0x2de07780b701a9) (w 0x194a06ac05f01d1 0x8bc069c0d30202 0x35644480d51216 0x35606a80f91111))))))) (q (q (q (q (q (q (w 0x45447040e98472 0x25c04d86530532 0x250c38a4097823e 0x3d408480fd0f5e) (w 0x18fc279409b9072 0x11e4443884f142e 0x20641dc809b0326 0x1d643f0815f0976)) (q (w 0x194a04dc075012e 0x782045c0910116 0x35444382370202 0x26c077c819045e) (w 0x28c1cc80ee8137 0xc7c18140ef812e 0x9f45ae83c30526 0x22c04b875904ae))) (q (q (w 0x4b4086888881f3 0x12ac0c2410981ce 0x10402180a9049a 0x39c06584570212) (w 0x1f841e181cf02a6 0x22c04b87591072 0x25c1dc80f9033a 0x2062021c0ef0dda)) (q (w 0x19a40c983c10872 0x2d8434e869b0c1a 0x8b412c8ad109d2 0x1bb4048804301aa) (w 0x26c411838501de 0x3a44208075100e 0x9e2021c0970eb2 0x9440698107021a)))) (q (q (q (w 0x2dc11780e91112 0x10c04c809d0ca6 0xd62021c043078a 0x68c165802d0b4a) (w 0x72a045c88b160a 0xfb44734091917e 0x25c17188b0812f 0x2b02045c88b0116)) (q (w 0x1664458409784fa 0x1c9c01b87f68137 0x1b8204ec8090ff2 0x1e440a875d1202) (w 0x180432c8075010a 0xc74246801b1026 0x22e2054c137006e 0x1d74170890b05ba))) (q (q (w 0x2a5205bc075010a 0xecc40d80b7047a 0x2a441d88b311b2 0x2a600784bb026e) (w 0x6441cb83ef0325 0x2dc4b1863f109e 0x207c46785e7104a 0x3c04e809b0152)) (q (w 0x2a604584bd0976 0x2dc44184350d69 0x1541c2871f01c2 0x1cac39d87330b4a) (w 0x2a439882cb0e52 0x12ec25e808b013a 0xdc3ad40a9801e 0x34e38c87490e96))))) (q (q (q (q (w 0x3c25d808b0152 0x12ec04580d28153 0x2dc02340d3801e 0x2742ce87810322) (w 0x4c25e8b4d0116 0xd4007809b083e 0x12ec05484ed016a 0x159c12f403581a6)) (q (w 0x8ec44f887110aa 0x26540f683450692 0x2d3412382bb052e 0x4f428381ff09da) (w 0x2d3406f82b2813b 0x147420540d389da 0x1c7a028c4ed00a2 0x169445988cf006e))) (q (q (w 0x12ec00780350036 0x25c44640358116 0x2b0430f8168806f 0x62c14a8037111a) (w 0x103201bc1b10992 0x13240d88037002e 0x940df809a806f 0x25e26480170117)) (q (w 0x1da436e83e10821 0x940fc81bf037a 0x13245a184c9009a 0x5441b38890804b) (w 0x76c3ec815b03f2 0x9426480a30382 0x28e0ce8295053e 0x43c0cd830110d1)))) (q (q (q (w 0xcac0f140d5833a 0x20c4102883281bf 0xc3441d881f0ffe 0x22640fc823709ee) (w 0x130c26282951122 0x1b9c0fc801081c3 0x23c0cd80df01c2 0x9405181db01aa)) (q (w 0x67414a8097053e 0x440d2888c8023 0x462648037012e 0x22340d281b10135) (w 0x283451840258992 0xde26288eb02b2 0x76c0f2820b07cd 0x130c0fc803714ca))) (q (q (w 0x4447584c9004a 0x25c264808b05ca 0x96264808a8023 0x8143d582810421) (w 0x1b6418a84c50f3a 0x22cc3cb896f078e 0xb42d2801102e2 0x25c04d81c10362)) (q (w 0x4601282e30992 0x96a012c27d1405 0x4fc19b403785c6 0x19ac32485a51162) (w 0x1d745588271077e 0x14341a8802b04c2 0x1f400d84bf097a 0x12ec20580368117)))))) (q (q (q (q (q (w 0xb9c17284e1175e 0x23e4aa840a806f 0x13845d784bb0b12 0x25e2708baf07e6) (w 0x13845d784bb011d 0x1c400580f0811f 0x16e06783b100b6 0x16cc205821b15a9)) (q (w 0x13845d784bb011e 0x9841d2818080e3 0x12f425f824105fe 0x23e26e84e500b6) (w 0x22c0f581531261 0x86c1e4808f15b2 0x8841148acb006a 0x22e1d884bf001e))) (q (q (w 0x22c00581551349 0xd427284dd0762 0x2584201408b897e 0xb8456585890116) (w 0x8a410d822112aa 0x13845d784bd0816 0x12ec0388097006e 0x1e447f4071801e)) (q (w 0x162402d408b84de 0x102c4aa80350652 0x12ec25f809700e2 0x2ebc27284dd001e) (w 0x207202dc03709c2 0x4641744071897a 0x2ebc02d809f097e 0x79202dc03709c2)))) (q (q (q (w 0x2b405880dd0066 0x60c282850300da 0xd42be857f0312 0x11e427284dd097e) (w 0x6c15e82bf056a 0x12fc01b82dd0236 0x138402d82c10b72 0x62401a84788067)) (q (w 0x137425e84030762 0x6c15e82bf09ca 0x16e41bb84bf05ba 0xcc270805b0582) (w 0x138402d82c1133a 0x1b3a01bc8890067 0x1bca02dc6d30352 0x16e02d81bb035a))) (q (q (w 0x23e25f803311cd 0x179a04bc8511361 0x4c07f8097028a 0x25c0d68880812f) (w 0x12416c40978026 0x71a024c2df025a 0xcc04788d9012e 0xcc18784bb001e)) (q (w 0x25e01988e5097a 0x253204fc0330b25 0x4340f289410d7e 0xfc407680490226) (w 0x139427084dd07ee 0x13ec14d84bf006a 0xdc04b84bb016a 0x27b457e82848093))))) (q (q (q (q (w 0x3c0818a17021a 0x54c57e877e8147 0xd40248b330146 0xcc00784bd097e) (w 0xcc1178037012e 0x22c1f7896c8093 0x13b43828813070a 0x8bc46c80b500aa)) (q (w 0x16c04b81c705e6 0xcc01b809f0546 0x12fc25d800f0792 0xcc25d85e70092) (w 0x12601984bf11ce 0x6a045c4bf11cd 0x14aa04bc013016a 0xcc25e85090736))) (q (q (w 0x27e02483f907fa 0x2422051c0330746 0x41c1de8b2d00f6 0x204c01783850a8a) (w 0x4c00d880b102a 0xff403e84e907f2 0x12ec1e480330092 0x27c05181f5097a)) (q (w 0x24dc18f8b6c80f7 0x41c596850d041a 0x12f425f802f006a 0x1241fc83fd0066) (w 0x2b92017c09f03ea 0x19a433e8473086a 0xe14472869b028a 0xdc0178873119a)))) (q (q (q (w 0xff403e808f09d2 0x28c1e480330092 0xcc2f3807b013e 0x1241fe85ed0976) (w 0x3c01988d90066 0xce18a82f8805f 0x4aa01bc4ed091d 0xa5c09540498522)) (q (w 0x23e2c5812a80f7 0x4aa04fc58f0255 0x13b409540a38afe 0x2c62c3812a815b) (w 0x4aa067c58d0255 0x162409540d58536 0x38614e812a81bf 0x4aa073c95d0255))) (q (q (w 0x268c09540e99296 0x3c64d4812a81df 0x4aa07cc9b30255 0x108c09540ff90c6) (w 0x456251812a820f 0x4aa08bc9dd0255 0x291c0954119932a 0x4762b989f88237)) (q (w 0x4aa08fc4290255 0x2b140954137951a 0x5265b5812a828f 0x4aa0a6c7c10255) (w 0xa14095414f96ee 0x56e50c812a82ab 0x4aa0aeca9b0255 0x414095415f941e)))))))) (q (q (q (q (q (w 0x4a6094812a820b 0x4aa0b4c9910255 0xbf4095418194ca 0x62652d812a830b) (w 0x8ba0ccc97f0255 0xe2c09541a58ae6 0x6ee208812a835b 0x4aa09cc1390255)) (q (w 0x24dc09541bd9132 0x20e041812a838b 0x4aa0e4c94d0255 0x226c09541db8816) (w 0x78e47e812a83bb 0x4aa0f5c95f0255 0x19c09541ed855e 0x7d656a812a80cf))) (q (q (w 0x4aa0fbc6550255 0x285c09541fb842e 0x846215812a840b 0x4aa081c1030255) (w 0x40409541d983b2 0x84e475812a8203 0x4aa10bc28f0255 0x194095422b889a)) (q (w 0x3ce079812a80cb 0x4aa112c2250255 0x50c0954207840e 0x29e053812a8287) (w 0x4aa05ac0b50255 0x4f4095422f96a6 0x246048812a827b 0x4aa054c0a90255)))) (q (q (q (w 0x34c095409d813a 0x146028812a81a7 0x4aa01ac0350255 0x25c09540118022) (w 0xde01b812a812f 0x17442e785511691 0x6fc00f412b83e6 0x1eac129879c803f)) (q (w 0x25413042338f52 0x25aa0ffc1ff04fa 0x1cfa11cc893088e 0x1e8c0d1823b897e) (w 0x68e38f87990372 0x15e076817b00ad 0x28bc05182c514e1 0x65456d817f0b42))) (q (q (w 0x1d844ba80f700da 0x130c0ce87a714a2 0x1b6404a810b0036 0x1e644b787a30382) (w 0x3b60d180eb002e 0x2ac15a8a7d00b1 0x3b401d810f025a 0x6c261819d01d6)) (q (w 0x70436c80950216 0x5c3cc896f0f46 0x94143403b8346 0x1b6404a87a70076) (w 0x1e644b787a30382 0x24643b04025802e 0x1041f0893304fa 0x1b6404a810b004a))))) (q (q (q (q (w 0x5c3cc81c112de 0x960d1819d0f46 0xee02082210185 0x115c3b082e70211) (w 0x884062806f00da 0x68c012802f0082 0x4b202cc7a7033a 0x15e037845700ae)) (q (w 0xa402b82a50189 0xec02c80270056 0x68c0ce87a70082 0x12fc09f8025005e) (w 0x1b545384025804a 0x6a411d4025804a 0xee01286fb0f32 0x1bec01d8a770f45))) (q (q (w 0x5f40de4025804a 0x1140cc80c5161a 0x12ac49685fb017e 0x1e9c01781cd09ce) (w 0x147c44485b9011e 0x73427384ab1112 0x2fa01dc7a7005e 0x9f453882e50a3e)) (q (w 0x1e9c27384ab0076 0xee444802f039a 0x1a7432489ff00a9 0xdc27487a9119a) (w 0x1e6453881dd0f56 0x1e9c132827d0502 0x1063d0801b004a 0x24b4022c9531051)))) (q (q (q (w 0x115403780410046 0xec22f845b08ba 0xbc25f81cd0f4e 0x1ec425d84bd0f3a) (w 0xeda01dc889001e 0x304098814d00c6 0x136c03780231516 0x73422f845b08ba)) (q (w 0x12ec01784bd001e 0x18fc43c87988047 0x17ec37d8893109e 0x6c28f85b9011e) (w 0x139c25581e70f56 0x1e7401d87890046 0x9425f873f097a 0x22243d3802f039a))) (q (q (w 0x1ea400080548047 0x147c05780ad0003 0x943d384e70956 0x8c3ce873f005e) (w 0x222401d8789097a 0x12ec3d0800f0f62 0x10600d81cd097e 0x97411681f70001)) (q (w 0x104474845d01f6 0x1e24435802304ca 0x943d388890076 0x12f43ce84bf0e7e) (w 0x1ec425d87a10036 0x600d85a1001e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1013409982253768758),(1,14955417426364607916704153666395979791),(4,125356406538375),(6,125356406538379),(7,2072801),(8,9298280538107340922913),(9,1523798),(10,29233222134314316329596799642261265991261227237386),(11,15033811097),(12,2535548817783202240660741470543901),(13,1491030),(14,8633724794875492786192),(15,1008889885924794401),(16,9150296712869919252510),(18,12214255649),(22,704545),(23,1843409),(25,11585118263981107396634),(26,123705662603378),(27,136904969724018),(28,1139543212648267957),(31,16980345013),(33,1116995523670302840),(34,9187455943087939199110),(35,86447346525261846580297759),(36,100617462112370),(37,7600878292668978028559),(38,123155906756641),(39,71032730812578761679421578),(40,72846451650960123399463026),(41,1121519462786007127),(42,5829734127279257632800),(45,711652313672458273),(46,9150512881256066441231),(48,12987070831177367224352),(50,8633923006042635354226),(51,8670996659066138648690),(52,106697038655912803757285450),(53,98967321968656),(56,125359426535592),(57,1876083),(59,19646778751849431402987537),(61,99517816004722),(62,16107970638),(63,113812004331655),(64,136905372573872),(65,136903359094898),(67,1117024664151318663),(68,16443138216),(69,16644841502),(70,136349643104280),(71,136905640812658),(72,9187564041576375451762),(73,1103481422830567538),(75,124259444605014),(77,64),(78,5030619483952051094676348972613746),(79,139104664068210),(81,134154512908402),(83,1139547609688113266),(84,1053966018467299442),(86,15772442738),(88,139104933027954),(90,1017933375104016498),(91,9187505470033012973583),(92,1117024664151253127),(94,129205905178738),(95,9187523502580377649304),(99,29319845736439718850330655),(100,86448526675461624815624211),(101,8301958157414907936913),(102,5801279234161443803774831741747232),(103,139104664330354),(104,132506990690473),(105,623996742056143386711600709746),(106,102816619585650),(107,13577312604387052888081),(108,34155733468823776118824992),(109,1116979579208007713),(111,136905641074802),(112,100617327632498),(113,136125575894832257351907518491613175422997),(114,12765583798203610259485),(115,1017928977057505394),(116,842273746773524594),(119,1121511768218574962),(120,76171477279253468930523250),(121,1139547609419292786),(124,1121528813467639922),(125,100066162573335),(127,129208187142258),(128,842273745229897842),(129,842273745968218226),(130,1139547609687883890),(131,124259109585010),(138,1139540462795399282),(139,129758144315506),(140,1099002568523808882),(141,74962256311733659597586546),(142,6863013045421294633075),(143,136905574072434),(144,3189142692455342283396361881810283811928391690),(145,76473450479738995382894798),(148,1139539910623404146),(149,9335137989766931775669),(152,132505111232681),(155,9298240006266491060338),(156,1017933924591100018),(158,1058459173270896754),(161,1058471271321927794),(163,1135043460707270770),(164,9298276030114566692978),(165,15100985422),(166,1058473469606953074),(167,846779546565165170),(170,1098993770350174322),(172,1008919578779279507),(173,1121511768487010418),(174,8338874179505261527154),(175,76473745632148873740353650),(176,986391134678147211),(177,34155069282443883503108113),(178,1058470170803470504),(180,1121520564311597170),(181,871577494217983975580150186016),(183,4462655047742850250367179798225035),(184,15704965226),(185,12765556771658043711519),(187,12322933991431280402446),(188,100065759387672),(192,1017933374499733618),(194,1139547610694467698),(196,129206173646962),(198,86446829890324793183969306),(203,3579078226246335963158),(204,1121525511576952946),(207,10551929455767118389273),(208,136903090692231),(210,2031731),(214,8670897556783384019058),(215,1008893188419747873),(218,1135009371148230714),(221,1026919682362564722),(222,6936818041062914310258),(226,6936818045460960821362),(227,16644177936),(228,842273747041992818),(229,1121528813668696232),(231,9150296712871999447073),(232,4543695553870128572376666044711048),(233,1139543209426722990),(235,123155504037921),(236,1139531116543623282),(237,1026940573888872562),(239,1026944973680312488),(240,94018043199622),(241,1139547610493419634),(242,124804368777350),(244,86447051377357769156001904),(245,76473745654662473360932978),(246,8670951612623363326066),(250,129208186880114),(252,8412557569709665673355),(253,73752887707188875505344626),(254,240188176272914189469111025689),(255,96218610131089),(258,846779546565034098),(259,8338910206652945940594),(263,1017922379652120710),(264,134155587002482),(265,15369388146),(267,8855450586803382140958),(270,9335151504415446753448),(273,14832787611),(274,9334894775044075135090),(277,1139531664151781490),(279,824250001945419890),(281,6774919089568276229852973167591478),(282,96218407903247),(284,240186664709775253519741476889),(287,102266259726474),(288,128654538793098),(290,9298240006267967332527),(291,1058465773025394856),(292,9297870661063897899023),(293,240186664709775268365698596889),(295,1491059),(302,14508844018487257410486286),(309,109411771653779054783848495),(310,871585958027008451779867836448),(325,7600878276727670267955),(326,136904365695145),(336,76472675473257231524511897),(339,16644473000),(357,16644276252),(358,12986944724889504055321),(359,16711606358),(361,37782510941182860168790047),(374,9150639005139001606187),(378,626470506330030860124707995828),(381,1441187618846138397),(391,16644685902),(397,74961665781709730512961686),(406,12322825909438941618190),(416,14794739153262386675778),(422,104576031409769848825667615),(428,1121482079390318620),(442,1139543212648243401),(445,119310502117542),(454,1085492868750647441),(456,1085496717980950733),(463,132504641470609),(464,6040436766),(465,16644923619),(469,129207784546474),(473,9298212975317508284491),(485,12986944727088460570656),(488,8276094665860160089353458796740640),(496,96218610016391),(498,1080987069696835665),(499,1026919682832384142),(500,1139547611097399374),(512,1008923428546789520),(519,70730536107033769406750889),(521,9298276031213608435826),(523,10551803340134145040398),(524,136905372598441),(527,1135009371148263485),(534,824242854582894678),(545,1139513522008613021),(553,123155503849561),(556,1121521666105114777),(558,1121521666642092236),(560,1139547611096924190),(581,5608458770086332391440),(594,1139536064883155144),(597,1026944424931295389),(602,1080987066072694873),(604,851283145185796182),(632,102816619372694),(647,124258102993071),(651,13724918087124272185396),(653,72543814246047864993816657),(658,11806925115755695177760),(664,708177871660773688811612012558),(682,131957302051020),(683,71334224208541891988955166),(699,1116976276310319127),(700,85767947010076),(706,279803768576604364068803043350),(715,3579064710499651502097),(716,1499200),(723,1801505829296980022),(726,16980476085),(728,76473745654662473696542925),(745,12282306624),(748,13288939686),(750,9298275991627162722397),(752,15089887040847405711394),(753,9298086840441269624910),(755,16644784218),(756,3547451),(758,16644964464),(763,3449113),(764,3547417),(767,3416349),(769,1860004240370614286),(773,16644833376),(774,3547423),(778,14647165200672710262850),(780,136901412724790),(789,14942313105852063088706),(790,8043735295270669844679),(796,2398346971400487747601),(798,80273610948675),(801,9298140900131283918875),(804,3547457),(807,29319845682389375690997777),(809,1116972981198831736),(811,15052993570294320398402),(813,125356406538407),(817,3383631),(819,3481935),(820,3514703),(823,702630267856855070),(826,2842945),(827,27808651527885493341773846),(830,3514715),(833,1441187618846146589),(847,9150666048729146319014),(851,19647258443765338347929626),(858,23879015370781403396653070),(859,1292583126337929242),(866,3416445),(870,3383659),(875,12322934001327489499206),(884,76169927396920719559073873),(926,119861331779735),(942,1425454),(949,1441249191900184608),(953,12080971862),(955,292759816382890001),(957,123157383282784),(958,563003285641371677),(962,37782289463144990367801366),(963,138550546071676),(965,827018908498896205596313862214),(967,824252750724522122),(968,29319845722916825407553565),(988,1116994972370542650),(1024,5801155429879026014521381324292113),(1055,1053925883809448025),(1062,1441220604597854240),(1063,3383583),(1064,1292601816894627872),(1066,8707921672962785788108),(1068,10551947470165694996502),(1069,5801383230797183359292692140400662),(1075,5756032712776511356943),(1078,100617260703894),(1091,16644489303),(1092,2031798),(1097,86441406191725022686732313),(1108,19647258394216945615552526),(1109,3121505),(1110,1121530463808848073),(1112,1491008),(1113,16912924796),(1114,3514721),(1118,34155733468823776454246414),(1122,3383643),(1123,29319845736440270149992480),(1124,8855491084563197567006),(1125,1292566082363932698),(1127,14631223386),(1132,16913465468),(1134,12215107614),(1136,100617260753046),(1138,16644522042),(1139,16644292638),(1143,123157516910679),(1144,15033876576),(1148,3416411),(1154,1139543210634641553),(1157,100617059385486),(1159,2398292919958622093326),(1161,8855364983771751915550),(1162,132505715417264),(1163,3481969),(1165,1135039612953428137),(1166,199565723009056),(1168,12550840474),(1171,8412526036809249185807),(1183,702630265642000443),(1184,1022419930287661190),(1188,2398346963154150572054),(1192,954875282531164297),(1193,119310837670022),(1194,136905573990569),(1202,13356005721448725102666),(1203,136905372598448),(1208,8634058098081557733406),(1211,29319698112943136233275424),(1212,29319698112917294823981078),(1213,10551893412126692392977),(1214,132506319249577),(1216,37782916796576828725092377),(1220,10551929453568162258970),(1222,16711958697),(1225,8043708269824413597895),(1244,12765709902292852555850),(1245,1139544860908806301),(1250,9335151511563212128460),(1251,626472924366164552817562976456),(1256,1441205211435073561),(1258,132506319397062),(1260,132506990485703),(1264,8892389117547769364656),(1265,194068164870176),(1266,1589839392301080608),(1267,15168250022),(1268,9150638968849547518027),(1269,29319845722916825340444701),(1274,1044959370579132584),(1275,1139544862318362829),(1277,136904365957321),(1280,1139547609687875765),(1283,842273747780214938),(1284,136905372827817),(1290,616566981956874076480680189984),(1300,10551929453568162258958),(1301,4612122915974116933661),(1306,12987052816778589241376),(1316,96768768458887),(1322,871610736541905742518072639502),(1323,4464548965583463874585),(1326,14020088505352482938909),(1328,9298086833846011830353),(1333,1441187618846318624),(1334,122105197422654854925770786),(1336,100067639099446),(1344,8633913992245169733770),(1346,8670987648019868237962),(1358,6567734513308464062525),(1361,11806208973588706598929),(1362,8670987639222433071242),(1363,15167774855),(1369,10671013966),(1371,7600896314770914394139),(1372,15033172023),(1373,12987070831177165439005),(1374,1026919682899566760),(1375,98967322083358),(1377,824256600088977543),(1384,124258639724678),(1389,121510666330258),(1391,8892375604000980631728),(1401,15369781454),(1402,7600761199081552486428),(1409,96768768532615),(1412,1053944579198673062),(1414,128655344132265),(1417,136901345656862),(1421,139104932823221),(1426,124258304319667),(1432,136354475475033),(1443,12987016787981637378080),(1445,123159866613912),(1454,136351522816120),(1456,13355924648408021327914),(1462,15235186856),(1473,124807120543914),(1474,16711966903),(1476,98967322034200),(1486,837756402310529047),(1489,12322780866295170981919),(1506,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084043 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x58c0a284bb0f41 0x8e25f873f062a 0x1b64011800f0f61 0x12f43ce87990002) (w 0x1daa011c7970f56 0x213c18a80810c7e 0x12ac0f5897b0f62 0x116c22e845501f6)) (q (w 0x1b6401287a708be 0x93c3ce873f0002 0x88405f4001897e 0xee07c851915be) (w 0x401d82e70121 0x93c3cb87a70f32 0x644484bd0046 0x1ec2011c24513e9))) (q (q (w 0xbcc012800f00aa 0x12ec3d084bf0036 0x27644ea40018002 0x1061b8837a8077) (w 0x152c08a803b069d 0x22b201dc0ad0722 0x152c0af80b106ea 0x166140896680af)) (q (w 0x1bbc53081b709a9 0x13ec5794063905e 0x118c040834e812b 0x2ae24586e48103) (w 0x2be1e4896707c9 0x24544b384010101 0x146c16e81ca8103 0x694167824e817f)))) (q (q (q (w 0xb745c281de81d7 0x3aa04ac09505c2 0x24fc3f140eb8b42 0x16943b940ed883e) (w 0x142a07bc1f103e6 0x1e9c27e84fb05a2 0x1ce039821301ee 0x3de42c81450d6d)) (q (w 0x1f82076c0ed0369 0x3dc3cb40f990b6 0x1cc1a740fb8f42 0x42e03984a48213) (w 0x3c2087c07308b9 0x1cc00640f180e6 0x260398008801b 0x116208ac073138d))) (q (q (w 0x1cc08d412d80e6 0x4fe0398ade8237 0x57a0b1c0731579 0x1cc209415f80e6) (w 0x5fe03981ba82f7 0x12aa0cac07307cd 0x1cc49341a380e6 0x6d6039838c8353)) (q (w 0x7e20dbc07303b5 0x1cc03341b980e6 0x6ee03981fa80cf 0xbd20e0c0730cb5) (w 0x1cc0a141db80e6 0x72e03981ca8287 0x1c2028c07300a1 0x1cc05b407180e6))))) (q (q (q (q (w 0x2460398090816f 0x15a01dc0730075 0x1cc040405780e6 0x1ce03980be8103) (w 0x5ca05fc5a50fcd 0x26e20b9c33d0676 0x72a0eec33d0676 0x130404a41df85c2)) (q (w 0x1f9a0f3c0bf0f36 0x79c3f941eb8b3a 0xb740ef41e783d6 0x1fca0efc0bf0f36) (w 0x77e0ef81eb83d6 0x1c020a4cb830291 0x2fc3cd844705c6 0xf5c00f824a83e3))) (q (q (w 0x1f3419d83390fd6 0x7ce38081df0fe2 0x2dc0fbc4bf0e89 0x19a436b83c10fd6) (w 0x2b43f789650d36 0x1e6c19f833b0672 0x7e60ef87f1017e 0x1fd400782e303e5)) (q (w 0x1e6c05a87e703f2 0x8720fcc1e7017e 0x7c446382e10902 0x1fa419e833b0162) (w 0x6c40f380b50fce 0x1f343f284c50e8a 0x1f43f580bf0f36 0x1fd20f8c1df03f2)))) (q (q (q (w 0x1d140d881f100aa 0x1f9403e84c50fd6 0x1fa43e687e703f2 0x7ac17981df03ce) (w 0x6640b481b680fb 0xf1454041b1815a 0xb840b4800d00fa 0x2fc3cd82090a1e)) (q (w 0x2fc5c2879a801b 0x1e6c0f381b1001a 0x13143a2400d817e 0x14d434d867d02e6) (w 0x1ed419f833b0462 0x6c60f387e900fa 0x18f408480e1020d 0xb840b28393071e))) (q (q (w 0x1fbc056816913f6 0x684006878d0362 0x1e6c3f3859d0fe6 0xca006c7e5017e) (w 0x3c48587f5045a 0x19fc2f481450f9a 0x77c3f886d70fd6 0x19ec3338ba30f1a)) (q (w 0x1ed40f387e902e6 0xcec19c800d00fa 0x66a019c0bf0f36 0x1f9c0f981c30222) (w 0x11cc5e2812f0e4a 0x1fac36b866511f2 0x1ed419e833b0672 0x340f387e900fa)))))) (q (q (q (q (q (w 0xcc3a281df0fe2 0x1d1425f80bf0f36 0x5cc0fb40338066 0x1d41e0866511f2) (w 0xcec19c800d0066 0x1f43da81e70fd2 0xa8416f81b68223 0x1e6c3f381f30386)) (q (w 0x4bc2368481017e 0x4ec39281730e8a 0x7743fa833d08e6 0x1f43da81110fd6) (w 0x199447c81e70fd2 0x3401980750782 0x1f9a006c33b0672 0x64a006c00d0b42))) (q (q (w 0x19243068337046a 0xe540288aa48067 0x4641a283490236 0x2b425e81810112) (w 0x2f410580ff043e 0x60203ac005000e 0x2b403a811f0112 0x2f400380ff043e)) (q (w 0x604041809c80eb 0x34a03ec0ad02ba 0x1ec01b810713c2 0x2c542824704aa) (w 0x12f4007806700fa 0x87c056820f005e 0x19e03a80bd01fe 0x702027c0b5009d)))) (q (q (q (w 0x12f4027800b040e 0x82407f821f015a 0x422027c0bd00ce 0x19e05683ab164a) (w 0x3c44c680910045 0x1054033815d001e 0xdcc1ca800b0302 0x50c0c4810906b6)) (q (w 0x8e02780ad0756 0xeac0c484bd1325 0x2b40118345009e 0xd6c1c781088047) (w 0x4642d9814c80cf 0x18b40784075815a 0x21541a1807580ea 0x3c02780ad00ce))) (q (q (w 0x12f442a4067822e 0x19e05680670692 0x159c02882611549 0x5340028aa70062) (w 0x12f41a2804f06c2 0x14e40078349026e 0xc6056802300ce 0xc40078075009d)) (q (w 0x2d4005823e80a3 0x95404489f50302 0x4dc09f81190432 0x2b41a189e706e6) (w 0x19c29c800f009e 0x142005c0310046 0xd2005c00b097a 0x6d42b74023897e))))) (q (q (q (q (w 0x1f842ce80128063 0x1461708008809f 0x55c0a989410301 0x18e40e3406781aa) (w 0x2ec07a85d311ce 0x884113875d01d2 0x14400481490402 0x5d418f80670202)) (q (w 0x53c112830d02da 0x232c0c7406782a2 0x1ee17088ce80eb 0x1d0a03ec52103e9) (w 0x16c37f86dd034e 0x962d2802480b7 0x314015806d0141 0x2544294837f0186))) (q (q (w 0x139c06f84af0346 0x12f401784bf12aa 0x17c0b780ca80db 0x314060803d0142) (w 0x136c22a810f00de 0xd402d822100da 0x67425f802f097a 0x169417087a2807b)) (q (w 0xf4016809b003e 0x1340ff81d6807b 0x16c1f0804480bf 0xf402f84bf097a) (w 0xa340de840e808b 0x2544062817d0332 0x88402d84af07c2 0x12fc017803509ce)))) (q (q (q (w 0x255406f81ef033a 0xb9c01e804500be 0x6c2d28000807b 0xd625f803505c2) (w 0x23c426b89e30135 0x45418684190792 0x1042328427020a 0x3cc5a5843d007a)) (q (w 0xb9c01a821b05c2 0xb9c0798b4b0286 0x2d2c0a14045806a 0x15202dc2e7006a) (w 0x8cc2a284c51302 0x1e8c3d586fb090e 0x26c2d288b302e2 0x16c48d850d06a2))) (q (q (w 0xb9c01e807b0cc6 0x8a4022801b006a 0x22ca02dc2210436 0x1a1400d85a502d6) (w 0xd4022843d00b6 0x16e170807b007a 0x18402fc8ab0b79 0x2b44c6406d890e)) (q (w 0x11417088b280df 0x151403781708107 0x111c03685a50f56 0x5e400d89550b06) (w 0x150c02f406d8036 0x10641e48a0904da 0x25542c1848700da 0x11402d82e10036))))))) (q (q (q (q (q (q (w 0x1ec041803d05ce 0xd4170801b11de 0x1160d98682807b 0x2b6a02dc6cd16c1) (w 0x124051803f01ba 0x48c01c405f813e 0x14616e805080db 0x1be0e2831f036d)) (q (w 0x9b446484c500e5 0x1b1445a85c309a6 0x285442686410c8e 0x119c01e8315018e) (w 0x132404d8011090e 0x166400f83328023 0x1ee34786490992 0x11b420280ef036d))) (q (q (w 0x131401e87b7070a 0xc543e1805511ca 0x121c233801300f6 0x23142648599003e) (w 0x404524407b8d0a 0x2e1416581c500ca 0xc3418e833704ca 0x1ec1998467016a)) (q (w 0x166400f868f0c92 0x113c1a0407b8992 0x114c40785a70e0a 0x152041c00d0992) (w 0xb242dd80830022 0xf7403984c506ca 0x119c01e8091096a 0x13542698b31087a)))) (q (q (q (w 0x13242cc801f00f6 0x14c0094011890e 0x7e25d860b0976 0x18343428a35008d) (w 0x165c196866b0cc6 0x1bb402e813507b2 0x13043e487590e72 0x12ec26181af0026)) (q (w 0xc3c009859d003e 0xb8c3ce40478982 0x178a029c60d1312 0x135c26a843d07d2) (w 0xb8c145851680bb 0xc5c2e08019055a 0xfa431580630d66 0x16a421e843f0996))) (q (q (w 0xf8c1ef876d0ffa 0x4b200cc00d0dbe 0x202424083e90b62 0xf2400c8abb09a6) (w 0x29a00cc72700ba 0x12042f1805d8b42 0xf9426b84d5087a 0x14c34786cb0032)) (q (w 0x119c1d087b7156e 0x130c0d780130982 0x66023801f0976 0x92424b88670cdd) (w 0x17421883bf00a7 0x135c26a843d0902 0x130c0d784c107ca 0x2952031c66b0976))))) (q (q (q (q (w 0x14c37480738cd6 0x29c4fb812c80f7 0x120403d85a10162 0x12ec26181af0982) (w 0x7c023801900c6 0xb9403540638026 0x135403dc3d905ce 0x12ec26181af00c6)) (q (w 0x18e00c8047003e 0x105c4c482e30095 0x1b6c369804b826a 0x135a041caf507b2) (w 0x1c6c0c881410242 0x19bc249872f0e42 0x13540298531092e 0x6bc00984c10106))) (q (q (w 0x11c00f84bb0986 0x34031860d0032 0x10f4240805c80a7 0x6bc00984d709aa) (w 0x11c00f84bb0986 0x11c00f807b00a6 0x12c368401f8032 0x1e5a025c6db0da6)) (q (w 0x1e4514841705c6 0x130c17188dc80a7 0x1834025801900a6 0x6bc023801f0d1e) (w 0x130426180130976 0x1e4514835880a7 0x183402580530af2 0x11c00c801f0d1e)))) (q (q (q (w 0x6bc00984c108ce 0x15e200cc4bb0986 0x105c5ce401f9002 0x1d0a023c07912f6) (w 0x1a3c324804b8d06 0x1bcc1ec844709ae 0x7c023874d0e82 0x4c2608467019a)) (q (w 0x130c25d8019035e 0x1bcc1ec82cc803f 0x1492023c74d0742 0x59a029c013059a) (w 0x294139827701c6 0x17fc1898aa314d6 0x34427863f0c0a 0x1ef409a87d500bb))) (q (q (w 0xf541e78779104e 0x1a1431f805307b2 0xf640394053909e 0x183403c80530e12) (w 0x7c4278685008e 0x12ec00981af0032 0x1f3a023c4670986 0xb341ef83e300ba)) (q (w 0x1ff43b687b7156e 0x130402387fb0e06 0x12ec26181af0026 0x7c42786850032) (w 0x2bd416686f0808f 0x213c34280470e5a 0x6bc00984c1003e 0x7e00c84bb0986)))))) (q (q (q (q (q (w 0x1b74189876b015d 0x25e4427863f038e 0x1b4409a80fd033e 0x2ac36786db0da6) (w 0x6bc00c801f0dca 0x4c25d84c30982 0xa0c58d81ca8033 0x11e240801f92ce)) (q (w 0x99407683350fc5 0x1662023c04712ce 0x6402387ab05f6 0x134c31f83d70792) (w 0x169442786851576 0x11843ad40478026 0x14e26184c11226 0x11c3e2801f0f95))) (q (q (w 0x134c55d848100a6 0xf2400c884f0d0a 0x1643ae401f87ae 0x11e00987411126) (w 0x155c13287910e85 0x1a1c3628a5d0a86 0x14c24b8abb062e 0x7c0f48047033e)) (q (w 0x6400984c30982 0x3b200fc3d70792 0x22a42d0873300ae 0x1d74042825d0462) (w 0x259c13282810e46 0x15e4390873501fa 0x640098467003e 0x1c3a00fc3d70792)))) (q (q (q (w 0x8c438b84810072 0xc4c51589eb0d4e 0xa0c37f875d1712 0x4d44b382650502) (w 0x1bf437886f30e22 0x130c1e483d7003e 0x50400a40198032 0x1c7c07e89790b32)) (q (w 0x15e439787210e36 0x1834324801308ce 0x3426b868f0bf2 0xe63418598803f) (w 0x52023c19f0095 0x1e5c4bc85990266 0x1efc3a08763173a 0x17e4324801f008e))) (q (q (w 0x183426180130b4a 0x7e00684d70d1e 0x1bf437880390df5 0x1a3c32485a5003e) (w 0x66009801909ae 0x8ba00fc06d03b5 0x3430a40398412 0x12e006862a808f)) (q (w 0xa029c00d0cad 0x3400a4003801a 0x3600683d0802b 0x72202bc30d0409) (w 0x12e4009405980ce 0x18e0d5823880bb 0x192430685f90029 0x564bc868f0282))))) (q (q (q (q (w 0x236426080951165 0xecc32186b480cf 0x1ce170878680db 0x2e0c11b878f11c1) (w 0x236416e807280f3 0xad42ec81b680e7 0xac01382d9023a 0x1e25d80070052)) (q (w 0x4c25f859d039d 0x1d454082ec804f 0x6942ce85770016 0x4c25d8005004e) (w 0x1e0a2820d000e 0x9e16f82db054d 0x236418a808b000e 0x179c472800f009e))) (q (q (w 0x1c416e80078976 0x4c25d85a1007a 0x1440d24007800e 0x1d1c4b885348053) (w 0x213c366818f031a 0x139c0ce83370c7e 0x4bc05181bb0e7a 0x99415e8a070582)) (q (w 0xbc25f8b03032a 0x40406a8599097a 0x3a408980f50016 0x12ec05a84e9041a) (w 0x8c0038059045a 0x2c02c82410052 0x12ec00280290046 0x2b40a34007800e)))) (q (q (q (w 0x13e487809a8053 0x1eaa028c2810dd9 0x4c40b1407192ce 0xa0413f806a80eb) (w 0xad4051406b80ea 0x741e040758582 0x1784029401d82ee 0x1ee14181b680a7)) (q (w 0x2db4490822302b5 0x147c08540838422 0x22e16980548113 0x2e2204ec2dd036d) (w 0x27e59882dd05c2 0x2860ad847d1241 0x27e382809f02f1 0x111c051c2cf0035))) (q (q (w 0x1dea04fcb31013e 0x2240f140a585ba 0x2945984089814e 0x2ae43d182e1013e) (w 0x126204fc09f1662 0x11c340884d008a 0x19dc427839d0c7e 0x11e07e80f710b2)) (q (w 0xe8c31f805b107d 0x714116830d0666 0x13a401187d100b2 0x202c04b87f7000e) (w 0x12ec00d88190026 0x16e04f80eb097a 0x10bc00589e901ed 0x12fc01080eb0f72)))))))) (q (q (q (q (q (q (q (w 0x12ec41184bd100e 0x12fc02a40a5813e 0x112c411800f1096 0x3f405282f30976) (w 0x12fc02d844b0042 0x1bc0114021813e 0x12ec00d8013000e 0x1b433b805480b7)) (q (w 0x2dc0058431085e 0xd402d84bf001e 0x27c07584810976 0xd3400e883c814b) (w 0x1b447c866700aa 0x10c421786050c12 0x2dc048800b0326 0x16c25f800f087a))) (q (q (w 0x139c0e684bb006a 0x8c017843d014a 0x11a00ec0eb013e 0x1ff43db87cf085e) (w 0x112425e84c9003a 0xd402d80fd0882 0x11e04f80eb0042 0x1f4c05b88510325)) (q (w 0x11c41287f90f76 0x16c07e84bd001e 0x3ac25d8021006a 0xe1407d4047813e) (w 0x2c2d2842f02e2 0x233c25d803500b6 0x16c07e80470296 0x27c07584bb006a)))) (q (q (q (w 0x35c36940478042 0x19142738917039a 0x1d54464884d042e 0x1d1c01780910016) (w 0x1d6c3a18023097a 0x12ec01a800f097e 0x10f402384bf0e82 0xbe04f80eb0042)) (q (w 0x11e25d80350139 0x12fc00780551165 0x11c179803500b6 0x11c25d88cf006b) (w 0x3ac04f8021005e 0xbe04687048043 0x7437d405b8042 0x1c1c38285a50866))) (q (q (w 0x1c0c25f86f30976 0x16c04f84bd0042 0x84383805b006a 0x76075809f0976) (w 0x112c04f84bf01b5 0x92010c01d005a 0x3ac0108035808e 0x23404f801d005a)) (q (w 0xd2010c01d005a 0x27c00e802d01d6 0x54166401d8042 0x8619181c4802b) (w 0x40c436805f05e1 0x84394819701ea 0x1fc1d180111036 0x25c00e84c70e92))))) (q (q (q (q (w 0x69400980d51016 0x134c1868068806b 0x110c394848914ae 0x44409881b070a) (w 0x1f4440c801d0746 0xd4559801301aa 0xd60d280971016 0xc441b4821500a5)) (q (w 0x29ac4a48127066e 0x121424185f70c7e 0x31c303884f12f2 0x20dc3c180f9028a) (w 0x16742f388e50136 0x11e01a80fd003a 0x65c03980210e71 0xbcc2ce85e700aa))) (q (q (w 0x239c07e804700fe 0xd40d2801d098e 0x4f40d681c08043 0xc6a023c0050252) (w 0x21c0d6865301c2 0x4a400f81ed0f1e 0x7e26283a3008e 0x2d7403a8adb0455)) (q (w 0x12a01cc039161a 0xf2c536841b06d2 0x49409382cd09a6 0x17d43428a6b066e) (w 0x344178404b8c7e 0x2d842a184e90b5a 0x211c02586cd04d6 0xe43ae82ed01b2)))) (q (q (q (w 0x21043c18837003a 0x39433a80448097 0x2d7403d8130808b 0xf241ec822b0dda) (w 0x7f44bb88470902 0x1d7421b843901b2 0x11439c80390096 0x167400f8841070a)) (q (w 0x2394262830f0bce 0x69401a80210136 0x2794030401f803a 0x239404d801f1096) (w 0xd400e859d0bce 0x150c03d8030803f 0x1e2c2978093019e 0x10d433186cd02aa))) (q (q (w 0x231c34286ed080a 0x1ce424484d30c9e 0x1d741c280730886 0xe8c03c88410022) (w 0x742ce85e7061e 0x2d427480d5098a 0x69401a8021003e 0x161405c875c8023)) (q (w 0xec09c88470ca6 0x130440380ad008e 0x1d6407e84c30eb2 0x14200fc8190986) (w 0x82400a8b0907b2 0x1f243f08783106e 0x8640c801d01fa 0xa9c08582bd0255)))))) (q (q (q (q (q (w 0x1bb41328131073e 0x18c03b825d0792 0x843ae82ed010a 0x1304403801f0fc2) (w 0x74261875901fa 0xf5c00a40319032 0x69400e8031108e 0x201c3f08783106e)) (q (w 0x130c3ac80fd0982 0xc63e488190022 0x25f40bd80490051 0x17840064029815a) (w 0x9a431f868514d6 0x224c454884f04ce 0x3618a80fd010a 0x82405680290d3d))) (q (q (w 0x211c4f18b468053 0x343ae80290042 0x1f240188067062a 0x1e0c41b81a5003a) (w 0x1d6426088070fc2 0x3640c80110986 0xaf401f82c10375 0x860218209032a)) (q (w 0x18fc4e8830d00c9 0x843ae8893109e 0x130440387e1003e 0x7e40c84c30eb2) (w 0x654490847d00e9 0x2742010c0430412 0x134c2ee815700ae 0x224c427863f0d0a)))) (q (q (q (w 0x3400f80210eba 0x20643f088070eb2 0x130c26081a5003a 0xfc035400d8022) (w 0xf241ec84810bda 0x1a3c26b84d3168e 0x82447080f50066 0xe7c084401f803a)) (q (w 0x13c3708265120a 0xc6a010c7d10eee 0x8407a886d03a6 0x1d7404280d90bda) (w 0x1f4400e81d9003e 0x13043fb84c30e92 0x180a00fc01301aa 0x2744101863f0352))) (q (q (w 0x2a7450380f500ba 0x1ca40ab8103040a 0x7400f80670efa 0x13043fb84c30e92) (w 0x4c06a87d10022 0x182c006859d034a 0x16640df860a801b 0x2a006c889001a)) (q (w 0x2e00684bb034a 0x8b4186891d16c1 0x2a402c81c509d2 0x1c3e8859b012e) (w 0x4c40587f71026 0x12ec016801b1032 0x152008c4bd097e 0x212c25d88230f0a))))) (q (q (q (q (w 0x1f843ac80fd001e 0x4425f80db097e 0x442ce800d0016 0x2e017800d0016) (w 0x3600585a10145 0x2c50084771241 0x6c167800a801f 0x7e16e800a8023)) (q (w 0x2c00682e1036e 0xa604a800a8043 0x1d8c001402f8982 0x21340c980c90f6e) (w 0x1a3c324860d0bf2 0x1df407e82cd12f2 0x8601780208007 0x120404180c70f2d))) (q (q (w 0x23c01e87a10456 0xce0c5808a8063 0xcc459803105d1 0x743d181970e3e) (w 0x2c01e85a50f42 0x600080228063 0x29c420c83c90029 0x64253822b138a)) (q (w 0x1d7c07e801d0f2e 0x2c4260879d0f4a 0x20200ac00b030a 0x142aa89bb03a2) (w 0x254c015815f0216 0x89c110850d0082 0x3c53885210436 0x1e8c458818b002a)))) (q (q (q (w 0x2d2c0c280b10982 0x2c07e80310112 0x442d280210002 0x2cc0384005801a) (w 0x60c1e483d703aa 0xc23e8475030e 0x6403a82bd057e 0x1e8c458818b003a)) (q (w 0x19c260879d08ce 0x16940008031000a 0x2c006801101fa 0xc400580a10042) (w 0x3f401085a50002 0x1eaa001c00d0022 0x143448d8351117a 0x86c110807d0352))) (q (q (w 0x1e8c005801d0a42 0x1400182e90b4a 0x401884c10f3a 0x3f400685a50042) (w 0x2c4c00540038022 0xf40018abf000b 0x6a006c00b01d6 0x231a007c00b012a)) (q (w 0x1d401f84050902 0x101403a4011803a 0x444598487118e 0x5c43d1879d070a) (w 0x2c01b801d0b4a 0x3425f801f001e 0x5fc00f88cf01d6 0x3ac005803d001a))))))) (q (q (q (q (w 0x130c01788dc801b 0x6da006c003001a 0x1304005803d000a 0xc00684c501d6) (w 0xb404a80248007 0xc02684bd0016 0x942628028800b 0xe001802d000a)) (q (w 0xc382802102f1 0x4c21684f08007 0x2b42002c01b0006 0xa004c0090382) (w 0xb94001400b85b6 0x3e16f8002801b 0xc17180270005 0x4444380128023))) (q (q (w 0xf400681b68023 0x221a006c0eb0022 0x78200ac0130016 0x6545c1810d0132) (w 0x2c05a807f01d2 0x222407580030412 0x340018017098e 0x2e00588888033)) (q (w 0x221a00ec0eb036d 0x74002800f801e 0xc00b800b0372 0xb94002c019001a) (w 0x1401e81b70006 0xb9400a400581d6 0x2db4004400b8006 0x2600284c10016)))) (q (q (q (w 0xb9c004800f0025 0x722004c0030012 0x7940f080e708fa 0x564081400b81d6) (w 0x584561800b021a 0xc00b80eb01aa 0x2224002c0050982 0x1864001400b8012)) (q (w 0x24002801b0b4a 0x169400040058016 0x4c00882e30003 0x26002800301d6) (w 0x1ba000c0010035 0x12ec001800705be 0x2400080eb000a 0x7580050046))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h86 h92 h95 h96 h97 h107 h115 h119 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2084043 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4109,(R u1 Z9 1),(R u1 Z9 1)⟩,Z951,Z2059,Z3456⟩,⟨Z317,Z1218,Z2329,Z3745⟩,⟨Z524,Z1490,(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨Z719,Z1852,(R (R Z2964 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 (R u82 Z1007 82) 92),(R u98 Z2148 98),Z3524⟩,⟨Z352,Z1282,Z2359,Z3817⟩,⟨(R Z564 u107 107),Z1533,(R u115 Z2682 115),Z3945⟩,⟨Z779,(R u34 Z1918 34),(R u63 (R u59 Z3030 59) 63),Z4040⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,(R Z1072 u86 86),Z2227,Z3615⟩,⟨Z403,(R u92 (R u82 Z1329 82) 92),(R u127 (R u111 Z2422 111) 127),Z3868⟩,⟨Z632,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3965⟩,⟨Z797,(R (R Z1984 u47 47) u55 55),(R (R Z3200 u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1180 u95 95) u119 119),Z2269,Z3670⟩,⟨Z455,(R u92 Z1429 92),(R u111 Z2466 111),(R Z3907 u107 107)⟩,⟨Z664,(R (R Z1794 u97 97) u107 107),(R (R Z2883 u55 55) u64 64),Z3984⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,Z3328,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u115 Z961 115),Z2076,Z3464⟩,⟨Z328,Z1235,Z2333,Z3761⟩,⟨Z531,(R (R Z1497 u95 95) u125 125),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3931⟩,⟨Z723,Z1874,Z2994,Z4017⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 (R u82 Z1011 82) 92),(R u98 Z2157 98),Z3543⟩,⟨Z380,Z1288,Z2367,Z3829⟩,⟨(R Z591 u28 28),(R (R Z1548 u86 86) u96 96),Z2693,(R Z3950 u107 107)⟩,⟨Z783,(R u98 Z1936 98),Z3071,Z4045⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4165,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1095 18),Z2232,Z3619⟩,⟨(R u1 Z411 1),Z1341,Z2435,Z3877⟩,⟨Z638,(R u98 Z1739 98),Z2779,(R Z3970 u107 107)⟩,⟨Z814,Z2011,Z3222,Z4063⟩⟩,⟨⟨(R u65 Z239 65),Z1187,Z2283,Z3686⟩,⟨Z491,(R (R u92 Z1441 92) u96 96),Z2488,Z3913⟩,⟨Z694,(R u34 Z1812 34),Z2904,(R Z3988 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2040,Z3339,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4117 u107 107),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,Z2100,Z3489⟩,⟨Z332,Z1265,Z2342,Z3773⟩,⟨Z544,Z1502,Z2647,Z3936⟩,⟨(R (R Z748 u31 31) u47 47),Z1886,Z3003,Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u59 Z2178 59),Z3575⟩,⟨Z392,(R u18 Z1306 18),Z2371,Z3847⟩,⟨Z619,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3954⟩,⟨Z787,(R u98 Z1944 98),Z3111,Z4049⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1154 u31 31) u55 55),Z2240,Z3635⟩,⟨(R u65 Z440 65),(R u92 Z1369 92),(R (R Z2456 u47 47) u64 64),Z3896⟩,⟨Z647,Z1746,Z2793,Z3974⟩,⟨(R Z826 u96 96),Z2016,(R (R Z3227 u125 125) u128 128),(R (R Z4068 u96 96) u107 107)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1192,(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨(R Z509 u66 66),(R (R u92 Z1446 92) u96 96),Z2541,Z3918⟩,⟨Z702,(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),(R Z3995 u107 107)⟩,⟨(R u82 Z909 82),Z2051,Z3395,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4122 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),(R u34 Z2131 34),Z3498⟩,⟨Z342,Z1273,Z2355,Z3806⟩,⟨(R Z560 u107 107),Z1513,(R u115 Z2678 115),Z3940⟩,⟨(R u111 Z763 111),(R Z1904 u97 97),Z3017,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4150,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1064,(R u59 Z2190 59),Z3595⟩,⟨Z399,(R u82 Z1322 82),Z2377,Z3860⟩,⟨Z624,(R u34 (R u1 Z1663 1) 34),Z2736,Z3959⟩,⟨Z793,Z1958,(R (R Z3118 u123 123) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z221 65),Z1167,Z2265,Z3649⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),(R Z2461 u64 64),Z3901⟩,⟨Z656,(R Z1770 u51 51),(R Z2805 u86 86),Z3979⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z3319,(R Z4072 u96 96)⟩⟩,⟨⟨Z309,Z1200,Z2309,Z3737⟩,⟨Z517,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3922⟩,⟨Z713,(R u98 Z1838 98),Z2958,Z3999⟩,⟨(R Z941 u51 51),Z2055,Z3439,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4110,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z952 115),Z2060,Z3460⟩,⟨Z318,Z1227,Z2330,Z3756⟩,⟨Z525,(R Z1494 u95 95),(R u115 Z2623 115),Z3928⟩,⟨Z720,Z1854,Z2965,Z4013⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1008 82),(R u98 Z2151 98),Z3536⟩,⟨Z353,Z1283,Z2361,Z3823⟩,⟨Z565,Z1536,Z2690,(R Z3946 u96 96)⟩,⟨Z780,(R u34 Z1922 34),(R u63 (R u59 Z3031 59) 63),Z4041⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,(R Z1074 u86 86),Z2228,Z3616⟩,⟨Z404,(R u82 Z1331 82),(R u127 (R u111 Z2424 111) 127),Z3873⟩,⟨Z633,(R u98 Z1735 98),Z2753,(R Z3966 u96 96)⟩,⟨Z804,(R u111 Z1989 111),(R (R Z3201 u61 61) u64 64),Z4060⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1181 u95 95) u119 119),(R Z2270 u107 107),Z3680⟩,⟨Z472,(R u92 Z1430 92),(R u111 Z2468 111),Z3908⟩,⟨Z666,Z1799,(R (R Z2884 u55 55) u64 64),Z3985⟩,⟨(R u82 (R u65 Z864 65) 82),Z2029,Z3333,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4114 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u115 Z962 115),Z2077,Z3465⟩,⟨Z329,Z1248,Z2335,Z3762⟩,⟨Z539,(R (R Z1499 u95 95) u125 125),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3932⟩,⟨Z724,Z1875,Z2995,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4137,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z2160 98),Z3553⟩,⟨Z382,(R u18 Z1293 18),Z2368,Z3830⟩,⟨Z596,(R (R Z1552 u86 86) u96 96),Z2699,Z3951⟩,⟨Z784,(R u98 Z1937 98),(R u59 Z3074 59),Z4046⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4167,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1129,Z2233,Z3620⟩,⟨(R u1 Z417 1),(R u59 Z1356 59),Z2446,Z3879⟩,⟨Z643,(R u98 Z1740 98),Z2781,Z3971⟩,⟨Z816,Z2013,(R (R Z3224 u125 125) u128 128),Z4064⟩⟩,⟨⟨Z247,Z1189,Z2294,Z3688⟩,⟨Z497,(R (R u92 Z1442 92) u96 96),(R Z2512 u51 51),Z3914⟩,⟨Z695,(R u34 Z1813 34),(R (R Z2906 u119 119) u128 128),Z3991⟩,⟨(R u82 Z901 82),Z2041,Z3341,Z4085⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4119 u107 107),Z88,Z88⟩,(R u18 Z971 18),Z2109,Z3493⟩,⟨Z333,Z1267,Z2343,Z3800⟩,⟨Z546,Z1503,Z2664,Z3937⟩,⟨(R (R Z749 u31 31) u47 47),Z1894,Z3004,Z4030⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,Z1039,(R u59 Z2180 59),Z3589⟩,⟨Z393,(R u18 Z1308 18),Z2374,Z3848⟩,⟨Z620,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨Z789,(R u98 Z1948 98),(R u92 Z3112 92),(R Z4050 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1155 u31 31) u55 55),Z2242,Z3637⟩,⟨(R u65 Z441 65),(R u92 Z1370 92),(R (R Z2458 u47 47) u64 64),Z3897⟩,⟨Z650,Z1751,(R Z2801 u86 86),Z3976⟩,⟨(R Z827 u96 96),Z2017,(R Z3229 u128 128),(R Z4069 u96 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1196,(R (R Z2302 u47 47) u61 61),Z3719⟩,⟨(R Z510 u66 66),Z1447,(R u34 (R u18 Z2551 18) 34),Z3919⟩,⟨Z704,(R u98 Z1828 98),Z2912,(R Z3996 u107 107)⟩,⟨(R u82 Z914 82),Z2052,Z3412,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4123 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u92 (R u82 Z998 82) 92),(R u34 Z2135 34),Z3500⟩,⟨Z343,Z1274,Z2356,Z3808⟩,⟨(R Z561 u107 107),Z1515,(R u115 Z2679 115),Z3941⟩,⟨(R Z771 u95 95),(R u34 Z1906 34),(R u63 (R u59 Z3019 59) 63),Z4036⟩⟩,⟨⟨⟨Z172,Z4152,Z172,Z172⟩,Z1065,(R Z2192 u47 47),Z3596⟩,⟨Z400,(R u82 Z1323 82),(R u127 (R u111 Z2411 111) 127),Z3861⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3960⟩,⟨Z794,(R (R Z1979 u47 47) u55 55),Z3177,Z4055⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),Z2266,Z3651⟩,⟨(R u65 Z449 65),(R u92 Z1423 92),(R u111 Z2462 111),Z3902⟩,⟨Z658,(R u115 Z1778 115),Z2859,Z3980⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,Z3321,(R Z4074 u96 96)⟩⟩,⟨⟨Z310,Z1202,(R u111 Z2313 111),Z3738⟩,⟨Z518,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨Z715,(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z4000⟩,⟨Z948,Z2056,Z3445,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4111,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u115 Z953 115),Z2064,Z3462⟩,⟨Z320,(R (R Z1230 u86 86) u96 96),Z2331,Z3758⟩,⟨Z529,(R (R Z1495 u95 95) u125 125),(R u115 Z2624 115),(R Z3929 u107 107)⟩,⟨Z721,Z1866,Z2989,Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R u98 Z2152 98),Z3538⟩,⟨Z369,Z1286,Z2363,Z3826⟩,⟨(R Z588 u28 28),Z1545,Z2691,Z3947⟩,⟨Z781,(R u34 Z1924 34),(R u63 (R u59 Z3037 59) 63),Z4042⟩⟩,⟨⟨⟨Z186,Z4162,Z186,Z186⟩,(R u18 Z1083 18),Z2229,Z3617⟩,⟨Z405,(R u82 Z1332 82),(R u127 (R u111 Z2428 111) 127),Z3874⟩,⟨Z634,(R u98 Z1736 98),Z2755,Z3967⟩,⟨Z805,(R u111 Z2002 111),Z3220,Z4061⟩⟩,⟨⟨(R u65 Z237 65),Z1182,(R Z2271 u107 107),Z3682⟩,⟨(R Z484 u2 2),(R u92 Z1436 92),(R u111 Z2470 111),Z3909⟩,⟨Z671,(R u34 Z1810 34),Z2897,Z3986⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,Z3335,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4115 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u115 Z963 115),Z2088,Z3467⟩,⟨Z330,Z1259,Z2339,Z3763⟩,⟨Z541,Z1500,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3933⟩,⟨Z735,Z1877,Z2997,Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u98 Z2161 98),Z3560⟩,⟨Z383,(R u18 Z1297 18),Z2369,Z3831⟩,⟨Z613,Z1620,Z2700,Z3952⟩,⟨Z785,(R u98 Z1942 98),(R u59 Z3079 59),Z4047⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1151 u31 31) u55 55),Z2235,Z3632⟩,⟨(R u1 Z423 1),(R u59 Z1361 59),Z2448,Z3881⟩,⟨Z645,(R u98 Z1742 98),Z2782,Z3972⟩,⟨Z818,Z2014,(R (R Z3225 u125 125) u128 128),(R Z4065 u96 96)⟩⟩,⟨⟨Z275,Z1190,(R (R Z2297 u47 47) u61 61),Z3690⟩,⟨Z498,(R (R u92 Z1443 92) u96 96),(R u115 Z2525 115),Z3916⟩,⟨Z700,(R u34 Z1814 34),(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨(R u82 Z903 82),Z2043,Z3359,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4120 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z982 18),(R (R Z2112 u97 97) u107 107),Z3495⟩,⟨Z334,Z1268,Z2344,Z3801⟩,⟨Z550,Z1504,Z2665,Z3938⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1900 u97 97),Z3010,Z4032⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,Z1046,(R u59 Z2184 59),Z3591⟩,⟨Z395,(R u92 (R u82 Z1316 82) 92),Z2375,Z3854⟩,⟨Z621,(R (R Z1630 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨Z791,(R u98 Z1950 98),(R u92 Z3113 92),Z4051⟩⟩,⟨⟨(R u1 Z212 1),Z1156,Z2261,Z3639⟩,⟨(R u65 Z443 65),(R u92 Z1375 92),(R (R Z2459 u47 47) u64 64),Z3899⟩,⟨Z652,Z1764,(R Z2802 u86 86),Z3977⟩,⟨(R Z828 u96 96),Z2018,Z3317,(R Z4070 u96 96)⟩⟩,⟨⟨Z300,Z1197,(R u111 Z2303 111),Z3733⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨Z705,(R u98 Z1836 98),Z2947,Z3997⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2053,Z3432,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4125,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),(R u34 Z2137 34),Z3505⟩,⟨Z345,Z1277,Z2357,Z3809⟩,⟨(R Z562 u107 107),Z1516,(R u115 Z2680 115),Z3942⟩,⟨Z777,(R u34 Z1910 34),(R u63 (R u59 Z3024 59) 63),Z4038⟩⟩,⟨⟨⟨Z173,Z4158,Z173,Z173⟩,Z1069,Z2223,Z3613⟩,⟨Z401,(R u92 (R u82 Z1325 82) 92),(R u127 (R u111 Z2416 111) 127),Z3864⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3962⟩,⟨Z795,(R (R Z1982 u47 47) u55 55),(R (R Z3198 u61 61) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z226 65),(R Z1178 u119 119),Z2267,Z3661⟩,⟨(R u65 Z450 65),(R u92 Z1424 92),(R u111 Z2463 111),(R Z3903 u96 96)⟩,⟨Z660,Z1779,(R (R Z2880 u55 55) u64 64),Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,Z3325,(R Z4075 u96 96)⟩⟩,⟨⟨Z314,Z1214,(R u111 Z2315 111),Z3739⟩,⟨Z519,Z1478,(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨Z717,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4002⟩,⟨Z949,Z2057,Z3451,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,Z2065,Z3463⟩,⟨Z323,(R (R Z1234 u86 86) u96 96),Z2332,Z3759⟩,⟨Z530,(R (R Z1496 u95 95) u125 125),(R u115 Z2630 115),Z3930⟩,⟨Z722,Z1867,Z2992,Z4016⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4133,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 (R u82 Z1010 82) 92),(R u98 Z2154 98),Z3540⟩,⟨Z378,Z1287,Z2365,Z3827⟩,⟨(R Z590 u28 28),(R (R Z1547 u86 86) u96 96),Z2692,Z3949⟩,⟨Z782,(R u98 Z1932 98),(R u59 (R Z3042 u51 51) 59),Z4043⟩⟩,⟨⟨⟨Z187,Z4163,Z187,Z187⟩,(R u18 Z1087 18),Z2230,Z3618⟩,⟨(R u1 Z408 1),(R u82 Z1334 82),(R u111 (R Z2430 u107 107) 111),Z3875⟩,⟨Z637,(R u98 Z1737 98),Z2778,Z3969⟩,⟨Z808,(R Z2007 u119 119),Z3221,Z4062⟩⟩,⟨⟨(R u65 Z238 65),Z1184,Z2276,Z3684⟩,⟨Z486,(R u92 Z1440 92),(R Z2487 u128 128),Z3911⟩,⟨Z692,(R u34 Z1811 34),Z2898,(R Z3987 u96 96)⟩,⟨(R u18 Z891 18),Z2034,Z3337,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4116 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,Z2096,Z3488⟩,⟨Z331,Z1262,Z2341,Z3764⟩,⟨Z543,Z1501,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3935⟩,⟨(R (R Z747 u31 31) u47 47),Z1881,Z2998,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,(R u59 Z2173 59),Z3572⟩,⟨Z391,(R u18 Z1305 18),Z2370,Z3832⟩,⟨Z618,(R (R Z1627 u28 28) u31 31),(R (R Z2721 u55 55) u61 61),Z3953⟩,⟨Z786,(R u98 Z1943 98),(R (R Z3097 u28 28) u64 64),Z4048⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1153 u31 31) u55 55),Z2236,Z3633⟩,⟨(R u65 Z437 65),(R (R Z1362 u28 28) u31 31),Z2453,Z3895⟩,⟨Z646,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2787,Z3973⟩,⟨Z821,Z2015,(R (R Z3226 u125 125) u128 128),(R Z4067 u96 96)⟩⟩,⟨⟨Z288,Z1191,(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨Z504,(R (R u92 Z1445 92) u96 96),(R Z2539 u97 97),Z3917⟩,⟨Z701,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z3994⟩,⟨(R u82 Z907 82),Z2047,Z3384,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4121 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z983 18),(R u34 Z2119 34),Z3496⟩,⟨Z340,Z1271,Z2345,Z3803⟩,⟨Z555,Z1510,(R Z2671 u51 51),Z3939⟩,⟨(R u111 Z757 111),(R Z1903 u97 97),Z3015,Z4034⟩⟩,⟨⟨⟨Z161,Z4149,Z161,Z161⟩,Z1063,(R u59 Z2186 59),Z3594⟩,⟨Z398,(R u82 Z1319 82),Z2376,Z3855⟩,⟨Z622,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2733,Z3958⟩,⟨Z792,Z1955,(R u92 Z3117 92),Z4053⟩⟩,⟨⟨(R u1 Z213 1),Z1158,Z2262,Z3641⟩,⟨(R u65 Z446 65),Z1381,(R (R Z2460 u47 47) u64 64),Z3900⟩,⟨Z654,(R Z1769 u51 51),(R Z2804 u86 86),Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,Z3318,(R Z4071 u96 96)⟩⟩,⟨⟨Z308,Z1199,(R u111 Z2306 111),Z3735⟩,⟨Z513,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨Z706,(R u98 Z1837 98),Z2948,Z3998⟩,⟨Z917,Z2054,Z3434,(R Z4103 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),(R u98 Z2145 98),Z3506⟩,⟨Z348,Z1280,Z2358,Z3816⟩,⟨(R Z563 u107 107),Z1532,(R u115 Z2681 115),Z3944⟩,⟨Z778,(R u34 Z1911 34),(R u63 (R u59 Z3025 59) 63),(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z176,Z4159,Z176,Z176⟩,(R Z1070 u86 86),Z2224,Z3614⟩,⟨Z402,(R u92 (R u82 Z1328 82) 92),(R u127 (R u111 Z2418 111) 127),Z3866⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨Z796,(R (R Z1983 u47 47) u55 55),(R (R Z3199 u61 61) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1179 u95 95) u119 119),Z2268,Z3665⟩,⟨(R u65 Z452 65),(R u92 Z1428 92),(R u111 Z2465 111),Z3906⟩,⟨Z663,(R u115 Z1791 115),(R (R Z2881 u55 55) u64 64),Z3983⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,Z3327,(R Z4076 u96 96)⟩⟩,⟨⟨Z315,Z1215,(R Z2327 u125 125),Z3741⟩,⟨Z522,Z1481,(R u98 (R u82 Z2586 82) 98),(R Z3925 u96 96)⟩,⟨Z718,Z1850,(R (R Z2961 u123 123) u125 125),Z4004⟩,⟨(R u115 Z950 115),Z2058,Z3452,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
