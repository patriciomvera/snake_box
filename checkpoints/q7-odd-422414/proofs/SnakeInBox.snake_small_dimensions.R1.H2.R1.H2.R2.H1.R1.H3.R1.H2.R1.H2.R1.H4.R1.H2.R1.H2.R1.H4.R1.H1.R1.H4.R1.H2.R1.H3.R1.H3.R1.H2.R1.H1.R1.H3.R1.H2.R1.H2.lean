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
private def s2087696 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 827456) (lf 155655) (lf 155655)) (lf 1008894837821505680) (lf 133605361361107) (lf 3350935)) (node (lf 43432789811215) (lf 62125695688745) (lf 1558296054712582170) (lf 3293511)) (node (lf 1237015) (lf 139100906021021) (lf 15101272273) (lf 3473789)) (node (lf 120409073868939) (lf 5436448843) (lf 132506990739632) (lf 119857371365406))) (node (node (node (lf 11208302727) (lf 119860592590926) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 14295916693) (lf 3375389)) (node (lf 96217938927759) (lf 102816619585683) (lf 68725718605909) (lf 3391835)) (node (lf 87421443301511) (lf 14228750536) (lf 15570878630) (lf 9664503824)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 68727329415221) (lf 16107044899))) (node (node (node (lf 109960827576454) (lf 123159932829786) (lf 109960827576454) (lf 109960827576454)) (lf 15771984011) (lf 5839052823) (lf 3309863)) (node (lf 114908697059469) (lf 12282388647) (lf 121510733389981) (lf 3178857)) (node (lf 119307280490633) (lf 5436416009) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 10671579279) (lf 62127843434573) (lf 942135) (lf 136351119769646))) (node (node (node (lf 11476787339) (lf 16912449637) (lf 11476787339) (lf 11476787339)) (lf 1062952877965000844) (lf 136904298930389) (lf 3506491)) (node (lf 10134659219) (lf 102816351084699) (lf 1794255) (lf 3506545)) (node (lf 50031738740763) (lf 58829979639883) (lf 16980484331) (lf 10469687324)) (node (lf 53328528777241) (lf 132505178595473) (lf 1711436585662906428) (lf 12482797626)))) (node (node (node (node (lf 1204359) (lf 16643981376) (lf 1204359) (lf 1204359)) (lf 352291) (lf 133055538421906) (lf 3547567)) (node (lf 43433863536651) (lf 35737416572945) (lf 14832853147) (lf 3342667)) (node (lf 30238650343447) (lf 175926223011872) (lf 1859683) (lf 85771570872336)) (node (lf 8043618172539877081226) (lf 7315529805) (lf 64329148424243) (lf 131951999451166))) (node (node (node (lf 13355835527) (lf 131955220676686) (lf 13355835527) (lf 13355835527)) (lf 7046766601) (lf 16443482325) (lf 3408159)) (node (lf 96217938911367) (lf 102266796662930) (lf 53332555767837) (lf 3539291)) (node (lf 100615985488007) (lf 12027628456416746422278) (lf 66528037642281) (lf 136349106503696)) (node (lf 8117414155484147122316) (lf 1504246261309063238) (lf 139104933028083) (lf 100067235512366))) (node (node (node (lf 1006739467) (lf 133055537627226) (lf 1006739467) (lf 1006739467)) (lf 129205167022219) (lf 48934106603545) (lf 3408175)) (node (lf 7674566190327676371080) (lf 16711606425) (lf 139103322218701) (lf 3359083)) (node (lf 14563877001) (lf 15638012103) (lf 129758144315562) (lf 131951596797976)) (node (lf 18144022470681) (lf 53331750412305) (lf 8121131097) (lf 12214362166))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417126) (lf 123709622395033) (lf 3408193)) (node (lf 10403111059) (lf 103366643761306) (lf 1843297) (lf 3342709)) (node (lf 87421711769747) (lf 99740291179273090748661770) (lf 16175177933) (lf 128653330300956)) (node (lf 35736342700049) (lf 132506252353737) (lf 139104664395965) (lf 123157785346106)))) (node (node (node (node (lf 1006706695) (lf 14630469699) (lf 1006706695) (lf 1006706695)) (lf 1315106070263562274) (lf 5704933397) (lf 3244303)) (node (lf 43433863667727) (lf 16174686383) (lf 14698569883) (lf 3490127)) (node (lf 30238650327059) (lf 614467) (lf 827491) (lf 100065222246416)) (node (lf 85837127663781805736230924) (lf 14027432139) (lf 134706483716275) (lf 11677319203))) (node (node (node (lf 7305658333200028598407) (lf 14630469718) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026554891) (lf 5973401683) (lf 3522847)) (node (lf 7600842271574581174410) (lf 7852171315) (lf 105181121531399715324264476) (lf 3408225)) (node (lf 48930482233367) (lf 13490512007) (lf 16175145161) (lf 10200834072)) (node (lf 1288047087694594070) (lf 14027448523) (lf 138555110105330) (lf 113261375242286))) (node (node (node (lf 2885902347) (lf 128657893703776) (lf 2885902347) (lf 2885902347)) (lf 1400973) (lf 48934106505241) (lf 3162419)) (node (lf 7674638256168252833928) (lf 1531963) (lf 139103053652125) (lf 3539307)) (node (lf 17044376608779) (lf 14027399305) (lf 62129722712141) (lf 86871887822876)) (node (lf 18144022437905) (lf 62128917192777) (lf 16712114409) (lf 123157516910646))) (node (node (node (lf 86321394720907) (lf 136355683172466) (lf 86321394720907) (lf 86321394720907)) (lf 96218744414351) (lf 1008925627771322520) (lf 3522881)) (node (lf 14161240211) (lf 35738222026781) (lf 1585320401323098192) (lf 3342711)) (node (lf 120407060603027) (lf 129206375243915) (lf 62129722499121) (lf 138548935098396)) (node (lf 88521357631641) (lf 8855446076609906966728) (lf 139104060407996) (lf 133053390143546)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 12282355879) (lf 7852433429) (lf 3424537)) (node (lf 113809185431691) (lf 1466419) (lf 53332555817045) (lf 3359063)) (node (lf 47832447049751) (lf 11953940565911115726914) (lf 15638225063) (lf 113259361976336)) (node (lf 121506572230797) (lf 14832771277) (lf 134156727894194) (lf 13825064995))) (node (node (node (lf 84122371432583) (lf 16107044950) (lf 84122371432583) (lf 84122371432583)) (lf 11745452171) (lf 5973401623) (lf 3309861)) (node (lf 26940249612303) (lf 1499191) (lf 123709890977949) (lf 3539297)) (node (lf 10268893333) (lf 5973286983) (lf 1925227) (lf 10201071640)) (node (lf 88521357615247) (lf 13893165199) (lf 991347) (lf 11677769774))) (node (node (node (lf 10403029131) (lf 138553498501216) (lf 10403029131) (lf 10403029131)) (lf 1941681) (lf 66526963769417) (lf 3424567)) (node (lf 3422740499) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3375473)) (node (lf 32437673615379) (lf 8560262142083443769480) (lf 139104396091627) (lf 102265050841116)) (node (lf 53328528793617) (lf 132505178595533) (lf 2072701) (lf 133053121708086))) (node (node (lf 10537279629) (lf 96768768655502) (lf 51133398278171) (lf 3227973)) (node (lf 117108525703317) (lf 68723839311925) (lf 12986944727638820388896) (lf 3219847)) (node (lf 102815008776339) (lf 1053962173398221003) (lf 1657386792259289136) (lf 10603724830)) (node (lf 123705863938201) (lf 50033618231379) (lf 3227907) (lf 13825065024))))) (node (node (node (node (node (lf 548871) (lf 15704342592) (lf 548871) (lf 548871)) (lf 1008894837821472912) (lf 133604958691475) (lf 3449251)) (node (lf 43433863553039) (lf 35737416622097) (lf 1558295504352788506) (lf 3342663)) (node (lf 17044108140563) (lf 16980091037) (lf 15101272225) (lf 3539325)) (node (lf 8043492070650799079562) (lf 6241755211) (lf 132506990543024) (lf 123155906297886))) (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (lf 7046766631) (lf 14832836821) (lf 3391773)) (node (lf 113811198713999) (lf 133603213631667) (lf 68725718605901) (lf 3440987)) (node (lf 100615985504407) (lf 1630279) (lf 15168225446) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 68727597867093) (lf 16241279011))) (node (node (node (lf 109961364447366) (lf 14630559834) (lf 109961364447366) (lf 109961364447366)) (lf 102816082649227) (lf 12617969311018801217558) (lf 3309867)) (node (lf 114908697059465) (lf 12282388631) (lf 139103053766813) (lf 3211625)) (node (lf 14563877013) (lf 7047159881) (lf 130307900137643) (lf 123155503644696)) (node (lf 10671546511) (lf 53331750412361) (lf 712759) (lf 138550143057966))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 123709622493337) (lf 3522875)) (node (lf 10403094675) (lf 846779546229620890) (lf 1794207) (lf 3539313)) (node (lf 50031738707987) (lf 50033081278475) (lf 15906726093) (lf 119857237147676)) (node (lf 35736342732817) (lf 132506252353741) (lf 1711436585126035516) (lf 113262180548666)))) (node (node (node (node (lf 1204363) (lf 16912449600) (lf 1204363) (lf 1204363)) (lf 417827) (lf 1744981) (lf 3383707)) (node (lf 25840603750407) (lf 62126769446953) (lf 121510733439179) (lf 3359055)) (node (lf 47830836387863) (lf 1441187618913386528) (lf 13060808269526108487714) (lf 86871082516496)) (node (lf 1286173) (lf 5436448781) (lf 7718330419) (lf 133051511095326))) (node (node (node (lf 11208417415) (lf 133054732320846) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 14832803989) (lf 3440927)) (node (lf 113811198697607) (lf 133053122240658) (lf 68725987057741) (lf 3244381)) (node (lf 819742003734659206) (lf 12027664485213765386246) (lf 13282160193960214593576) (lf 138548129792016)) (node (lf 8117414157133615890572) (lf 1504246261309063182) (lf 136905641320661) (lf 102266258800686))) (node (node (node (lf 1812062219) (lf 136354072559706) (lf 1812062219) (lf 1812062219)) (lf 1053944579064422538) (lf 53332287348809) (lf 3457327)) (node (lf 7674638247921714299016) (lf 1491096) (lf 123709890863261) (lf 3391851)) (node (lf 7969714099905612644488) (lf 13490512009) (lf 129207784521898) (lf 133051108442136)) (node (lf 18144022470673) (lf 62127843434513) (lf 8121032793) (lf 113261912113206))) (node (node (node (lf 7453250302387237781643) (lf 133057014022256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417102) (lf 136904298930329) (lf 3440961)) (node (lf 12013723795) (lf 102816283967642) (lf 53332555800657) (lf 3252619)) (node (lf 87421711769739) (lf 99740291233316286277107722) (lf 16980484301) (lf 131951865233436)) (node (lf 53328528744465) (lf 123709085524113) (lf 139104597410012) (lf 12483076154)))) (node (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 7852466261) (lf 3457297)) (node (lf 81605370651179753903570950) (lf 132503030849681) (lf 14698504347) (lf 3539279)) (node (lf 47830836371475) (lf 680003) (lf 860261) (lf 102264245534736)) (node (lf 121506840682651) (lf 14832738507) (lf 134706483585203) (lf 12214255651))) (node (node (node (lf 1122313) (lf 15033172054) (lf 1122313) (lf 1122313)) (lf 10994520702000933650442) (lf 48934106587159) (lf 3178789)) (node (lf 7600842271574581174406) (lf 4094074901) (lf 123709890978005) (lf 3473761)) (node (lf 10330573015638421454868) (lf 13893165191) (lf 16712016073) (lf 95667712540696)) (node (lf 1288047087694594062) (lf 114912858300559) (lf 136355885498580) (lf 11677646894))) (node (node (node (lf 5033385995) (lf 131956428636256) (lf 5033385995) (lf 5033385995)) (lf 1941675) (lf 66526426882073) (lf 3309875)) (node (lf 1543675923) (lf 33539064422427) (lf 8265136760400524181660) (lf 3244397)) (node (lf 32437673631771) (lf 15638143177) (lf 68727060930637) (lf 10469269532)) (node (lf 35736342749209) (lf 53331750363153) (lf 16712114393) (lf 12214640694))) (node (node (node (lf 9731940491) (lf 138554706460786) (lf 9731940491) (lf 9731940491)) (lf 96768768688294) (lf 1117015867454554264) (lf 3547567)) (node (lf 14161436819) (lf 68723839311931) (lf 1585320401323098144) (lf 3424633)) (node (lf 102814874558603) (lf 129207314800843) (lf 1657386792527921232) (lf 95668115193886)) (node (lf 88521357631633) (lf 8265082710607389065360) (lf 1139544861982818492) (lf 136351925076026)))) (node (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 14564368595) (lf 3522841)) (node (lf 87420906365063) (lf 32439284441139) (lf 53332555817037) (lf 3424599)) (node (lf 84023517546404981246148614) (lf 1679561) (lf 15235342503) (lf 9664380944)) (node (lf 121508719763613) (lf 15906513101) (lf 134156727763122) (lf 704547))) (node (node (node (lf 110510650499207) (lf 16241279062) (lf 110510650499207) (lf 110510650499207)) (lf 15772016811) (lf 5839151175) (lf 3326245)) (node (lf 44532435656719) (lf 3691405351) (lf 139103053766869) (lf 3162467)) (node (lf 88520954929289) (lf 7047028807) (lf 1630362445917470794) (lf 10201096216)) (node (lf 10805829787) (lf 936862535504150670) (lf 991319) (lf 128654538260526))) (node (node (node (lf 11476770955) (lf 16107044965) (lf 11476770955) (lf 11476770955)) (lf 1548429) (lf 53332287234073) (lf 3359035)) (node (lf 3422773267) (lf 1414162721943142426) (lf 1843419) (lf 3408241)) (node (lf 50029859659795) (lf 1663051) (lf 132507057873101) (lf 10469507100)) (node (lf 53330676293663) (lf 114912858316945) (lf 68726792364093) (lf 136351656640566))) (node (node (lf 112710479126669) (lf 96218677297294) (lf 50033349713947) (lf 3260741)) (node (lf 85772108734610) (lf 68723839311901) (lf 15101305049) (lf 3375485)) (node (lf 120407194820755) (lf 981897982156300426) (lf 132507057856721) (lf 10603749406)) (node (lf 123705863938193) (lf 63228026216531) (lf 3260675) (lf 704576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044928) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1008894837687255184) (lf 133605361344659) (lf 3482023)) (node (lf 25840603750411) (lf 62126769446959) (lf 14832853203) (lf 3162443)) (node (lf 47830433718291) (lf 35738221944865) (lf 15101206689) (lf 3383707)) (node (lf 8043618172539944263826) (lf 7315497035) (lf 132506722107568) (lf 10604027934))) (node (node (node (lf 10134610055) (lf 13825253454) (lf 10134610055) (lf 10134610055)) (lf 3288670217) (lf 16443449557) (lf 3490077)) (node (lf 96217938911371) (lf 133602945163411) (lf 68725718605853) (lf 3473755)) (node (lf 100615582834823) (lf 47834058006599) (lf 1908841) (lf 131951059927056)) (node (lf 8117414157133615939732) (lf 8707854109071898132620) (lf 68727597867061) (lf 16643981347))) (node (node (node (lf 109961364504713) (lf 128657491050586) (lf 109961364504713) (lf 109961364504713)) (lf 129205167055019) (lf 1777753) (lf 3326251)) (node (lf 114910844559501) (lf 12282290327) (lf 139103322218709) (lf 3309929)) (node (lf 10805780617) (lf 14027399367) (lf 129758144512202) (lf 10201374744)) (node (lf 720663361889681550) (lf 62127843434569) (lf 1684412238985347126) (lf 102266795671606))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 26941189349391) (lf 136903762026649) (lf 3350935)) (node (lf 12013707411) (lf 103366643826858) (lf 1695903) (lf 3277173)) (node (lf 50031738707979) (lf 58829174300683) (lf 139104396091597) (lf 123155772080156)) (node (lf 53328528777233) (lf 123709085556881) (lf 139104664527069) (lf 12482953274)))) (node (node (node (node (lf 9799024774) (lf 13825065027) (lf 9799024774) (lf 9799024774)) (lf 811043) (lf 5973385299) (lf 3178761)) (node (lf 43432789794823) (lf 62126769446929) (lf 121510733439131) (lf 3408207)) (node (lf 47830433718279) (lf 175926222913568) (lf 16309379299) (lf 9663963152)) (node (lf 85837127663781805736280084) (lf 7315628109) (lf 7718199347) (lf 136350046027806))) (node (node (node (lf 13355901063) (lf 136353267253326) (lf 13355901063) (lf 13355901063)) (lf 32438747488267) (lf 16443416725) (lf 3473695)) (node (lf 113811198828687) (lf 133053390676114) (lf 53332555702301) (lf 3318163)) (node (lf 1253401) (lf 13893181639) (lf 13282196222757233557544) (lf 85772107743256)) (node (lf 1302559) (lf 1504246261309030414) (lf 139104664576213) (lf 11677466670))) (node (node (node (lf 2885804043) (lf 138553095848026) (lf 2885804043) (lf 2885804043)) (lf 1450155) (lf 66526963769431) (lf 3506479)) (node (lf 7674638256168252850316) (lf 2031798) (lf 139103322218653) (lf 3457387)) (node (lf 1269787) (lf 14564335817) (lf 1941613) (lf 136349643374616)) (node (lf 35736342749213) (lf 62128917192781) (lf 1693419988130267224) (lf 12214517814))) (node (node (node (lf 1155085) (lf 136355548954736) (lf 1155085) (lf 1155085)) (lf 1360113478899384334) (lf 136903761928345) (lf 3473729)) (node (lf 14161207443) (lf 1548349) (lf 53332555800609) (lf 3277175)) (node (lf 102815008792731) (lf 129206509478091) (lf 1135039063399416012) (lf 133051376877596)) (node (lf 53330676293657) (lf 132505178546321) (lf 139104597409980) (lf 128655343566906)))) (node (node (node (node (lf 2617368583) (lf 15704342595) (lf 2617368583) (lf 2617368583)) (lf 10846928731713944436742) (lf 5973385237) (lf 3277079)) (node (lf 87420906365067) (lf 16174686353) (lf 990912328639266970) (lf 3211601)) (node (lf 30238650327047) (lf 811075) (lf 893029) (lf 9664200720)) (node (lf 86322065875085) (lf 15906480331) (lf 133605898215603) (lf 12482723875))) (node (node (node (lf 40134926082057) (lf 827478) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783047434250) (lf 5973401671) (lf 3195173)) (node (lf 7600842271574514024582) (lf 7852236853) (lf 123709890977997) (lf 3490145)) (node (lf 10330573015638421454856) (lf 113263121064070) (lf 136905372803273) (lf 100065759117336)) (node (lf 1288047087694561294) (lf 14027448519) (lf 138554908754132) (lf 119858445107246))) (node (node (node (lf 5033517067) (lf 133055940280416) (lf 5033517067) (lf 5033517067)) (lf 1548465) (lf 66526963769429) (lf 3326259)) (node (lf 1812111379) (lf 1414163272303001642) (lf 9298167940976811344028) (lf 3309933)) (node (lf 50029859676187) (lf 14564270217) (lf 13429734148749317144652) (lf 95667980976156)) (node (lf 53328528793625) (lf 62128917192721) (lf 16712016089) (lf 128655075131446))) (node (node (node (lf 10537246859) (lf 138555109113976) (lf 10537246859) (lf 10537246859)) (lf 792729753094504590) (lf 1117015867454455960) (lf 3178821)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 1585320401323032608) (lf 3449251)) (node (lf 120407060603019) (lf 129206509461643) (lf 1657386792527921200) (lf 100066161770526)) (node (lf 88521357598865) (lf 8855378520966094717072) (lf 3162371) (lf 138550948364346)))) (node (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 12282290311) (lf 14832804051) (lf 3244315)) (node (lf 96216999387271) (lf 63225878470707) (lf 68725987057755) (lf 3211609)) (node (lf 87421443301523) (lf 1745097) (lf 15571108038) (lf 119856431841296)) (node (lf 121506572181645) (lf 14027432077) (lf 133605831098546) (lf 14630469667))) (node (node (node (lf 110511187370119) (lf 16643981398) (lf 110511187370119) (lf 110511187370119)) (lf 12550758539) (lf 47834326425623) (lf 3162407)) (node (lf 82209907429036952849072136) (lf 3691307031) (lf 121510733455517) (lf 3309923)) (node (lf 10805780629) (lf 4899528713) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 10805829775) (lf 1712209) (lf 991287) (lf 131953073193006))) (node (node (node (lf 13624254603) (lf 16241279077) (lf 13624254603) (lf 13624254603)) (lf 1941693) (lf 66526963769369) (lf 3391803)) (node (lf 5570256915) (lf 103916399648939) (lf 1843407) (lf 3457393)) (node (lf 32437673615371) (lf 50033081294923) (lf 16175177963) (lf 10469531676)) (node (lf 18143888220177) (lf 132505178595529) (lf 1711436585663037532) (lf 138550679928886))) (node (node (lf 1171471) (lf 1450033) (lf 1558296054712647754) (lf 3293509)) (node (lf 116558434312338) (lf 12685107357) (lf 15101305041) (lf 3391869)) (node (lf 102815008776331) (lf 1053962173263995018) (lf 132506789224625) (lf 113260301500446)) (node (lf 123705863905425) (lf 50033618214931) (lf 3293443) (lf 14630469696))))) (node (node (node (node (node (lf 1138823) (lf 16241279040) (lf 1138823) (lf 1138823)) (lf 319523) (lf 119860996235410) (lf 3514795)) (node (lf 43432789794827) (lf 62125695688721) (lf 14832853195) (lf 3244363)) (node (lf 17044108140551) (lf 175926223011888) (lf 1013430876934635680) (lf 83572547584016)) (node (lf 8043618172539944263818) (lf 6241787981) (lf 1990771) (lf 128653464518686))) (node (node (node (lf 11208351879) (lf 128656685744206) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 14564368533) (lf 3359007)) (node (lf 113811198697611) (lf 133603213598867) (lf 68725987057749) (lf 3490139)) (node (lf 100615985488019) (lf 47834057990151) (lf 66528037642313) (lf 133050571571216)) (node (lf 8117414157133615939724) (lf 1695823) (lf 112434528969722038816768052) (lf 16912449571))) (node (node (node (lf 1138699) (lf 131956025983066) (lf 1138699) (lf 1138699)) (lf 129204361715851) (lf 53332287348821) (lf 3359023)) (node (lf 6493974569610265067656) (lf 100617260679318) (lf 123709890928797) (lf 3342697)) (node (lf 14563942553) (lf 14564270279) (lf 129758144512170) (lf 128653061865496)) (node (lf 1318945) (lf 62128917192783) (lf 2039929) (lf 12214337590))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 11142049619144025096206) (lf 136904298930377) (lf 3375425)) (node (lf 14161191059) (lf 103366643826842) (lf 123159933730974) (lf 3309941)) (node (lf 85232590957988797898440714) (lf 99739700883462732043010058) (lf 16980517101) (lf 10469810204)) (node (lf 53330676293661) (lf 132505178579089) (lf 139104664527037) (lf 119859250413626)))) (node (node (node (node (lf 1105927) (lf 704579) (lf 1105927) (lf 1105927)) (lf 434217) (lf 7852433491) (lf 3244301)) (node (lf 43433863536647) (lf 11879702673) (lf 14698569931) (lf 3457359)) (node (lf 47832447000599) (lf 581699) (lf 16242262243) (lf 95667175669776)) (node (lf 85837127663781805736280076) (lf 7315496973) (lf 134706483716307) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 138552290541646) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 9003002018649834406036) (lf 3490079)) (node (lf 7600770206283894702214) (lf 4094074931) (lf 68725987057693) (lf 3375457)) (node (lf 48929945346069) (lf 113812943986823) (lf 16712081641) (lf 86871619387416)) (node (lf 17044242358287) (lf 1504245711217672206) (lf 139104933028053) (lf 11677491246))) (node (node (node (lf 5033287691) (lf 15033213024) (lf 5033287691) (lf 5033287691)) (lf 1548459) (lf 53332287348761) (lf 3522863)) (node (lf 7674638256168252850312) (lf 2031768) (lf 139103053717661) (lf 3506539)) (node (lf 17044376608787) (lf 15638077641) (lf 68727060930667) (lf 138548666662936)) (node (lf 53328528793629) (lf 53331750395921) (lf 136905641238745) (lf 119858981978166))) (node (node (node (lf 1207006482650996746) (lf 138554572243056) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 1360112928808026126) (lf 1117015867454554312) (lf 3506497)) (node (lf 12013756563) (lf 35738222026805) (lf 53332287299617) (lf 3309943)) (node (lf 102814874558611) (lf 129207314784459) (lf 1974385) (lf 136349911810076)) (node (lf 53330676293649) (lf 132506252353681) (lf 139104597278908) (lf 131953878499386)))) (node (node (node (node (lf 4764852231) (lf 16107044931) (lf 4764852231) (lf 4764852231)) (lf 100617059360903) (lf 6241820693) (lf 3375385)) (node (lf 96216999387275) (lf 131953275027600) (lf 1810525) (lf 3162451)) (node (lf 47830836371463) (lf 696393) (lf 958565) (lf 9664225296)) (node (lf 121506572230805) (lf 13758980237) (lf 134156727894226) (lf 524323))) (node (node (node (lf 9740205152083120300038) (lf 15704342614) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12550791339) (lf 48934106488855) (lf 3260709)) (node (lf 1187857) (lf 7852171285) (lf 139103322218715) (lf 3514795)) (node (lf 10330573015638421438472) (lf 1646665) (lf 136355549880520) (lf 102264782405656)) (node (lf 1288046537603203086) (lf 114912858267791) (lf 138555110105300) (lf 123156980039726))) (node (node (node (lf 9597722763) (lf 136354475212896) (lf 9597722763) (lf 9597722763)) (lf 1450125) (lf 53332287332377) (lf 3359031)) (node (lf 1812127763) (lf 1414163272303001626) (lf 9298167940976811278492) (lf 3285391)) (node (lf 50031738724379) (lf 15638012041) (lf 13429788191944845590604) (lf 100066027552796)) (node (lf 35736342749201) (lf 101553901283135817486237712) (lf 136905574121688) (lf 131953610063926))) (node (node (lf 13758472331) (lf 96768768688270) (lf 1794139) (lf 3195205)) (node (lf 86321931657363) (lf 68723570860061) (lf 1585320401054597152) (lf 3187075)) (node (lf 120409073885339) (lf 129207314768011) (lf 1657386792527724592) (lf 102265185058846)) (node (lf 88521223381137) (lf 1728595) (lf 3187075) (lf 548928)))) (node (node (node (node (lf 10134560903) (lf 13825130574) (lf 10134560903) (lf 10134560903)) (lf 100067236438150) (lf 16443416787) (lf 3277083)) (node (lf 113809185431687) (lf 92487031301390908245950482) (lf 53332555816989) (lf 3359067)) (node (lf 100615582834835) (lf 1745101) (lf 15571108006) (lf 123154966773776)) (node (lf 121508719730837) (lf 15906611405) (lf 2007157) (lf 15033172003))) (node (node (node (lf 110511187435657) (lf 16912449622) (lf 110511187435657) (lf 110511187435657)) (lf 15772115115) (lf 5839151127) (lf 3211559)) (node (lf 97316511015053) (lf 1396146124410372118) (lf 139103053766861) (lf 3342691)) (node (lf 10268876937) (lf 5973352521) (lf 1630362445917274154) (lf 10201251864)) (node (lf 10671579287) (lf 53331750412365) (lf 942167) (lf 133052584837166))) (node (node (node (lf 10403045515) (lf 16643981413) (lf 10403045515) (lf 10403045515)) (lf 1941645) (lf 103972048106303450790821912) (lf 3473723)) (node (lf 5570453523) (lf 103916399648923) (lf 1843359) (lf 3482023)) (node (lf 50029859659787) (lf 58829979623499) (lf 139104127639757) (lf 113260167282716)) (node (lf 35736342732825) (lf 114912858284177) (lf 1711436585663037500) (lf 12482773050))) (node (node (lf 25840603766799) (lf 35737416622121) (lf 1558296054712647706) (lf 3342661)) (node (lf 116558702747794) (lf 16980091067) (lf 15101304993) (lf 3416479)) (node (lf 120409073868947) (lf 1053962173398212746) (lf 132506990739664) (lf 10603905054)) (node (lf 1008894837821505688) (lf 102158438002440724053245970) (lf 3326211) (lf 15033172032))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21de143828d0f59 0x21dc38782850e29 0x21e61e383a890ef 0x189a43dc34d0641) (w 0x21fe333887d8e0a 0xc2a440c7050ccd 0x5840d8488390fe 0x1e343f981db110b)) (q (w 0x182433848879096 0x19ba445c30d1113 0x2236317830d0c0e 0x1bca447c14d05cd) (w 0x143428e46f38dea 0x224e38286469123 0x1aba44ac1db09ed 0x1c1432d489790fa))) (q (q (w 0x19f435686389133 0x191a44dc3190422 0x1c1436c489d9102 0x22862dd8866913f) (w 0x1b4a318c6090c61 0xc642ab86790dd6 0x1b4e122827a8aaf 0x534451c22b05d1)) (q (w 0x189c32381b304d6 0x224c36c48a58c16 0x22a60a682e8914f 0x18b2455c2850619) (w 0x1daa456c64b0dbe 0x16ec43648af85e2 0x22ce2dd88569163 0x202245ac213058d)))) (q (q (q (w 0x5840d948b78b76 0x1eca45dc1db1173 0x1f6a45ec7c10b76 0x1f3245fc5bb0b86) (w 0x230645f883d0b7a 0x1ddc461c22f04d5 0x75c38f48c58ee6 0x199c18648c783b6)) (q (w 0x232e153800c9193 0xa7c31986f70ca1 0xbcc18346518422 0x169417a85de919b) (w 0xa042948574919f 0x234601080428503 0x157413b80630a91 0x223a469c23b0522))) (q (q (w 0xc240d988d585da 0x182c30286670c5a 0x17b246bc6470c96 0x199a46cc24f04a6) (w 0xc2416a88db9132 0x15fa46ec1db05e6 0x86428f48df8ab2 0x238e2d4859a91c3)) (q (w 0x2396185887f0369 0x239e40583010fbd 0x23a637e86ff0d61 0x1bea475c5350bad) (w 0x170c3e348ed8c16 0x23c62e1883e91df 0x1adc35a48f38fba 0x13d447bc66f11eb))))) (q (q (q (q (w 0x1a3a47dc30b11f3 0x191c136468f8dbe 0xeb2323c6670c16 0x1abc305c60b0d16) (w 0x1a4635b869091fb 0x180c32c48ff8c9a 0x1e342de87748c07 0x189e47686268cb3)) (q (w 0x19a2480c89709e9 0xc2c481c6fd0dfe 0x181c35a84f4920b 0x181c337830a920f) (w 0x1c1434f49098d6a 0x1982486c6af1217 0x1bfc32e490f8c0e 0x1a9a489c6291223))) (q (q (w 0x242c37d490f921e 0x20c42e187ce922b 0x13242628320922f 0x246e2df877e9233) (w 0x864139491d8f16 0x248626e881e923f 0x612325c6050c95 0x195a0c2c1870016)) (q (w 0xa6416b41878e0a 0x1a6e37a869a8caf 0x21d234cc7050d31 0x1b8a491c83f0b76) (w 0x19c633885790c12 0x1dfa492c8ef0ff5 0x24a63ba89278b86 0x1f72327c6090c9d)))) (q (q (q (w 0x864163492b8b86 0x24be25f8320925b 0x18ba37ec6ff0df9 0x22cc41946078c0e) (w 0x22ce33a83188c5f 0x24c63f285bb0fe5 0x24ce3bf85bb0f19 0x18ea49ac46b1181)) (q (w 0x9ea300c2110c02 0xb04006863b80be 0x8dc17482e501de 0xb9c03282e4926f) (w 0x24ee44986ae9273 0x1522305c60b0ccd 0x16fc403493d848a 0x21524a0c7fb127f))) (q (q (w 0x170c3e849438b7e 0x16624a3c833128b 0x23b434549498b52 0x252e286854691db) (w 0x1abc4a6c7050d15 0x254637f86a0929f 0x11fa4a9c50d0b39 0x16a42eb495587f6)) (q (w 0x2566347862c92af 0x14bc41c495b875a 0x257e2b2858292bb 0x67e215819f01fd) (w 0x14824b0c95b0369 0x86413d49638432 0xbcc178877092cb 0x1d5417d87c292cf)))))) (q (q (q (q (q (w 0x25ae44681b492d3 0x18ee121863b05d1 0x25b63b281551081 0x15fa4b7c24304ed) (w 0xd4c2c249718ad2 0x181436e4973869a 0x19c2a4850e92eb 0x1ecc22687c092ef)) (q (w 0x2164252884092f3 0x9742a4497b8eca 0x1c14364497d849e 0x2606141830c92ff) (w 0x15d24c1c6470619 0x227c3644985914e 0xc2444086c8930f 0x262648183088d93))) (q (q (w 0xb5a4c5c6670611 0x263e184898d91b6 0x18cc4c8c6f70be9 0xc2a4c9c211000a) (w 0x124cac26b113a 0x1b6a2fac5f70bea 0x167c2ef45f78dfa 0x265e37f86488db7)) (q (w 0x236c16c49998cba 0x1fcc11787c091b7 0x266e17688a28f83 0x198a4cec3dd0641) (w 0x226437d46098c12 0x194033854a8cc7 0x268617d87fe933f 0x16042c1834f07e5)))) (q (q (q (w 0x184031854a9347 0x1a2e44f868a934b 0x1814336489f8af2 0x1b7618686058dba) (w 0x24ba4d3c5590bd5 0x1b7c366492f8976 0x9da4d5c65f1353 0xb5a4d6c24f04aa)) (q (w 0x8bc29f49af853a 0x14fc4d582d89363 0x26ce37f86ca9357 0x15fa4dac54d0be1) (w 0x229c13549b78a62 0x1b2e4cb86ca914f 0x1a5a4cbc4290be1 0x1a1234bc6750dee))) (q (q (w 0xd9c33a86858dee 0x16bc2f749b98632 0x1ef414187249377 0x26fe1318285137b) (w 0x178a4dec8771379 0x153c2bb49c18a9e 0x26164c2826c9387 0x1d6a25ac4b50641)) (q (w 0x119c19049c585ee 0x272614c82c6938f 0xc824e5c5491005 0x16d42eb49cd883a) (w 0x12ce25984b48b6b 0x12d6292859f0bad 0xc6400289910ce9 0x273e1f483209323))))) (q (q (q (q (w 0xbaa4e8c2a3058d 0x55c3b049d38546 0x242427949d59062 0x135418f84d69213) (w 0x135e1ea84f689ab 0x165a4ebc6b70dc1 0x1fc38849d98852 0xe8406549db8f52)) (q (w 0x225c27943a18732 0x6c24efc1b113bb 0xa8c2ce49e18216 0x279637f862893c7) (w 0x75c16b89130365 0xd8c4c849e785e6 0xd1429049e986ba 0x14342cb49eb869e))) (q (q (w 0x244e48982d893db 0xc224f7c25d0bd5 0x153c29d49f185f6 0x8c1a5804293e7) (w 0x27de297858493eb 0x1a824fcc43909e5 0x120444286a193ca 0xfe44c849e582c2)) (q (w 0x118c19043fd87fa 0x11844e3446988d2 0x273e1f189ce938f 0x27ee1b081550901) (w 0x16144fec2590afd 0x1b3436f86a493ff 0xd842a0847d0d9b 0x280e11c800c9403)))) (q (q (q (w 0x225c27b4a058436 0xf24504c1b3140f 0x54c0d84a0b8102 0x1c1c0e5872c941b) (w 0x33400e8042941f 0x12742404a1181a2 0x11fc48684f29427 0x17fc3328688942b)) (q (w 0x1ad2344c00506d2 0xa8c2cc46b593ae 0x285e2b085b693af 0x167450cc2c1043d) (w 0xc741a484070a3e 0x14da50dc50d066a 0x166250ec5ab0aba 0x28761908a1d0582))) (q (q (w 0x14cc2038a170b2d 0x148c10f8a1d063a 0xdc450d850d0a3a 0x152c2a3837506ee) (w 0x1eb21b8c00b0a1a 0x7d40e24a1b83b6 0x253c1d44a1d812a 0x6c2510c4f7143f)) (q (w 0xf1c2b94a23940e 0x289e1e184f6944b 0xc62514c3010ea9 0x240c2f1467f8cfe) (w 0xbcc0f683091457 0x13d2517c7ab145b 0x9244654a31877a 0x225e44b81b09467))))))) (q (q (q (q (q (q (w 0x28d635c888913e1 0xbdc16b4a3789e6 0x15cc35a84f09473 0xbdc17287aa9477) (w 0x16ac45e4a3d85da 0x1c3a51fc50d0b2e 0x2e40e3827d019a 0xf1c2bb40b980fa)) (q (w 0x290e2b183209483 0x243427a4a45947e 0x29261648732948f 0x6c2525c2e90f55) (w 0x7f43994a4d8232 0x1aec37b8674949f 0xb416346758632 0x28bc39946bb8a46))) (q (q (w 0x166416482a30f5a 0x170c3d48a43083e 0x29142a6849d0f66 0x10045214a2f8a1a) (w 0x27bc2f74a51948a 0x16a4190841d14a7 0x1c19a4a558abe 0x152c2918a5786f6)) (q (w 0x107c2cc82530582 0x170c3d48a43063e 0x294428684dd0f66 0x29243d44a43948a) (w 0x29662e18a49889e 0x1f0c5218a2f0f6d 0x291452887b514aa 0x19e633c8318945f)))) (q (q (q (w 0x290e2cc80f3080d 0x291628f802f0669 0x29562928a518a3a 0x22f252dc3330a45) (w 0x14dc28e4a2f945e 0x297e29785d694bb 0x1522530c5a90bd5 0xb6a531c22b06b6)) (q (w 0xe40644a6582c2 0x29a60fd870e94cf 0x1202535c2c908e1 0x29a42834a6d82c2) (w 0xc62534c3bd0796 0x14242cb467d8cfa 0x29c62db859694df 0x13d2539c3e70b05))) (q (q (w 0x2041d58a75929e 0x1eaa53bc3c903b2 0x28a60b081551452 0x13da34bc6970631) (w 0x1adc35348fd91fa 0x1a7e440869e8d4f 0x12ec2f548818612 0x1514034837a8977)) (q (w 0x13142f54a798a8e 0x1f0a53ec5ad14f7 0x29fe24b849d0bd6 0xdea540c9190bd5) (w 0xc7c26e806909b6 0x14bc52789bc9507 0x199c314830b13c2 0x196c32e87050dfe))))) (q (q (q (q (w 0x1eb40b082f305b6 0x141c11f81c70f56 0x1ecc52887730b9e 0x17c43e18a7109be) (w 0xe4c1b683910f6a 0x8ac541832106de 0x151412785970532 0x28bc4a5850d0b3a)) (q (w 0xb5433185e08cb7 0x8fc3d587ad05e6 0x127414c859f0456 0x93c2cb85f10f86) (w 0x196c3db894b0b3a 0xc841b787b50726 0x28bc2868545147e 0x1976297857e8cb7))) (q (q (w 0x6ca331c0810365 0x22d2382c08112b6 0x39407f48b58202 0x8d6104823492b7) (w 0xcaa295c5130a55 0xc441b5432b861e 0xda6188836886d7 0x14b21b3c31106cd)) (q (w 0x145c2d3452d8a26 0xa7e105829e8b4f 0xffa2aac5150aa9 0x82411943ff8626) (w 0x81e10382148413 0x142a10ac30f0651 0x82c328420d841a 0xca618886888467)))) (q (q (q (w 0xff2285c31113d1 0x17f400243fd8626 0x17fe2ff80048bfb 0x122fcc5f90009) (w 0x18cc10840058bf6 0x18ce31a82108bf7 0x84231ac6370421 0x19dc18c42118c72)) (q (w 0xc6633d83188c6f 0x171231cc6ed0b89 0x1bc42e246518dde 0x188e37f86228b8b) (w 0x184a30cc6f50c31 0x1adc31246138dbe 0x186e339861a8c4b 0x18ca31ec6f70c79))) (q (q (w 0x1be431b46338df2 0x17e637585f88c6f 0x12339c6eb0cf1 0x1b5c31a40058dae) (w 0xc6636b83188c6b 0x17f233bc6ad0d01 0x1ab433e45fd8d5a 0x191633286448cf3)) (q (w 0x17fa32ac6650ca9 0xc5410645ff8cca 0x1944bb420d8a22 0x19ee0ec8a0a8ccb) (w 0x17c233ec21d0551 0x16642e885b7049e 0xc7c1c9840701e6 0x137426d8a5106f6)))))) (q (q (q (q (q (w 0x14344a5854500d2 0x1a32340ca2f0cb6 0x244416b468992a2 0x1ade0ab8a388d5b) (w 0xc2236bc2c30551 0x93c17346df85e2 0x1bb607886eb85d6 0x5544fd86a113c1)) (q (w 0x1a840d946ef8e66 0xa7c2fe86528de3 0x1bde0b681a48deb 0x2932356c6ad0c51) (w 0x10744ec46f982aa 0x166420f859c8dff 0x132c4fd875492ef 0x1dcc26e87b1092e))) (q (q (w 0x276626d87b509be 0xebc4f4c9590365 0x28e64e388bc9417 0x17ba51fc6a10905) (w 0x29ee53d8a4f84ba 0x68a541c16d05cd 0x44c2ff4a8580b6 0xff2543c1b5022e)) (q (w 0x24542404a89822e 0xbdc25281570bc6 0x2a362d58a5e9517 0x18141854a8f917a) (w 0x149c44d4a9185e6 0x1b344f945278a52 0x1bfc3aa850913f6 0x14a61b08497098e)))) (q (q (q (w 0x1ea44bb82c10a45 0x27cc2e183230a12 0x1b644a6897f0752 0x16ac2eb85250ae6) (w 0x1ef42a787b3117a 0x12943774a938f76 0x1c3c3aa81c703fa 0xef41e58a690a0e)) (q (w 0xc843de85291526 0xd8426f87730f66 0x136c3da84dd0f62 0x27ea294c6810f76) (w 0x2a3c29446ef894a 0xfdc53745298642 0x29ea537c4830a76 0x14a43e189190b5a))) (q (q (w 0xc2a294ca390642 0xa8c51e4a399456 0x170c2f1822b0f52 0x26a437d87ab0a7e) (w 0x28f6352890b1516 0x125c26589d90eaa 0x13743d883610f66 0x129451e89fa93b3)) (q (w 0x142452a4a3d86c2 0x26cc36c89f30ae6 0x29562a7868d129a 0x1c3c1f281fb0a0d) (w 0x29a452a83ab0102 0x153c4ec8a3d0eaa 0x137c3b987b30a52 0x1eec26e87b106c2))))) (q (q (q (q (w 0x14bc45e49d98d02 0x29a61f189ff14ab 0x28f42a68a550afd 0x27f44fb4a558f66) (w 0x29a43de49fd8a5e 0x27ca4ecc52913b2 0x17fc35f4a698a12 0x1b342414a7b841a)) (q (w 0x2a3e0a681a68d9b 0x9f41854a9385da 0x1c3c176807b019a 0x53403e808105ce) (w 0x222431889e1036a 0x166254ac1d30216 0x27cc2848a510b9e 0x1ecc1518a950da2))) (q (q (w 0x21f44c54a958f62 0x2a661798885152f 0x170c3d48a950f56 0x1ccc08587ad03a6) (w 0x28f43aa88bd08d6 0x1ecc3d8877306c2 0x137426f85010a06 0x1eec29487bd0a9e)) (q (w 0x166a51ec9d90d02 0x84c2904a9587ee 0x278254dc3230a4a 0x2224318830b1526) (w 0x14240e9853b0da2 0x9f4399854d0746 0x27dc235857f14a2 0x1d543d688bd0a5e)))) (q (q (q (w 0x1ec43b9836114aa 0x137c28184fb0f66 0x276451e83e309ba 0x140e34087bb0a52) (w 0xeaa4ecca970361 0x28f604089e993d2 0x27a604083cb13d1 0x199c485897f14dd)) (q (w 0x153417685e70612 0x29560aa89e08bcf 0x1ccc3d681d30bcd 0x1ec41b0850708d6) (w 0xe6c34087bb09ba 0x1dcc2d485ef1452 0x132445e8a6109be 0x29be28187c30a52))) (q (q (w 0x29bc0e385e70f59 0x16a453085ef1452 0x1ec43b98361117a 0x1f0c26484dd09be) (w 0x14a434087bb0a06 0x153413e8a388a07 0x14a6297857f0b0a 0x1eaa2f3c9b30a75)) (q (w 0xc243aa82f302ee 0x136c3da468193e2 0x118454645038a06 0x29be37e85e09473) (w 0xc22549c68908f9 0x23b41d44a9d9112 0x23b62a783610bba 0x1eca2f3c5e70d19)))))))) (q (q (q (q (q (q (q (w 0x140c54fc7bf0b7e 0x2a8e350847e9543 0x11fa552c68f075d 0x16262f086b70b12) (w 0x1ade2b9868b0751 0x1782553c0f90349 0x152a482c2fb120a 0x9c0064aa984a6)) (q (w 0x155433c86d49557 0x1b5637e85de8aab 0x17aa556c54f0ae5 0x6c2557c5af0ac2) (w 0x16bc5294ab1829a 0x2ad62978a509567 0x162255bc55d0b01 0xc322c4c4a502ae))) (q (q (w 0x129423f46718ce2 0x38c07e4ab982aa 0x17aa55dc1ab034e 0x79c4844abd8b66) (w 0x1d5413e87ad157f 0xe6426882ed0b06 0x2b062b285eb0bda 0x11f21ffc69707fd)) (q (w 0x5c195469786c2 0x2b0e1e383ab10f2 0x2b1626784d10641 0xd6c23e4ac78be2) (w 0x196c28683f70a8a 0x179e10685e69593 0xc22565c22b1295 0x153c2ee4acd83da)))) (q (q (q (w 0x2b461fb847e959f 0x2b4e1a483450afd 0x2b562c1834f0b01 0x2b5e13e830d0f59) (w 0x29c256cc27d0619 0x37453d4adb8a1a 0x11f429d804b002e 0xea400bc3ab0902)) (q (w 0x1abc4a6890b12fe 0x1eaa06ec36109e2 0x14342a248a39146 0xe1c1c183a894f7) (w 0xc84200865a95bb 0xe341c1853a95bf 0x1b1e30086c695c3 0x13ca56fc36f15bd))) (q (q (w 0x2b962f08ae391d2 0x2b9e18488f709e5 0xeaa574ca9d0d71 0x2bb603e8aeb86b6) (w 0x1434554caa914f5 0x874198852295df 0x2bc628682a5001a 0x2bce29183490a3d)) (q (w 0x2afa57ac17705cd 0xe4c53c4abf85e2 0x6c257bc50d14f6 0x5cc1744af99202) (w 0x101a57ec24915f7 0x1bb257fc37b0016 0x22443dd46ed81e6 0x1c3c04083ab06c2))))) (q (q (q (q (w 0xef41f5834f068a 0x2c0e11f82e89603 0x27fa2a9c5530ae5 0x14c446f4b058a62) (w 0x2c065808502960f 0x6c2584c9590755 0x12f41904aa39546 0x2ba427a4b0b8982)) (q (w 0x14a629483bd15d3 0x13d4586c8e90bc5 0x87a587c4af05ee 0x2c4628f851d005e) (w 0xfca156c2ad058d 0x2c4e2c0857f052a 0x147258ac5350641 0xd1c5284b178a66))) (q (q (w 0x11941904b198a3a 0x10a42da446d88da 0x21ea58dc52f14be 0x16d243dc4230732) (w 0x15fa58ec31d0a6a 0x2b5c56a4b1f8ab6 0x2c86179830895af 0x2c62591c2f30615)) (q (w 0x17f43204b258a5e 0x158417f85f0964f 0xba407782aa9653 0x16d2596c2e51657) (w 0x1472597c31d069e 0xa841634b318a4a 0x2cd61de89f69667 0x25d42ee84b50ae5)))) (q (q (q (w 0x12d635886fd0d66 0x158459bc3030be1 0x2a8618e8aa09673 0x237a548ca910af1) (w 0xef44834b3b939e 0x2cf625a84f4920f 0x242259fc56b0be1 0xc0c2f74b4185e6)) (q (w 0x2d0e24b849f0eaa 0x13c258fc9cf163d 0x1ef44a883c70d62 0x2d16517852f1592) (w 0x2d1e1a98445093a 0x2d1c3da836f14f5 0x196c517841b0642 0x143458c4b4786a6))) (q (q (w 0x2a7c1d38b471693 0x2e427a4b47917a 0x25d435883ab0af2 0x25441cb83910d1e) (w 0xf1c1ad8a790d4a 0x1ef45778a2f1592 0xe9c286852f0a66 0x14943e1849d08ee)) (q (w 0x2d2e1de85828173 0x2e654f80b91179 0xb924c4c9890bc1 0x1eac5a6c2a3047e) (w 0x7b44c482ed05e6 0x2d3e16487ad0e66 0x167c5a7850d1621 0x22f424e80b90bae)))))) (q (q (q (q (q (w 0x2e63e18b47153e 0x2b7e2998adf15dd 0x123c00682410a95 0x2d1e160859d080a) (w 0x2d1a5a7c4050b39 0x1ea4286851f043a 0x1ed456f87b30b86 0x2a7c3db88bd0172)) (q (w 0x28bc53f8b448173 0xe9c5a4844506a6 0x2bdc5304a7f8b52 0x29fc2eb8533145e) (w 0x16a43db83a708ee 0x28bc4978a6094ff 0xd1c1a9889095bf 0x2d1e29985d6968b))) (q (q (w 0x29fc3da8adf168a 0x22f454f80b90b52 0xf1c2a78a3a8173 0xf1c2a780dc9477) (w 0xbcc29440dd893a 0xa8c54a847c94ff 0xbcc35787ab1216 0x1ccc0f6852909e6)) (q (w 0x22f454f82c90f5a 0xd345824adf893a 0xd842e98ade9693 0x3743de85c30f52) (w 0x1e442c387bb088a 0x1ecc45e8a9f0f5e 0x3763db80b90f86 0xc2456fc8f709ed)))) (q (q (q (w 0x2d4e21d847c96a3 0x1abc4a6890b10f2 0x2d0c5aac3c709e2 0x2c4a5abc52f0f7a) (w 0x2b042b3888915ae 0x2d5427987bd0d72 0x1ccc3d681ed074e 0xd842228b570592)) (q (w 0x22f454f85a90f76 0x3743d985c30f52 0x16a45a187b70172 0x1edc45e8a9f01ba) (w 0x2b061de89fe81bb 0x153c5aa84350d6d 0x149429787bd078e 0x223a35bc49d06c2))) (q (q (w 0x242c3d584810546 0x262435782ed05e6 0x1eb422781ed09e6 0x175c2cf82c90e66) (w 0x223e24e88bd153e 0x2a4e2188a9310f1 0x170c3d486b7111d 0xd8445e87c30f66)) (q (w 0x29245ab46b78f76 0x16a42eb87b30b86 0x2a7c1b080dd0d6e 0x2e43dd87b7117a) (w 0x169c18b852c81bb 0x18d431986e50d86 0x178c11382b5062f 0x25d437e85770bba))))) (q (q (q (q (w 0x28ec27886b30d62 0x1ade2c383c70a9e 0x1ada447c1090361 0x2bd235bc4450b8e) (w 0xbcc4b487ab0546 0x1eb40f6852905da 0x2a7c45e82c90e66 0x1ee435b87bd0f86)) (q (w 0x170c3d48a9f0f22 0x3743da87b30f86 0x22f43db80b90f76 0x7fc0dc8a4a8d6f) (w 0x26f406580d105e2 0x159c12f83550eaa 0x17b449784c310f6 0xc2413e82ed0bde))) (q (q (w 0x13cc35c8889061a 0x1ccc3d681ed11b2 0x1ea435b85a90592 0x1edc45e87b30b86) (w 0x111454f80dd0f6a 0xd5633a820c8373 0x1eac0f682f316a1 0xb2415187330f5a)) (q (w 0x174c45e8a9f0b36 0x1ecc2e187a9088a 0x1edc1e388bd0ceb 0xbcc1b282088d6f) (w 0x25fc18489f30a7a 0x1ae4357820d1112 0x19e427b86450d7a 0x1eb419b81ed0cfe)))) (q (q (q (w 0x1ee4164873308e2 0x129c22285870f5e 0x1ecc2e187a90956 0xf1c45e8a9f0372) (w 0x2e43dd854f0f6e 0x13da104c6b70836 0x19d43db436583da 0x1ef42978ac1117a)) (q (w 0x11c645e87c30412 0x2d24238841b14d5 0x170c3d482090f7a 0x82645e87c30f66) (w 0x16a4238ca4f14c1 0x6e424b82090c8b 0xd920dcca9f117a 0xb2439987ad089e))) (q (q (w 0x15cc37088f50413 0x1ef41e385250a9e 0xb9a1b2c8bd0a5e 0x1ade3d586758546) (w 0xc2434082ed05e6 0x1eb435c81ed1112 0x22f416482090e66 0x1ea41e38209953e)) (q (w 0x1a063e187b30b86 0x1a043de8ac10411 0x1ecc2e187a906ca 0x11c2104c7bb0f86) (w 0x16a42eb8533125e 0x3743da81b90412 0x1edc45e8a9f0172 0x3761e38aac8173))))))) (q (q (q (q (q (q (w 0x17b20dcc079018d 0x290c2cb42098ace 0x2e4299850286cb 0xdc2238c8bd153e) (w 0xcc453c837b0a86 0xe9c448850d15de 0x2a7c05c85030636 0x242c4bf801686e3)) (q (w 0x23b42ee86fb129a 0xdc43dd854f06c2 0x1f0c2c387910f5e 0x119c23885d70b3e) (w 0x22f405c8a9f0a06 0x5e05c84db0f6a 0x18c02e82590195 0x2bbc1a58a7906f6))) (q (q (w 0x1a0618d88910a1a 0x11f44f983f906a9 0x177437d890b12fe 0x1a043dd854f06c2) (w 0x161c1d387af0f72 0x175c2cf87c3066e 0x119c23887b30f6a 0x22f454f80b90a06)) (q (w 0xf2c38783c1077a 0x5e05c84db002e 0x1ef41aac9cf1609 0x2a7c2818aa1002e) (w 0x11c41b840178172 0x11c6085896a86e3 0x1ccc3d688770102 0x71c0fd81f90e1e)))) (q (q (q (w 0x141c2f38b008d03 0x137c3d987730d02 0xdc43dd854f06c2 0x125c45e84670b0e) (w 0x19e435e84a50eaa 0xcdc3d787b90942 0x128c54f80b90a06 0x5e00b87c30f6a)) (q (w 0x273c1b8c53513fd 0x5a251c5031542 0x2a7c25187bd09b6 0x2d1a00bc8bd0172) (w 0x119c00b84a38b52 0x22f454f80b90a06 0x2e617b8588802f 0x11b2281c0551371))) (q (q (w 0xdb419045898aca 0x1a06110889a8bcf 0xda2370c41d155d 0x160a387c8b30d0a) (w 0x226e2ae8755852a 0xc82476c2c91621 0x54454349699566 0x1ad42bb4a3b8366)) (q (w 0x29260b081b69487 0x1802525c31d09a5 0x5340d94a4f8516 0x2a8608c81b494d7) (w 0x1672517ca2f1591 0x11f41fb865b15e2 0xd6c1b983750f6a 0x170c3d4850d15de))))) (q (q (q (q (w 0x2ace2018320955f 0xccc196800d0cb6 0x15dc11383169583 0x169a113c2b50ae6) (w 0x120218bc6790dce 0xf3418b4ac98d4e 0x178c2ee8227056a 0x1ee455787bb0a9e)) (q (w 0x5c3d887910f5e 0x242c3e187bd0b0e 0x1bf435989750d5e 0x8743d44aaf8d62) (w 0xc84201800d0b86 0x224429185330cb6 0x2bbc1b683751582 0x104c18b465b8a1a))) (q (q (w 0x16ac2cb42b5856a 0x178c15a85dc9583 0x2b5e29487ac856b 0xdc24cec3d91339) (w 0x25c21b8c32107ba 0x14bc546837107b2 0x25c644586b886e3 0xbaa578c0210081)) (q (w 0x1a840db4af5854e 0x27361c989cc9603 0x1ec2589c52f11d9 0x196e3d980170cb6) (w 0x5340b088a30a79 0x103c1b28a150a12 0x89c1e88aaf0816 0x178c2ee82ed0b3e)))) (q (q (q (w 0x1ac44bf89750dfa 0x1ee427986af0d66 0x161c3da87b30f22 0x29643e187bd0a9e) (w 0x1ecc2e3865b0f76 0x1ec427084e50ee6 0x28ba113c8bd002e 0x5c3d88371168a)) (q (w 0x196e27986af1216 0xdc23c8c50d1625 0x1ec432d8371888a 0x8ac2a0465b802e) (w 0xa8c4f182eb0a12 0x6c43d5814d08f6 0x18c41fb843f110a 0x1ea4357897f0d72))) (q (q (w 0xbb456b47b98b86 0x5843d582a305ce 0x1ea43dc8a15029a 0x1eec3e184f30b86) (w 0x1ed454f82270cb6 0x1ecc272877309c2 0xdc43db80170f62 0x2a7c11380170f62)) (q (w 0x1edc50d88bd0f6e 0x5c3d884e50ee6 0x165c3708364844f 0x2a7c45e85a90a1a) (w 0x89c00b87b109c2 0x28a40b086b686e3 0x170c50a87a9029a 0x25e232dc4f30f72)))))) (q (q (q (q (q (w 0xdc43dd865b14b2 0x1ed427287730f66 0x2a7c00b87b109c2 0x1dcc50d87b7044e) (w 0x1edc00b87b109ca 0xdc622684f6844f 0x148232dc21d14b5 0xccc29046b7843a)) (q (w 0x13843da46e1843a 0x89c3db87c3093a 0x17fa3d5c0170f62 0xcb458b47b982be) (w 0x22f42d48b428f7b 0x1eac54f82270f6e 0x5c3d884e10f6a 0x1eae35a8578844f))) (q (q (w 0xb9a3dac3d509ae 0x243c16c47b79196 0x5c26e87b09147 0x1a443674017844e) (w 0x1bbe37886ee844f 0x1bc6190839f0afd 0x15942f585cf0afd 0x22f612c85ec8b9f)) (q (w 0x135a4bccb0d09e5 0x13da50dc3d51486 0xd4c29b4a298f56 0x290e0ab847e945f) (w 0x297252cc5250af1 0x86c13c4a5b8a1a 0x1f74180875694bb 0x2d0254fc49d093e)))) (q (q (q (w 0x25c427b4aaf893a 0x2c3612182e895af 0x9aa58bc1690019 0x10d427b4b418456) (w 0x12bc51b4b43875a 0xbec2578908946f 0x182e191860a968b 0x2d1e24e88f91645)) (q (w 0x152a5a4c02b0019 0x8ac13b4b518a1a 0xa344b884d696ab 0x2c5e0b58b1689af) (w 0x270a5abc5bf0fb1 0x14ac2e64b598c0a 0x173622e8ae68a57 0x17fa5adc89d04d5))) (q (q (w 0xc225aec15902ba 0x9fc2fd4b5f85f2 0xbcc46d8b2296c3 0x56c0af85fc96c7) (w 0x132c263832096cb 0x2afe24f8abe96cf 0x257a5b4c2ef0611 0x9fc108495f87ce)) (q (w 0x2db60bb82e896d7 0x1f1a598c5091661 0x106c2cb4b6f83da 0xc041744425884a) (w 0x2dce04e827896e3 0x2dd60f78283168d 0x101a5bbc29104ed 0x7bc3e34b798836))))) (q (q (q (q (w 0x2df6126827a96f7 0x2c7c4e34b7f84f2 0x243423e4b1f88c2 0xe541bd4b8189e6) (w 0xeaa5c1c54b0a8e 0xc7423a494f929e 0xa9c173447388e6 0x69c07181aa88eb)) (q (w 0x2e1e12c85f0970b 0x3bc1724b8984aa 0x5540d94b8b85d2 0x2e3e0f28750971b) (w 0x9b25c8c2ed05b1 0x8bc4534b938426 0xe441f948a79386 0x2e5e154859c972b))) (q (q (w 0x2e661468b591645 0x148a5cdc2530b01 0x7b43a04b9d843e 0xbc40f1830a973f) (w 0x152c12985449743 0x1b2e365853e9747 0x17c21a9c3530a41 0x1ad427c4b919722)) (q (w 0xa1c38944f99386 0x2e9622285d68d6b 0x22741344ba78b3e 0x9c0148522913b) (w 0x4a4093800c9753 0xa6c17a82d49757 0xbd629a857e8537 0xaa42b082ff0bd9)))) (q (q (q (w 0x16a42cc859701e6 0x151c1ca854a975b 0x1c161e58704872b 0x1c6c5d7c5c30e21) (w 0x20c048870a9763 0x1df403f87189767 0xf2c2bc4bb59766 0xf1c4a784f6976f)) (q (w 0x2ee6142896a929f 0x1c525ddc1ab0305 0x2ef63ff877903b2 0x1f8c3be81530ebd) (w 0x2f062e18832977f 0x2c625e1c4af09e5 0x10941b284e10baa 0x2f1e2ae8546978b))) (q (q (w 0x1f5c4ae8a4d0f11 0x19b443e89750aea 0x14944de830d0cce 0x6ac06581c7124a) (w 0x9dc29181830042 0x2ea41d8833309ca 0x534033800d06f6 0x9742a6854b05d2)) (q (w 0x2f1c2a3825904be 0xc8421084010dfe 0x3cc154823f072a 0x165c5e285d70b32) (w 0x865e285d70a66 0x207c5e2c3c70755 0x1fe404887789793 0x1a2634483aa9797))))))))) (q (q (q (q (q (q (q (q (w 0x9dc139805f1555 0x2f360be82e89557 0x2f3e1748b8b1555 0x4941634bd1846e) (w 0x25dc2db4bd3842e 0x2a40064bd58b32 0x2f5a5ecc0a517af 0xa4413982790472)) (q (w 0x2f6e020814a97af 0x2f760bc817d0019 0xcd25efc3330061 0x14342914be195e6) (w 0x2f9617f8b2c97c7 0x16ca5f3c41d080d 0x15842a34997932e 0xba25f5c23b17d3))) (q (q (w 0x2baa5f6c237135a 0x265c2d84aeb929a 0xf241ea88288b63 0x127424f8770932f) (w 0x2fc65ee87e897df 0x16025f9c9cf0b09 0xd841d44bf58ab2 0x2fe61b083aa97ef)) (q (w 0x2fbc3b184af1099 0x2ff62d485ec97f7 0x7125ffc5250a3d 0x2e0a600c179023a) (w 0x167c54a4c03848a 0xc6c18e84d8980b 0x25ee5fd897a980f 0x1e1a604c5090a79)))) (q (q (q (w 0x136c2034c0b8a9e 0x29765d48a5c981b 0x24cc2df8a610f15 0xfac1904c0f8efe) (w 0x15ec1f84c1187ca 0x9e21f8c39b069e 0x134a2bdc0250056 0x2b141cc8919125e)) (q (w 0x17c446c8c138852 0x2f4260ac24f04a6 0x2f1a60bc25d04b2 0xc7c1f94c198476) (w 0x305660a82729837 0x3076129825904e5 0x24cc2e182c90ee9 0xf1c27a4c1f8efe))) (q (q (w 0x308e01f814a9843 0xd525b6c30116d9 0x16ec3bf4355863a 0x16a42df878a984b) (w 0x17b43bf8c250f1a 0x30962b38ad504aa 0x304e2f68c130be1 0x1e0c0f3849f15d1)) (q (w 0x14bc2c04ae98ef2 0x2ba65748780984f 0x17a660985e9181d 0x17ac540892f15d1) (w 0xbb418187510bd2 0x17a62b383bd1826 0x159c2f4865d1265 0x17043ba45e9984a))))) (q (q (q (q (w 0x170c3ba4ae98f16 0x30961b08780981f 0xc82614c3610901 0x17545174c2b87da) (w 0x81c107829e985b 0x36c2fe86410ca6 0x9ac16a82d9002a 0x199c449889904d2)) (q (w 0xb62320c22f060e 0x224c44c826b0096 0xc1c32086670ca7 0x8bc3294641845e) (w 0x30be117853c8ca7 0x2aca618c49d0f01 0x90453d800d06da 0x2ace196833304a6))) (q (q (w 0xdd419084030019 0x1434559854b072a 0x29ea559c32d0666 0x16ac190836d0ac6) (w 0xcb42868ab30b2e 0x9740d487509567 0x1e3c2a68a8b04be 0x2ace55989329867)) (q (w 0x30d619a8009080d 0x3261bc32106de 0x2bfe57f840506ee 0x2aa261cc27d0195) (w 0x143418d833115fe 0x2aa649985ab1566 0x30dc1ca825314f5 0x2acc2868aa90642)))) (q (q (q (w 0x32554c9330b56 0x147c588802f054a 0xc841ca823b0ba2 0x14342ce89330b56) (w 0x341528c0e9877 0x167461d83310efe 0xdea554c50d1552 0x2e8c61b848f063e)) (q (w 0x34198850d0b2e 0x2aa42cb859901e6 0xcd2198cab30a1a 0x165c5bc85d70a66) (w 0x152c1bb800b000e 0x143449983310482 0xb045794aa99566 0x16ac61dc321186f))) (q (q (w 0xcc412083951552 0x2c42554c50d1266 0xe541908533182e 0x16ac1548a330a8e) (w 0xcc400580070a1a 0x2aa40108aa91266 0x2bfa519c9330a1a 0x1c559854b072a)) (q (w 0x28cc4bb859d0662 0xcc619882410a1a 0x224420f85d10b6d 0x19f4006441f8662) (w 0x1662519c0f30cfb 0x8fc1208a33083e 0xcc428685230bb2 0x241528b9c883f)))))) (q (q (q (q (q (w 0x17c233ec5230cfa 0x16a44994a33892e 0x16742cc841f0f1e 0x8fc120823b0cfa) (w 0x2fa420fc3310a1a 0x305c1544aa98a1a 0xa1c4c24ab38432 0xdd4065870b176a)) (q (w 0x2244292867d134a 0x152c19885230426 0x143420f85470a9a 0xa8c32c47738ee6) (w 0x16dc2cc8ab30ee6 0x14dc18e834f06ae 0x1e2419888910a46 0x151c554825f04b2))) (q (q (w 0x30ca32cc50d083e 0xa8c3bb867d00ce 0x100421087811252 0x1bfc4bb85971566) (w 0x196429983210b56 0x151c19885231122 0x107c2a5835b072a 0x107c5e38aa90a1a)) (q (w 0x107c5e346598a1a 0x16ac52d467d8a1a 0x14cc1904773863a 0x165c2b0877314e2) (w 0x151c198889101e6 0x1964286841f072a 0x14cc50b46598cfa 0x19642cc89770642)))) (q (q (q (w 0x224420f8547072a 0x622198c50d0662 0xc0c2f9441f80ce 0x114c39b4659958a) (w 0xd3c29b467d8fe6 0x113422987428ee7 0x1d342278856930b 0x117439f4a17930a)) (q (w 0xc7c1fa4a5b9066 0x296c41e4aa9863a 0xd844344a17942e 0x1cf4227881e9567) (w 0x2144227874695ff 0x1d2c2278854978f 0x9e4030827297d3 0x30ce198878a982f))) (q (q (w 0x25ba447c1c9111d 0xc1034c3d814a 0x1b04361863d0c6e 0xe28982230a5a) (w 0x231c38581ef0f05 0x1b0604887ca8a27 0x231e33f80850bfd 0x23ea61fc3c709ed)) (q (w 0x32620c2f103ce 0x311608e8c438242 0x296a289c5131779 0x16b425d4985930a) (w 0x29560e48a548977 0xc5a1ffc31307fd 0xc4438743178a2e 0x1c3e0f38b448a2f))))) (q (q (q (q (w 0x2c605880070165 0x2622059c1ed0b99 0x143452245cd85f6 0xe6c1f94a459122) (w 0x2d1647a84f294b7 0x2ef641783c90e55 0x311e38483c90ebd 0xdea624c25304e5)) (q (w 0x1bf44e04c4b8722 0x49c15282c6989b 0x280a628cbd9189f 0x153c29e4a03854a) (w 0x31560f0875a98a7 0x315e28f8af30a6d 0x14b262cc24d1295 0x10b407e46c78d8e))) (q (q (w 0x1c7c1e5882298b7 0x317e26685ee98bb 0x272a5f0cbe10a45 0x20ca4e5c35b06c2) (w 0xd842414c618b7e 0x31961b0854098c7 0x2c22633c0e90305 0xd5c0214b0986c2)) (q (w 0x31ae07482e698d3 0xb94376823d0305 0xa8c5ea4c6d85ce 0xa8c636859a98df) (w 0x31c62b385f098db 0x31ce2b385b10411 0xb9263ac25305c9 0x19c0c14c778456)))) (q (q (q (w 0x1f5263ccb8b05d2 0x31ee2a6854f127a 0xeea63ec245179d 0x53c2ff4c7f8a36) (w 0x17dc4e1414f82a2 0xa4c13b45f79382 0x320e17e82e89903 0x642642c09d04f5)) (q (w 0xa8c172406f80de 0xb8e0b782e28323 0x17b2643ca4f0cfd 0xbb41724c898b62) (w 0x323626681829917 0x26b2197c32f0775 0x323e17282eb00be 0x15d2648c255182d))) (q (q (w 0x9646444c938a9a 0x325e12c8546992b 0x301623f8c050bc1 0x1e1a64cc17f1555) (w 0x32763c58c9b8662 0xeba64fc52f1621 0x191c1834ca18d22 0x329622081b49947)) (q (w 0x2e2a653c6ed0b35 0x54c3b14ca9846e 0x32b60d988b91957 0x1b2e11786cb1185) (w 0x21024d5c22f1355 0x32aa657c82306c2 0x20c4154cab82c2 0x464084873e9963))))))) (q (q (q (q (q (q (w 0x1f1411787d48213 0x55c0b087509967 0x32de0aa8758996b 0x1cdc3bb810b0fc9) (w 0x1cd408587cc9973 0x2fe43e541098212 0x75438f4cbb8faa 0x22b445c4cbd83a2)) (q (w 0x24ec1354cbf84d6 0x9ac47f83aa9277 0x32fe03f8cbe91ff 0xeba660c3e10b09) (w 0x54c4474cc38122 0x331e142830a998b 0x25aa664c1d30611 0x1ba2665c28300fe))) (q (q (w 0xac414f85a70caa 0x17042e1883a853f 0xd4406180408cab 0x18402b82608187) (w 0x26fc43b88048dd3 0x28ae51588cc90ef 0x33363b084cb08d1 0x166a667c00b0551)) (q (w 0x228c2404cd18546 0x334e2dd88309147 0xbc441f8c5f0ec1 0x86460e4c5f85e6) (w 0x97c12c80cc99ab 0x2ec066871a99af 0x69a05dc1c7077a 0x2c8c41f4cd9892e)))) (q (q (q (w 0x1ae43b08889158a 0x336e24b84f51882 0x33760b0807f0365 0x1dfa65fc22f197d) (w 0x129c33c4cdf80fe 0x338e17c860099c3 0x2f122a9c3cd0aa5 0x129c33f4ce5929a)) (q (w 0xddc2a54ce78956 0x116622c8a2699d3 0x1afa513c4ab19c1 0x5410346bf949e) (w 0x13da670c26904d6 0x33ae1e885730686 0x26e2676c0910efd 0x127425584a7078e))) (q (q (w 0x323e1218c8e9373 0x27044e18ceb1371 0x19bc37e897511ea 0x153c18586690cda) (w 0x15d42d185269373 0x25d457085df119e 0x19a4336897f0dfa 0xbcc4668a2b0cce)) (q (w 0x5bc00645278a9e 0x2ee03e80ba8b47 0x207a467caf30641 0x2b861e38a2b89c2) (w 0x1952677c4451129 0x143441d4cf18a1a 0x13da679c83d0b72 0x25d447a85790b96))))) (q (q (q (q (w 0x2b2a2e5c66d0cde 0xe342ab4acb8a9a 0x155e1238276871b 0x23d42f1857109e9) (w 0x15c6334866f0dfa 0xc224b7c09712dd 0x127427a45718ae2 0x33de5d48be099eb)) (q (w 0xcaa67cc5ff19cd 0x2f12195c5ff0d06 0x12bc3b04cfb86b6 0x20c40b0877e99fb) (w 0x340610b827899ff 0x17264c485c915cd 0x20da4c4c15d0be9 0x94c6134ae78476))) (q (q (w 0xa44682c8391a07 0xfbc2c14d079072 0x153c364853c9a13 0x8ac0ed8d070d93) (w 0x34361268d049a17 0x343e0b084db1061 0x14f4368860905b2 0x342c4198d0d0a9e)) (q (w 0xbcc2cc85091182 0x2b9c115877f0ff6 0x1afc4664d0b8fca 0x25fc14d853d041a) (w 0x1c0c37d88890c12 0x2304683854f0bbe 0x1e6c41a8d0b0b3e 0x8ac3fd82f30f9a)))) (q (q (q (w 0x19542c387e515ce 0x2ec1d7429b8f9a 0x253419183090752 0x96440f88911112) (w 0x14cc38186fb04be 0xd6c19085df0f7a 0x152c4bb859f0a9a 0x33c401083950a8e)) (q (w 0x1fec17987cd1182 0x19543e640bb906e 0x20c205dc0bb0d7f 0x76c294849d09c2) (w 0x129c24e850295cf 0x27cc3648ceb0956 0x2b9c41c854f1382 0x76c41a880f074e))) (q (q (w 0xf246778a5e8a07 0xa4c2ef871b0b3e 0x14bc32e85850a9a 0x15341488c268d93) (w 0x111452f859f0bbe 0x1b2636483bd112a 0x177c2928ba71129 0x20e42a780dd078e)) (q (w 0x1b6c2cc46c98d92 0x140c41c85090a9e 0x23d4364881f15ce 0x19bc4bf86fd12ea) (w 0x230433386690cda 0x140e41981db0612 0x1b6e51c829117e5 0x1b3429d4ae78a5e)))))) (q (q (q (q (q (w 0x136c418816106c2 0x16642cd850907ee 0xfc19046cd8a9e 0x1e428380d10996) (w 0x24d438d87611822 0x71c0eb81cd04fa 0x332418488cd0e7e 0x16ac2ef87031112)) (q (w 0x20e42a786cd0b3e 0x230426e881f15ce 0x1fec3bf82f30a06 0x1f3414d86550176) (w 0x313441c40bb8fca 0xc2414dc5290cd2 0x20e2281c1db093a 0xa345db46cd8a52))) (q (q (w 0x230461086cc95cf 0x1b36184866f11ea 0x2e9e08e81690389 0x31362ce8977080d) (w 0x27cc1158c811071 0x341413b4c818a82 0x1bec46689c104fa 0x3204368897f1112)) (q (w 0x143441b83611182 0x2845d38c4d0a12 0x79c39f871b0ec2 0x1b340e381ed03de) (w 0x1274272881f05e6 0x138c41884df1066 0x19543f280bb0ff6 0x139440f40bb8f9a)))) (q (q (q (w 0x103419f83169903 0x341651c89ce99df 0x301637e89511809 0x6cc16c807d16a9) (w 0x341e03e827896ab 0x342e318860916a9 0x15342a7865d1071 0xef446085bd056a)) (q (w 0x13cc27a835f067e 0x20d4407849d1426 0xf5467a435f8f9a 0x33d626f88328b7b) (w 0x343c686c2f3131d 0x20dc6788c969a23 0x344e4608a2b0d92 0x19a437e87cd1066))) (q (q (w 0x19bc47a866d12ea 0x136c0e3827d0616 0xb540b0822b1062 0xc2c333889905ae) (w 0xbcc05d829904fa 0x71c3f2877f0ff6 0x175c2c8851c9a2b 0xe6c1f9846d068a)) (q (w 0x345e4fb8c270a5e 0xc2c292860b1121 0x2e641468a91106e 0x2041e48d171072) (w 0xbcc46084e1103e 0x34340b088311066 0x7dc305c2990e36 0x71c3f280bb03f2))))) (q (q (q (q (w 0x84c11582749523 0x6d415f82d500fa 0x199c43e81871132 0x1f3439f81091992) (w 0x54c4c7418785e6 0x34540c38a910ec2 0xbcc05d8299038e 0x9d63f2877f0ff6)) (q (w 0x19a437e8d130f99 0x19bc47a866d12ea 0x58441882d50456 0xc2c333889905ae) (w 0x2ec14c82f304fa 0x136c4194a918fca 0xb5c0b088311522 0x9f418586671132))) (q (q (w 0x1f9417980bb0532 0x8ac2b88b629523 0x28c29482771072 0x20c42738161093a) (w 0x15c63bf84e905e6 0x34362368a8d0641 0x344e4fb83e707da 0x33c403e8cfb0a95)) (q (w 0x1b24115883704ee 0x1bf44ba88f505aa 0x19b43378899129a 0xc2417986670cd2) (w 0x138440f8d131072 0x1f3430588c10ae2 0x1dfc27482f30532 0x1dfc3f28a910176)))) (q (q (q (w 0x34443bf45718ff6 0x2ec14c85711066 0x2d9a2b8c7e50ff6 0x1e40a581a3007e) (w 0xaa407580ef01ca 0x20cc38d8761126a 0x15c40ed81d7039a 0x9d43bf87fb0176)) (q (w 0x74c548818684eb 0xa643f282750e7e 0x19543bf87fb0176 0xbcc36641878f9a) (w 0x138c4188c81093a 0x61c3f28cf50ff6 0x2845d382a884eb 0x7bc3b0873f0e36))) (q (q (w 0x1fec05d81e703da 0x33d413a81c7030e 0xcfc4c840bb830e 0x12420c80d30026) (w 0x13cc27a85e10716 0x63c0c681b30362 0x189430388f50df6 0x12bc16b86611132)) (q (w 0x20da009c2f702a6 0xc243fd40d39296 0x9d647c830c830f 0x159c2f88ad51589) (w 0x9e41dc85228ae3 0x1896181883e8c17 0x15dc27a854d1465 0x19b4337897511ea)))))))) (q (q (q (q (q (q (q (w 0x20e41ea830d0d93 0x20fc13e86250522 0x2302366c7fb0176 0x33ee2f78a918b52) (w 0x166a688c0bb107e 0xa3c38d4ad195a2 0x133441986cd1a2b 0x2ec41f8303170e)) (q (w 0x189605d86248d9b 0x2302643c3cd190d 0x115433f4d1797fa 0x18a44a88ad088ab) (w 0x236413b807d1172 0x345c2f28ad182c2 0x344424b84c31062 0x20fc3f286cd0c4a))) (q (q (w 0x2642312c77f0176 0x45402483d1082a 0x1b241e689090222 0x203c4198a0d0366) (w 0x199c43e879b106a 0x188c0a9818d031e 0x1056178830b0cd2 0x142a366c6a113f5)) (q (w 0x29b408881150822 0xcdc4188a0d1486 0x246425b818d103e 0x21f4485862309ba) (w 0x125c3338669082a 0xa4441c8b870616 0x1e6c41a827d04aa 0xbc405d883f0f9a)))) (q (q (q (w 0x18943b081530ff6 0x160a208c7e50efe 0x27bc41f4415939e 0x2a4441f450b8176) (w 0x344c46049ef8176 0x345e56a892e970f 0x166c20e848509a5 0x2a4467d85ed073e)) (q (w 0x3466242859a9523 0x142c24b8ad11062 0x1f9405d883f13de 0x2a52285c4110efe) (w 0x230452189ef8b52 0x12dc4188d0b0d52 0x2a440a98cfb092e 0x1d8417884110a16))) (q (q (w 0x2ec41f87e50c4a 0x33a208c77f0ff6 0x127c521450b807e 0x2a461c589908c4b) (w 0x230254ac559184d 0x2ec41f86bf0c8a 0x2b4612f81a88d7f 0xa6414e84111075)) (q (w 0x3312208c7cd0fca 0x2642356c1530d5a 0x13c662c40d0702 0x13cc27a8111022a) (w 0x221445c8a6d08fe 0x198430386a711ea 0xcdc419816105ae 0x130c56284cd1062))))) (q (q (q (q (w 0x1dfc3cd8835101e 0x54c4c64d1b892e 0x2fce29a8bf2931b 0x346c3b0898d030d) (w 0x33120c3c77f0f9a 0x13d40888115009a 0xb6c536847f09e6 0x242c47a81b10366)) (q (w 0x199c337887d1132 0x243c536498d82c2 0x17d4026804f05b6 0x6c40d98111022a) (w 0xfb4285404f82c2 0xa2c38d883903ee 0x13c03e85fb0512 0x1e6c41a880f0366))) (q (q (w 0xf5a027c27d02c2 0x1a5411a828906c2 0x18dc3218211149e 0x10341c086790cfe) (w 0x11fc27984f500aa 0x254435782db14da 0x13c314887d1222 0x20cc0b0898d061a)) (q (w 0x2b142668831066e 0xbc417787610986 0x1e6c41a880f030e 0x1dfc3fd82630f9a) (w 0x1034340404f892e 0xe0423f82bf09e6 0x180c3578b69061a 0x21f44c68af912a2)))) (q (q (q (w 0x22144f286290c56 0x20c419b883302c2 0x203c2618ac5099a 0x15624b879b106a) (w 0x1543b082f10d59 0x1afc027873f0212 0x20fc3e687e50822 0x13e3bf87fb0176)) (q (w 0x1d8426683031a21 0x20cc05d883f039a 0x1dfc3fd804f03b6 0x141a027c7cd0caa) (w 0x18c00640559822 0x61e0f78cf4822b 0x6aa108c1010389 0x127c6204235884e))) (q (q (w 0xafe2d485ee8513 0x1c6c0c383c904e9 0x104613e8497051e 0x25cc56a85e50bad) (w 0x153451244278a6a 0xbb417786c717fa 0x25d418683090516 0x1ae435986551112)) (q (w 0x171c3cd88351842 0x28401f81b88517 0x61c0f6871b0e7e 0x109c41c828b038e) (w 0xa2e24b8ac5066e 0x189441d829913dd 0x226448589af05ae 0x275417881e71316)))))) (q (q (q (q (q (w 0x2304208828b0ec2 0x137c40f88311066 0x13c35f84e509c6 0x20fc3e687e50ff6) (w 0x28c42c1404f8176 0x9a415d82d48177 0x167c2228a5e8517 0x15341de85df112a)) (q (w 0x20e44ae8c270b0a 0x109e048881e8823 0x153c285c3611355 0xa2c56585de8c07) (w 0x19a444988990dfa 0x195446682f30cce 0xa144ae8b108c87 0x33c4010859f0c86))) (q (q (w 0x1f343d9883f0caa 0x224c44c828a8c87 0xa2c33388cc8517 0x3434165468185e6) (w 0x309c2c2839b07da 0xa0c41c895d0e36 0x8bc340827d050a 0x230432a8643106e)) (q (w 0x13c3d987cd0fca 0x3302321c7fb107e 0x2622340c83912ba 0x153c2ba46ad82b2) (w 0x84603e82108d7f 0x9f41428c271071 0x8bc29e82690a9a 0x1b1e284850d106e)))) (q (q (q (w 0xa2e1458667060d 0x25cc20d85650641 0xa1441c8a5f184e 0x20dc117828b04fa) (w 0xa644a4859b19e2 0x33c45d6490f8b52 0x1a0458c49498f9a 0x20e44ae871b14be)) (q (w 0x1b1c13e82850506 0x197c32589a904d2 0x252441b822f05aa 0x1b1e2d487cd121e) (w 0x297c61385890e7d 0xa143338839159a 0xb54145889904fa 0x243c4a48837045e))) (q (q (w 0x1ecc3e687e50b52 0xa2e4198643009e 0x19522c4c5af1339 0x2eb2145c7cd0516) (w 0xa2c460490f8a1a 0x2d14367428b8ff6 0x20dc39f8c2f03da 0x1424286844508da)) (q (w 0x130c29983650bae 0x125c2678ac509a2 0x16a45fe82bf0a9a 0xbb432a89499066) (w 0xa2c46082f10ec2 0x1ecc3e687e50ff6 0x26da145c643009e 0xdcc5e4498993d6))))) (q (q (q (q (w 0x2142fe498d86b6 0x3cc15449af8116 0x27962d685ee81e7 0xfbc4f7c5590b05) (w 0xa1414188390e36 0x16b44674a3184fa 0x4243bf48cf8a1a 0xafc26687609597)) (q (w 0x1b1a5a2c2ed05e2 0xaee5a287cd0576 0x175c2b385351501 0x1cfc41c85a908d6) (w 0x199c1838cc9050a 0x2d1415d82d71132 0x19543bf87fb1a1e 0x13c3d987cd0fca))) (q (q (w 0x137c460828b0c86 0x22b4135404f8516 0x12740b08c048517 0x9f41158b628577) (w 0x3c52e89650d5a 0x1e6c4078be11752 0x14d602782190fca 0x6c40da808d16b9)) (q (w 0x125c08a84948c87 0x5345ae8965001e 0x165446e82d70456 0x4041638299054a) (w 0x339c45985350c86 0x20c4270881f08b2 0x86424e84ab094e 0x21f444c88f50b92)))) (q (q (q (w 0x76c18486670cde 0x20cc3cd8835101e 0x13c41e87e505e6 0x14d61478278822b) (w 0x61c38d86ad8142 0x20c424e85c90432 0x20cc08a877f09c6 0x13c41e87e505e6)) (q (w 0xebc117836a822b 0x1a1400c801b04de 0x339c459815d16ba 0x24422c81b3036a) (w 0x129c41884e1103e 0x23d42e4849d0956 0x19bc43e8893129a 0x203c0ed83090cce))) (q (q (w 0xbcc419879b106a 0x4543d9883d0fca 0xd844514187907e 0x287404d800c86d7) (w 0xd6c5644685838a 0x53416b8ba30cc2 0x2f5414c82a50d0a 0x13c09187e519e6)) (q (w 0x14241fb8a008d8f 0xa9407b8bd501ea 0x228c0a68685115b 0x1b1c41b822f06c2) (w 0x79c0f787610e36 0x1cfc09185c9038e 0x207c418849d0166 0x61c3bf84e509c6))))))) (q (q (q (q (q (q (w 0x20cc02781150f66 0x20f43f2883f05e6 0x45627188308167 0x2cc0c3c5b91075) (w 0x289c5b540b3907a 0x20ec2dc883c8d8f 0x45624e81149503 0x22640b086570575)) (q (w 0x33ba15dc6670cd2 0x17842f18b5f070a 0x29b423f84f309ea 0x342c35486b90e06) (w 0x58415d8b2304fa 0x203c2708831093a 0x171c3f2883f05e6 0x20cc0ed85870166))) (q (q (w 0x167c2928ba4870b 0x23d42ef8a2509ee 0x19b433786fd12ea 0x160a512c3c70cd2) (w 0xf242a6871b0526 0x13d42f18839077a 0x23d433486fd1842 0xef45764ac98cde)) (q (w 0x8ec2c182770a92 0x199c4a682910aba 0x152403e898c95db 0x18e2591c23b04ee) (w 0x9f42bc83430632 0x289427b854d1646 0x203c5768839078e 0x161c2e382b9106a)))) (q (q (q (w 0x19b44ba8667129a 0x129c255866f11ea 0x7dc39f43439592 0x190c5ae81a7020e) (w 0x339c38d807904ba 0xef41e183c90b06 0x125c3cd8835101e 0x2bb60a684af0ec2)) (q (w 0x339c321810716b9 0xb2439f464388b6 0x2bb427b86431647 0x20d4407829116aa) (w 0x226443e804f0f36 0x2b2433788f50cce 0x153c5124aed8fca 0xd0c41b8aed1072))) (q (q (w 0x1f9441f82f30612 0x20cc0ed804f0166 0x160a1a1c385103e 0x1a7422f4aed8aba) (w 0xd0c273445f8c6e 0x29fa1a1c77f070a 0x9642a44385893a 0x26e429f469d849a)) (q (w 0x25fc117854f0ca6 0xbcc142830b0cce 0x20c415d83089373 0x1f9441f82f309c2) (w 0xaee419877f03b6 0x178420780df053d 0x254437e82d708fe 0x58445c86291222))))) (q (q (q (q (w 0x1431c40df893a 0x6cc13681590032 0x199c116887d1126 0x566185899511ca) (w 0x19bc37e88f50821 0x15a458a429f8cd2 0x30aa207c5830b0a 0x2c56207841187ce)) (q (w 0x224c0da88b504dd 0x2374333829910fa 0x22d60ed82f30612 0x1e6c407827d02b1) (w 0x1ecc15d881f0122 0x161c3bf81db0686 0x20fc17980b30b8e 0x1f9402782b91066))) (q (q (w 0x8ac575854882b3 0xc2445a855d0cce 0x13c3f2883f05e6 0xef4048883303b6) (w 0x1ecc15d881f15da 0x5660ac877f0686 0x56441b822f1169 0x1ecc15d881f0122)) (q (w 0x20cc41f877f0686 0x15220acc7e5009e 0x20dc4a6854d131a 0x229c3338a250456) (w 0xa141e3830b132a 0x37c41881591072 0x1ecc15d881f0122 0xae43bf81db0686)))) (q (q (q (w 0x1f9441f82f31066 0x161c02780b30b8e 0x23d42a680ba81bf 0x1cfc148866f145a) (w 0x20cc02782c90612 0x2cc3f2883f05e6 0x155411782d48177 0xe2420983170562)) (q (w 0x226437e85e30bc2 0x2abc3338669067e 0x1274179830b168e 0x138c1c2883082b3) (w 0x2cc3f2883f1066 0x7b459142bb81be 0x2cc41982bb0687 0x2b2464042bb809e))) (q (q (w 0x12743f282f30612 0x20cc06f84e31062 0xf1c6404385907e 0x1ecc209c285168e) (w 0x1f942718831070a 0x20e406f883f1066 0x2cc41983430576 0xa7c41940df809e)) (q (w 0xc242b7829f85e6 0x1f9441f82f30522 0x2ea15dc7b30166 0x1dfc41f8833022a) (w 0x263205dc7b30576 0x13842a4881f0102 0x96438d85bd1062 0x247c11d8833051e)))))) (q (q (q (w 0x199c337894d11ea 0x20fc17983090476 0x20e402787b30fca 0x8ac4b242bb8176) (w 0x1e4066438580fa 0x2840f9828f0aab 0x13d438d8761077a 0x1bf447a85bd0172)) (q (w 0x19a433788991216 0x1f9417983090cce 0x20cc24e80df1076 0x1dfc2718831107e) (w 0x2ec41c87b30576 0x149452785748173 0x33ac470867f0b42 0x23d425584a70bbe))) (q (q (w 0x19bc51686fd12ea 0xc2439f86690cda 0x1e6c41a880f0592 0x20ec02787e505e6) (w 0x168629288e08577 0x1ecc05982bb1065 0x20dc2a780df0a1e 0x2ec41c883f0172)) (q (w 0x69c24b8a7e8173 0x6cc0a681530ec2 0x95c38d820300fe 0x13c164829504aa) (w 0x21f43bf80b90166 0xbcc13e830b0cce 0x1fec41987e5107e 0xbb9072))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,14794586003383372562438),(9,20771215915279992755492794126762762269),(11,1425454),(16,9187577560622870315190),(39,12483739734),(42,8302025743848803926161),(55,47193029763942231168594837016538120202),(88,927837191354318991),(89,9298276029014987161665),(92,76170591614783473938972704),(93,623989486508716097205875425312),(97,114908562792582),(105,1094504463232483414),(110,111225787599529900205940815),(121,116010960470195),(132,100065758928919),(138,716141066738966614),(167,123615100178952994481725446),(172,11419319741546961422224856298497859665496098856992),(194,981886983952629915),(195,16241336406),(200,1094478076094898346),(207,121508719665298),(220,6493974576207536177288),(259,1324087979945549830),(260,139104597450940),(262,23757471843),(264,720663361888641039),(266,1468216364308684806),(275,2974031),(281,34458075451054643992657938),(282,66498926925102680015872140),(314,3579082725450198679584),(320,13577348635934796931113),(324,29319808793399880902377501),(325,1292559484488859662),(333,53340323960378410832303309963257151520),(335,53340324205511393614304696866829721631),(342,8929061901822569136274),(346,517249969341432039186687935647780430217282),(351,1139547611231649980),(369,6936818042713054355603),(378,1121528814205796553),(395,297140974714950986839901093940),(396,14794739153262386675778),(404,262466865186225991416331452422),(405,212947450041573385342862573574),(407,7674777890850203615367),(408,133606434652190),(417,9187302760771251347489),(425,119310502117542),(426,16175079625),(431,4237620762786245604013287165601483000146821146),(434,1099011914909565140),(435,12175256455500821782538),(436,12175328513094859710474),(437,264946977058585754074440089626),(440,12987052816778589241376),(450,100617058344975),(454,307042076882518961542083969090),(458,129207784546474),(464,8154384215269987958920),(504,1067481219825541326),(510,2028466291749516060052333485178886),(511,282280555275775397087943393298),(519,1121528812595183792),(520,132505379938449),(521,26420941997229428120082522335351267360),(522,1085497267669598384),(527,8043694749126906568850),(530,133605831155925),(531,927788805392687119),(554,1010195645752699359689353789506),(556,12987052816778052313120),(559,2434136767347830231678982132613144),(564,123709622419609),(566,136903761952921),(568,26296534869538143171977230),(569,136354476007576),(570,1094478076094660755),(593,1139547611231617225),(601,123709890977992),(602,874060931337305936670510252112),(605,1139544312226996437),(618,1135030266232520860),(619,4169401058205087563793),(636,2535581007247682056356713288040480),(641,5050629508661432033548069880954911),(645,267427390608980069483643527194),(649,123155906691105),(651,262473514573395310948597170186),(659,170161290326082713192072152560028587786274),(660,616566981956874076480680198176),(661,931039717331005828322908766248),(662,1621361843598065704),(666,96218408689806),(681,13577366650333038387277),(682,7674638256169058181262),(683,1058442681200525451),(696,1139543209493790877),(701,96768768532615),(708,9335174032310597722319),(720,124257096294505),(721,842259452384067718),(723,13724918087124272185396),(728,1117027414004564156),(730,9298280542513307254996),(734,106390084321065885076029457),(738,1837534626315943990),(740,37783396411922745173442592),(741,97020761645099918557577248),(742,4612208486566060097565),(743,76473745654662473696542925),(755,1058462474557808840),(756,139104395444254),(762,14351864145614343323654),(763,37783101309053563100954672),(764,14647012050793696149510),(765,1747451634491129890),(766,14942159955973048975366),(767,15089733908562725388294),(768,1842027226665910306),(769,2535581007247460636865639045521434),(770,3023169),(771,3514655),(772,3547451),(773,1017927327051800742),(777,3481873),(780,3449113),(781,3547417),(785,3416349),(786,12765583798204147130397),(787,3121439),(791,16644833376),(792,3547423),(793,1769969632627982370),(794,1805998429646946338),(795,14499591248083033849922),(796,1801505829296980022),(797,846779546028261515),(798,3186983),(800,18943669321190374361728577888852500514),(801,214022026854349728736427705981523735232604053363187737),(802,139104933011676),(803,1445681871819423758),(805,3481903),(807,3547439),(808,1819520227806462006),(809,124825538748690652589318155),(810,1982519),(811,1414228693312036890),(812,1139544861982654621),(813,124258706972807),(814,136905372827856),(817,10551893412126692425745),(818,1090000867430719627),(824,4169432579004432777248),(825,14647165200672710262850),(826,1094478076094898330),(827,3318087),(828,14942313105852063088706),(829,3579064710499651502097),(830,9150422813659485626426),(831,15052993570294320398402),(832,9187410890596977344598),(834,48362899542839071947767953),(836,1562793056464879630),(837,3023183),(839,3481935),(840,3514703),(843,12765628834750780817487),(844,3383639),(845,3449175),(846,15772238001),(847,2842945),(848,2842911),(851,3514715),(854,96218408804497),(858,6862837375892594237487),(859,127556637876359),(861,1017914133046411399),(863,13577366650333239771184),(864,7600878243190485016591),(867,170157800778040553344717729201773397532706),(868,794833976715789493584905240608),(869,32644945066125572801159182),(870,86744375574962615928217629),(873,1058448728514674830),(874,1878069771875745852),(875,102266595106962),(877,9187573055923529982127),(878,202864257794080),(879,1441187618846146589),(880,127557241856135),(884,1062952877964779659),(885,12550815898),(886,14161502355),(887,2535566147130843000300927109513230),(888,8892375600151817486536),(889,3449209),(890,2312358119223893354409706884513798),(891,66497856896837421320347796),(892,86441553801710807428620317),(894,3416445),(895,133605831188693),(898,34155069304946488477171729),(903,4612122915974116933661),(938,132506990542993),(953,136355549880529),(968,9187573055923730890905),(981,1589832797848731696),(986,34155991763778151360233489),(987,8965964399367460831366),(988,1012662457632960654842441908230),(990,136904365957321),(992,9150422825756194070571),(1083,1080959577744613423),(1084,12322934001327489499206),(1085,14832836817),(1086,3383583),(1087,2629919),(1088,190769629986848),(1089,1292568831210160160),(1090,10551947470165694996502),(1091,5801383230797183359292692140400662),(1092,3547457),(1093,238048629882912),(1094,157784281055264),(1095,10551785325185745502233),(1096,133606435258566),(1097,3383599),(1098,12986944725439260139551),(1099,1589788262728417302),(1100,3383611),(1101,132506923434129),(1102,1445681871819456550),(1103,1508768004556062768),(1104,136355146186839),(1105,27808651491857247890653210),(1106,1022595298862544476828044877838),(1108,103366643761179),(1109,1441214007527989280),(1110,188591443240150701516824514836066289423415246949310506),(1111,8855139778499468304443),(1112,136355548889175),(1113,14315123807345938333762),(1115,16643711040),(1116,10551947470165694996494),(1117,86441775180659589822799886),(1118,139104597016753),(1119,16644489303),(1120,2031798),(1121,11142315338119512449038),(1122,747772005199160331514836926478),(1123,136126905203972540194209550650157849239558),(1124,226503757791264),(1125,1094477525801844870),(1126,1441220604597854256),(1127,9335156016812173918374),(1128,109962371203209),(1129,132506923163787),(1130,102816283074587),(1131,91583030719768197303885838),(1132,16980541611),(1133,1445688469694529562),(1135,1139543212648366288),(1136,127558516924591),(1137,1139547611231568050),(1138,19647258394216945615552526),(1139,851266649557827642),(1140,3121505),(1141,1121530463808848073),(1142,1121523865732104345),(1143,12214526016),(1144,16912449591),(1145,16912924796),(1146,3514721),(1147,2892097),(1148,1445708812874547232),(1149,29319845686888028388589600),(1150,29319698112943135964528654),(1151,24181431311148993462222862),(1152,1292586425543950368),(1153,3121473),(1154,37783211921949165393018909),(1155,1932159145617358880),(1156,29319845722916825407553568),(1157,3383643),(1158,2892123),(1159,1139547611231772854),(1160,3416379),(1161,1292566082363932698),(1162,3121499),(1163,14631223386),(1164,139103322218696),(1165,10604142622),(1166,16241639454),(1167,100617126535338),(1168,15100198990),(1169,16913465468),(1170,1491008),(1171,10603651102),(1172,12215107614),(1173,138550679928919),(1174,100617260753046),(1175,139103053766856),(1176,16644522042),(1177,16644292638),(1178,123709622239385),(1179,846779546565206150),(1180,103366643826827),(1181,1589797059895312398),(1182,1062978718233223343),(1183,16241057856),(1184,1982528),(1185,133055940132951),(1186,123157516910679),(1187,15033876576),(1188,42041886288395839621794578121345163311),(1189,133606502391978),(1190,3383631),(1191,34155733468823776722681870),(1192,3416411),(1193,133606435078322),(1194,12765664863547799822362),(1195,1139547611231748312),(1196,2744607),(1197,116560246309013),(1198,136904834941014),(1199,1139543210634641553),(1200,24181431293125797785813006),(1201,127556637876399),(1202,100617059385486),(1203,1134992872366907451),(1204,1139547609688015048),(1205,2398292919958622093326),(1206,8265123215508995563547),(1207,842269899086766219),(1208,194068164771872),(1209,132505715417264),(1210,3481969),(1211,133605831123122),(1212,37782916796576830268604448),(1213,1135030266030686301),(1214,15772238013),(1215,3383659),(1216,1441187618040840209),(1217,2398292928205429145614),(1218,123155503849561),(1219,3023211),(1220,132506990485670),(1221,226503757889568),(1222,827014978715124580234686021646),(1223,2398346977998832664602),(1224,2028448957264014187361744988487686),(1225,247607957051741242705001398278),(1226,19647258394225192691040270),(1227,1080977166776803345),(1228,2580783),(1229,102814672461867),(1230,132505379938511),(1231,129207784136843),(1232,1008875042450677789),(1233,72846488503903778604712080),(1234,129207784038539),(1235,1139544862318485724),(1236,3481963),(1237,32644945066126123295170586),(1238,12685009038),(1239,122406174417886809864421391),(1240,13355929156954310008879),(1241,3416427),(1242,139102986403949),(1243,132506990543049),(1244,20771479611373918284407259527203119136),(1245,1139547609688088764),(1246,1080959577744744497),(1247,1080943079768596527),(1248,14020088508102268911676),(1249,13577366650333239574576),(1250,702630265642000443),(1251,136904298930380),(1252,100616455241779),(1253,8707628864760642625600),(1254,121510196502728),(1255,132506252378321),(1256,1094477526070509718),(1257,1094477526070542490),(1258,981870486445580315),(1259,1099011914909311159),(1260,2398346963154150572054),(1261,6715398548333900587023),(1262,1292586425544015904),(1263,29319845722898681519357974),(1264,10551929440923711389721),(1265,1094498968359362743),(1266,1139544311153205436),(1267,309504657042854804172140847118),(1268,34155069322960886986653713),(1269,14027399334),(1270,134156727967954),(1271,1139543212648169648),(1272,1441220604597633053),(1273,13356005721448725102666),(1274,13355909257),(1275,136905372598448),(1276,12986944727638752886807),(1277,104576031414278396255133725),(1278,16712081616),(1279,16175136976),(1280,32342381650910976496230442),(1281,8965941876972687024262),(1282,96218744414354),(1283,1292586425275514912),(1284,29319698112917294823981070),(1285,23879015370781403396653070),(1286,10551803340134145040406),(1287,5756068777307792465944),(1288,62871522110311706454532236),(1289,12765709902292852490266),(1290,29319845736440270149648410),(1291,136354475475033),(1292,98417968996486),(1293,34156139337730741036646417),(1294,5866758253904959512715),(1295,1589814654229102662),(1296,29319698112943136233275424),(1297,29319698112917294823981078),(1299,122408351372412926619615298),(1300,34155991763778153507848224),(1301,14697545806),(1302,37782916796576828725092377),(1303,136355549880537),(1304,76473229073697138310258735),(1305,139104060145757),(1306,1589839392300859421),(1307,4612122915974116802589),(1308,1121529914053107925),(1309,8296213655892576140887563882962958),(1310,24181431311140196295327761),(1311,1292583126337929242),(1312,13577312604388260962352),(1313,12765561280206010277917),(1314,1094503917638238408),(1315,1562802403186180128),(1316,10551947470165627813902),(1317,8265136760399987286172),(1318,10551929453568162258970),(1320,127558517113032),(1321,16980541660),(1322,10551947485558790660121),(1323,8043708269824413597895),(1324,1657452763560935472),(1325,8744765612167649624208),(1326,124256626532487),(1327,136905574195416),(1328,1139547611231781084),(1329,129758143275051),(1330,11584965138294637936671),(1331,62870046267194771252543623),(1332,13356465095208189386826),(1333,1288114707726852110),(1334,12765561280205473407007),(1335,1878069771875614780),(1336,9298276039463033012434),(1337,1085497266327126161),(1338,1508759207657734176),(1339,3579082724901046706193),(1340,8707921672962785788108),(1341,133606502392010),(1342,1139544312227045589),(1343,616566981956874076480680189984),(1344,16644980822),(1345,846779546229530781),(1346,66497229585940075653529739),(1347,8296213655892576140887563882840074),(1348,16617195862012035563948715911994859530),(1349,4612172457219889520669),(1350,1121529914053034197),(1351,8117414157133615824923),(1352,16617053870286204615721217694883725318),(1353,2292152473388911681105456876044358),(1354,1139547611097555120),(1355,157784281153568),(1356,37782289463144990367801366),(1357,7047012391),(1358,238048629981216),(1359,57128644878783260614418486),(1360,10551929453568162258958),(1361,27808651527870649867649046),(1362,1914073277308387342),(1363,66498779238544706291056793),(1364,1080981022584717456),(1365,792729753094414482),(1366,13577366650333239771216),(1367,309514329630174497402702397472),(1368,1288114707726852118),(1369,9298212923638247186507),(1370,1121528813534691528),(1371,132506923630768),(1372,12765709898993713274909),(1373,66498742345056558871937164),(1374,9335169527061367455956),(1375,29319808829428677921341469),(1376,1121529913046376658),(1377,827042477866333673016869339208),(1378,139103053611165),(1379,1139540461520126109),(1381,819742003801276439),(1382,1441205211435073561),(1383,14020088509751939129436),(1384,8744747586220979339412),(1385,132506990485703),(1386,132506990485680),(1387,3579064711051689197600),(1388,175933739245600),(1389,9298276039463636992210),(1390,1504253408134668358),(1391,1445708812606111776),(1392,986350447311372369),(1393,1715924790516842528),(1394,37783211944482009621430304),(1395,13577312602188029632529),(1396,133053122068510),(1399,16309379274),(1400,109962371137673),(1401,15168250022),(1402,1094477525197996179),(1403,8966180598542350631118),(1404,29319845686869884500394006),(1405,846779545692643467),(1406,1058449279075721355),(1407,927825092632322126),(1408,1562766114872803342),(1409,129205234262170),(1410,16174940361),(1411,1139543212648169673),(1412,10588913033502559690766),(1413,121510733349021),(1414,846779546028163211),(1415,37782916796570231252451357),(1416,127558516916398),(1417,1121528813534429337),(1418,1121528812594921617),(1419,87421711769734),(1420,127558517203150),(1421,9298280542513911275736),(1422,9298280542513911234761),(1423,9187564045425740357849),(1424,1441220604597854240),(1426,1121528813534781646),(1427,10883876259756947619846),(1428,139103993299131),(1429,8929070911221921112234),(1430,1089974476467519658),(1431,9298280542512233455817),(1432,13288415331),(1433,842273746773524627),(1434,136905372336209),(1435,139104060407965),(1436,139103993299101),(1437,9335137998015416770772),(1438,5050854819189338533401534304747552),(1439,139102986543292),(1440,1360181098931675150),(1441,871610736541905742518072639502),(1443,309514329630138468605683433504),(1444,91819355553930),(1445,132506990280785),(1446,1094503914685292727),(1447,1094498968963268755),(1448,133606435012778),(1449,12765561280206345945159),(1451,133053121486902),(1452,11843372707404541722672),(1453,1445681871819456526),(1454,123615100291544634567647238),(1455,1441220604597805088),(1456,117269494144196338226946082),(1458,122407096840658888262115334),(1459,123709890822301),(1460,1441187618846318624),(1461,122105197422654854925770786),(1462,1139531114798727325),(1463,819708462119526425),(1464,1139513521471725722),(1465,792729752825897095),(1466,309514329630138468605683425297),(1467,132502896590990),(1468,119861331779730),(1469,819708462119526417),(1470,97318524469390),(1471,11745411214),(1472,29319845736440270149992480),(1473,8670987648019868237962),(1474,8117414157133615882380),(1475,8966203087400408916113),(1476,16980345009),(1477,103366643761299),(1478,10551947455322220896270),(1479,5829873742162616893457),(1480,94910011955220149545811994),(1481,1360178899908419598),(1482,8265082710607321956496),(1483,8966135548799832473746),(1484,309519165923712737481087778833),(1485,132506721845419),(1486,1017922379652120710),(1487,8043465016613079097377),(1488,11806208973588706598929),(1489,15772434634),(1491,5903674262249740066958),(1492,15167774855),(1493,100615985488010),(1495,100065222516752),(1496,12214992912),(1497,711647911263723535),(1498,927828394320977935),(1499,13577312602188029493265),(1500,34154552692529633180172302),(1501,36558191914892600202963949795669016714),(1502,9298086833846011830353),(1503,7600896314770914394139),(1504,15033172023),(1505,12987070831177165439005),(1506,12322934001327489499150),(1507,8634085116382599127127),(1509,927828388952268815),(1510,846779545692659851),(1511,846779546095444138),(1512,103366643810479),(1513,824256600088977543),(1514,1135043461848514738),(1515,1085463728605094034),(1516,96217938935951),(1517,534850549165912247018506551430),(1518,102815008776326),(1519,7637699726526800527495),(1520,124258639724678),(1521,133606434980006),(1522,1139543759182545066),(1523,121510666330258),(1524,8929233021562488823895),(1525,139103993348271),(1526,102816082509966),(1527,1134992874514653275),(1528,8264857502583775559738),(1529,9187564039926839845040),(1530,1139543212648366256),(1531,12322906976431257542726),(1532,12322906976431257542670),(1533,1135026963334570077),(1534,1139547611231781052),(1535,15167963241),(1536,6899802946929194852494),(1537,71032730812578761746538634),(1538,1032515441575152628765896966170),(1539,1135028616763613340),(1540,1630427866926506026),(1541,8633787863964255625246),(1542,123709286932626),(1543,100066162040862),(1544,123709286916241),(1545,1139540462124204220),(1546,9334993863582128922790),(1547,96768768655499),(1548,132506923581615),(1549,8265100726655300206736),(1550,15906234534),(1551,10604453918),(1552,12987016787981905813536),(1553,65289410570967669760229521),(1554,8043492043707663343646),(1555,136905372827824),(1556,12765628834750780792858),(1558,16108036313),(1559,13355929156955920621615),(1560,8043492053604476100638),(1561,129203220398110),(1562,8043735295270669844679),(1563,124258304319667),(1564,7674498634683864121393),(1565,1017930077709983923),(1566,842269899086880907),(1567,12987016787981637378080),(1569,716156463526068362),(1570,87421443301514),(1571,7600761199081552486428),(1572,130303940485286),(1573,981899631557959818),(1574,1094498968896159890),(1575,1094475325906346131),(1576,8965941874773059690639),(1577,13356005721448725102634),(1578,702614872478982169),(1579,136355549823142),(1580,133606502391985),(1581,134700376170642),(1582,8265069165717538734161),(1583,73752776878049562263527483),(1584,15033327712),(1585,12765628834200420999194),(1586,13355924648408021327914),(1587,8043492070650799120522),(1588,128103306305670),(1589,846779546229465235),(1590,604188189458434358557065592988),(1591,9298276039463032807607),(1592,139104395952316),(1593,1139547061408899260),(1594,130304745889970),(1595,103366643826731),(1596,65893947393870761792094364),(1597,500184299868763656465291255862),(1598,1058449279075877039),(1599,8375758671999640330382),(1600,10671013966),(1601,102815746990234),(1602,788223404419457159),(1603,153824247165813226898073070772647151149090),(1604,1139547061408858300),(1605,102816283967549),(1606,626465670110198494160244326538),(1607,102816284008587),(1608,103915594236043),(1609,1657454962584387632),(1610,1139547061408465073),(1611,129207784317098),(1612,8080516174183870578843),(1613,133601266843678),(1614,86869069873182),(1615,1121528813534494894),(1616,1932087675817869326),(1617,2398346971951317434382),(1618,10551929462364255281166),(1619,1099011912291991699),(1620,103366643802259),(1621,981870484633411611),(1622,86446239585456102966550542),(1623,8265123242997524987979),(1624,8929151935873978343439),(1625,8633913996085943459883),(1626,711654509138894875),(1627,6862891406993494630427),(1628,837756402310529047),(1629,827014676003959742973000204302),(1630,1008885483583037465),(1631,264946673646399610962649014289),(1632,1085495067438088337),(1633,12322780866295170981919),(1635,11806425149670160719904),(1637,2398288416358994722833),(1638,8302030247994227081244),(1639,102266796662923),(1640,1099011913835569335),(1641,14630723674),(1642,15906300079),(1643,1067467471634702478),(1644,6936696433977169379421),(1645,4482907727742357641761445990760480),(1646,86441553675605619815735313),(1647,711616023278788623),(1648,91284746309640615218200616),(1649,123617277192009961460531234),(1650,15237519564973598654478),(1651,123315045737123898500644930),(1652,1058470171944239243),(1654,711616025426518031),(1656,15772442679),(1657,136355214286934),(1658,10671095894),(1659,124258639724687),(1660,20771215915288153484462596383238602758),(1661,1139544311153000630),(1662,702630267856855126),(1663,981871585957208091),(1664,824255500577259655),(1665,136905372336299),(1666,1121529914053107921),(1667,96768768655375),(1668,1085497267669303441),(1673,9187573055919771295889),(1674,97318523813904),(1675,9335137998564434337968),(1676,1099011914574028978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087696,get4 s2087696 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087696 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc06fc55d184d 0x2ee3fd88390176 0x21406c83cd0651 0x29b461082d70116) (w 0x58445c8885168e 0x242c44c887d093a 0xc2c33788f50cce 0x263206cc2f3050a)) (q (w 0x13da15dc373084e 0xf1c61081b30c86 0xb2439f8a2b0122 0x2cc0278835101e) (w 0x20c433788f510fa 0x199c3cd853901b2 0x20fc17982850616 0x2ec41980b90fca))) (q (q (w 0x1c6a05dc77f0ff6 0x9f414a88c300fe 0xc24333829f1126 0x2cc3f2883f05e6) (w 0x26e405c88371072 0x203c3bf80bb106e 0x20fc41987e5106a 0x20e205dc7fb0172)) (q (w 0x20c424e8a7f0826 0x20fc05c883309c6 0x1fec05d87e50166 0x1fec02780b30686) (w 0xe1416c40b39066 0x247a05cc1611172 0x86460a40bb8476 0x159c148858315aa)))) (q (q (q (w 0x304a06cc839009e 0x364059429f95aa 0x1c6c1ea86c881b3 0x9f4186828f04aa) (w 0x33cc47043439066 0x13c1a180ba870b 0x172c1ea8d148687 0x20f4419827d061a)) (q (w 0x2f4c08f800c8827 0x93c2f68591058e 0x312462b850f059e 0x13c10c8c1704e6) (w 0x2cc3fd83430826 0x104e3d980d90ade 0x109e18683c70d91 0x143c4ba85a10af1))) (q (q (w 0x1c6c5fe866d07aa 0xa3c12c8255061a 0x336a2d0c04f04fa 0x28c38d828d07aa) (w 0x2ea42e88be10be6 0x2ff428788e115e6 0x9e41398c49049e 0x13c3f282190b42)) (q (w 0x1ecc06c84130686 0x36605987fb1066 0x242c16c8a630901 0xbc418586671132) (w 0x2b1441889d50ec2 0x26da1a1c497125e 0x93c609441387da 0x31644a589ef15aa))))) (q (q (q (q (w 0x2cc41e81870ab2 0x157e2af88ce8b43 0x9a42e5c8931191 0x252c109822b0be7) (w 0xa14286856118ae 0x1fec2d081871072 0x168641e80d90166 0x1fc0418c810efd)) (q (w 0x190c1b088fe8c87 0xef41ee871b103e 0x15c44db8831052a 0x17c43b08ac50986) (w 0x159c32082ed05e2 0xae43cd880f0b0e 0x61c3f2822f009e 0xfb42c243dd907a))) (q (q (w 0x16b419045318a62 0x2b142f885ef0aca 0x190e17682f10ec2 0x20c44ea849706d5) (w 0xc842d684bb0bd6 0xf841f38303103e 0x190c2b385831826 0x61c29887e5045e)) (q (w 0xf7413e82830e36 0x19021eec837107a 0x338225dc2850b72 0x8bc319863f0b96) (w 0xcb41ad83ba8c87 0x17c42848ac50a82 0x1f4109854d18ae 0x230c1348281103e)))) (q (q (q (w 0x25fc4ba83bd078e 0x199c33686c91126 0xa141178643061a 0xbc43b082ef05da) (w 0xae441e88390976 0x20d43cd87e5009e 0x168441b83dd101e 0x36405988330ff6)) (q (w 0x17c424b82748503 0x2fd41de827d04aa 0xf76297855911be 0x17fc28785870b89) (w 0x84c00a80db0a3e 0x194c13482d905aa 0x265433388931132 0x309a25dc22f0616))) (q (q (w 0x12ec13e85a18ace 0xae43f2879b101e 0x20dc027852f0b8e 0x29442c486588b8b) (w 0x14742b3865d15a6 0xbc43b089490a1e 0x14bc1ee85c505da 0x252a1eec8330fca)) (q (w 0x1dfa2c4c561049e 0x1f944ea815309c6 0xaec3bf45c58ec2 0x1634312883109c6) (w 0x25f43b085c505ae 0x242c2c4883b0606 0xc2c3338899129a 0xa1441987e505da)))))) (q (q (q (q (q (w 0x1fec14083dd1072 0x26ea15dc0b301b2 0x1dfa2c4c321158a 0x134272851714da) (w 0x84c4188ca304d2 0x1cfc2908ae108ae 0xf3440f82c9065a 0x1b24449890b078e)) (q (w 0x20d418589090cce 0x14e4142804f0fca 0x12022c6c533066e 0x9a411682d30a2e) (w 0x115c19685210426 0xf1c1e684f3103e 0x1b24449890b11ea 0xc3439f86670cde))) (q (q (w 0x13c3f288350592 0x20c42998337050a 0x163417887610986 0x15842f884970686) (w 0x20cc3f285390576 0xa041ee8839050a 0x8b606c87fb0166 0xf1c3b0815706cd)) (q (w 0x15e418185410aa2 0x1944292858b0aea 0x17f42fc86870976 0xb6416a801501b6) (w 0x25fc329897504d2 0x199c33688931132 0x203c176830b132a 0x13c2e382b90f36)))) (q (q (q (w 0x1f9441b822f050a 0x15040b083668577 0x1844343858b0126 0xf542fe85f90ca2) (w 0x5406d8551078e 0xb6416a85750af2 0x25fc329897504d2 0x19b429288931132)) (q (w 0xc2c4ca84bb0cce 0x17ca049c22f050a 0x20e4142851f0426 0x14cc563434387ba) (w 0x2bcc2c443438686 0x15ac2e582690426 0x1d844a4850f0686 0x8bc15d809305e2))) (q (q (w 0x20e4142822d106e 0x36414085c707ba 0xae43f2879b101e 0x2cc3fd8833009e) (w 0x3410b85348127 0x2845d381c502d6 0x2bdc2d840d98246 0x138c2b08b390bda)) (q (w 0x272416d422d8606 0x1f410981c5029a 0xa0611788c304d2 0xa0215dc413158d) (w 0x2b0a140c64f0c12 0x19dc5628839066e 0x153435e85f10576 0x150429f85b9041a))))) (q (q (q (q (w 0xc821a1c6930da2 0x15945628367954e 0xb6415d8531029a 0x9f414283051072) (w 0xd841a186090502 0x20f41168837045e 0x1ecc18181230fca 0x20c4272881f01b2)) (q (w 0x1cfc0f7871b09c6 0x71c0f3876103da 0x20cc0ed877f009e 0x24c0f6873f0592) (w 0x2cc3fd8833009e 0x36614284268127 0x136c3bf80b91061 0x226402787e509be))) (q (q (w 0x24c590866710fa 0x1fec3f2883f05e6 0x2a5c0d940b98f66 0x1dfc0b08091045b) (w 0x136c26f881f1062 0x1f94179809309ba 0x136c67f42bb8ff6 0xaec05c430589be)) (q (w 0x24445c40b9907e 0xd0e2528c048577 0x14d21eec2a5169d 0x24438d87b30432) (w 0x21f445c866300fa 0x1f94418881f009e 0x137c3bf87fb1316 0x136c26e87e5060a)))) (q (q (q (w 0x335402744138126 0xbc43b084cd0be2 0x2e404987fb0fca 0x26c2213c41305da) (w 0x2e4c2af44bb86c2 0x192c25d88371462 0x20ec314862d1366 0x1ecc04885b90366)) (q (w 0x13342f8854d084e 0xbb41788c5f0ec2 0x2e43fd883d0826 0x207c26f877f060a) (w 0x24c26d883109ba 0x13ec47544138fca 0x197228bc5eb1232 0x145c2d78535939e))) (q (q (w 0x154645588388a2f 0x21f433387fb0a2e 0x137440f80910366 0x24c18284df0efe) (w 0x1ecc05c84130fca 0x159c2a84413884e 0x6cc43e86670826 0x207c21387b30122)) (q (w 0x137c26e83050efe 0x2e404987fb0fca 0x104e26e80928173 0xa4c213c14901a1) (w 0x160c62c81868a2f 0xb622a8c83d0ab6 0x20dc11788c31332 0x145c3d980910aa2))))))) (q (q (q (q (q (q (w 0x71c235846900f6 0x104c40f883f05e6 0x7343b087e5060a 0x1c6c1f781d30e7e) (w 0x1fec26f877f03ae 0x14c2209c0930172 0x131c2658321052a 0x1c6c1f784130a0e)) (q (w 0x1dfc0e681d70ec2 0x2e40e3809309be 0x142c3d944138ff6 0x1ec2ad8517106e) (w 0x20c40e387e508d2 0x160c2a680b909b6 0xc82285c09307de 0x141c26384cb0a62))) (q (q (w 0x1c6c39f83ef0a16 0x7340eb81d30ec2 0x1374182877f103e 0xbcc209827d09be) (w 0x2e40e387e5107e 0x2cda209c7fb0126 0xfbc28384690aca 0x1d8438d873f099a)) (q (w 0x1dfc0e681d703a6 0x24c3fd841309be 0x109a209c0b9038e 0x141c234807b051e) (w 0x13c3b983848a17 0x23345ac8836870b 0x1f9428583bd070a 0x104c41c883f038e)))) (q (q (q (w 0x75c38d81cd0ec2 0x137c3bf81d30e7e 0xe163fd80b90126 0x109c0a182550355) (w 0x109e283846900f6 0x20dc3b98cf314a1 0x20c426e881f0c06 0x20fc179830509b6)) (q (w 0xfac3f284131072 0x137c3bf81d70e36 0x109c04980b90ff6 0x1d840e383850f66) (w 0x1cfc0eb871b039a 0x24c26f877f03a6 0x13c16487fb0172 0x137c3bf81d30e7e))) (q (q (w 0xe163fd80b90126 0x30c13982c50295 0x6ac4d6824f013a 0x140460880f900f2) (w 0x9f414287b30a16 0x20e40e3804f070a 0x1c6c0e687610826 0x1dfc0e9873f03ae)) (q (w 0x1fec05c809309be 0x14242938836870b 0x16e441d83650a1a 0x20d4407883d0b6e) (w 0x1f94164883f0f36 0x131c209883909b6 0x1d840e9873f070a 0x24c26f877f039a))))) (q (q (q (q (w 0x109e02780b90ff6 0x9f428bc07901a1 0x132c190803f084e 0x1cfc1c284fd098e) (w 0x75c0e987610e36 0x1fec26f877f039a 0xe1605c81c70126 0x1b2c488854d1721)) (q (w 0x8bc46183610c92 0x1ecc0488b39106e 0x207c0e380930a16 0x1c6c0e687610fca) (w 0x1dfc0e9873f03ae 0x6aa213c7fb0172 0x304407c830300f2 0x1ecc14284268a4f))) (q (q (w 0x1c6c39f85270a16 0x7340eb81d30ec2 0x1374182877f1062 0x1fec3f284df09b6) (w 0x20e405c81c70126 0x1dfa182c3850826 0x13343b081cd09be 0x24c3fd8385060a)) (q (w 0xa0c48440938172 0x21c205cc8070f7e 0xa8c182c5bb0b7e 0x21d424e884a870b) (w 0x109e24e89dc8827 0xc2c285c99b04d5 0x149e35c88890c9e 0x12742a8c97109e5)))) (q (q (q (w 0x162611b8c828abf 0x2bea2c5c21304cd 0x16ec425458d8486 0x17162dd882c8b63) (w 0x1ca22f9c4350759 0x2ac27346038b76 0x320c10b817704f6 0x184617e8237126e)) (q (w 0x190e64182510351 0x199c43e81b3029a 0x5c141807f061a 0x16ec3c682fd0c22) (w 0x190a329c201038e 0x109c3fe464385fa 0x190c0a681770366 0x1134308801700fe))) (q (q (w 0x194c3bc880b1012 0x20b2213c1c70402 0x13cc27a844d0792 0x22244c088b68c23) (w 0x2fb400b86110d72 0x7c427181bb12f6 0x71c21381bd09ca 0x109e30188bf027a)) (q (w 0x1f2a329c0970019 0x18740b3465989c2 0x94c17445f98bf2 0x32a33bc25d0c3b) (w 0x1244c848a7877a 0x63c08b81130716 0x1bac0a681b10366 0x13d445f83050546)))))) (q (q (q (q (q (w 0x111c43e862311ea 0x199c334866f0896 0x27c425782fb146e 0x202443a876f0f1a) (w 0x16ec40d885f0f4a 0x71c21381f703ea 0x109e43f81b28093 0x1962024c0490c5d)) (q (w 0x196638887cf0792 0x2854279843f112d 0x10c421c8aa2912f 0x245c24e88b5912e) (w 0xeb2467c14d02ee 0x1abc318894d194a 0x10d44b048dd8d72 0x237e46e84f70872))) (q (q (w 0x138432c87cb0102 0x19662e1871108ee 0x1dd4467813d0c85 0x24ac0f881c70b86) (w 0x233e24e85e08c87 0x190a475c07f11c9 0xe52321c0490592 0x158c2a449498a1a)) (q (w 0x26362e18b5692c3 0x242c0d884331571 0x28dc4f8866710fa 0x10ce2e187570f9e) (w 0x13d408980871521 0x23d40d881b3031e 0x19a4337887d0c46 0x3c22584470cce)))) (q (q (q (w 0x12bc17d8a3713e2 0x1f243ab800d0f96 0x5fc2e187d30f26 0x53421984e10302) (w 0x2666613886e8867 0x5a219c4331255 0x266e03e809117da 0x21e043808d0bf1)) (q (w 0x29ba2fcc2451909 0x165401049b18b3e 0x54403749b78b26 0xc5c0d8860f056e) (w 0xe242df84390ce6 0x23d427a85e30bc2 0x19bc43e86230dfa 0x112c22386670cd2))) (q (q (w 0x12bc17d8a3713e2 0x170c3e987c90eae 0x71c0d68201016e 0x1be32180490b8e) (w 0xe263a884e30ec5 0x13d2307cbef095e 0x1f2c38883c9146a 0x1d5c3ba84e503ea)) (q (w 0x71c037860f0b86 0x954613406f8c86 0x1bc495464384ba 0x26e62df876c80df) (w 0x21ca4ddc52910d5 0xa5458a49c98b7e 0x124164806e93ab 0x258611f896080df))))) (q (q (q (q (w 0x2502037c06f11dd 0xb240244a258546 0x9ea037c06f0093 0xa0c4754a2b8156) (w 0x1be037894491d7 0x1ba4a1c2a31285 0x113439440498092 0xdc2037c61109e6)) (q (w 0x1c92518c76f188e 0x265e4cb8719078e 0x6d24efc15513bd 0x192c31686b313f2) (w 0x212a51ac28304d6 0x13cc308844d09c2 0x7c427184d4949f 0x66c0c982e694c7))) (q (q (w 0x5c4ed8a3494df 0x8ac2e18711046e 0x23bc0cd819305d2 0x298c24b81c70402) (w 0x10e40da419b8092 0x28dc4cd866710fa 0x1f1c3ab87cb13e2 0x122449588ef8b86)) (q (w 0x66c0fb84d509c2 0x1baa0cdc049038e 0x135653784d50912 0x124531819b181d) (w 0xa8c18282c90337 0x66e02484d50336 0x66c2e189430fa1 0x1f5a024c04909aa)))) (q (q (q (w 0x170c39a419b8b86 0xb2a4a1c44f09ab 0xa3c13b499b8092 0x86c13d4a63846e) (w 0x1b0636087749523 0x43e084810f0e5d 0x298a553c29513ed 0x2dac1864ac38146)) (q (w 0x18c45af81b5135e 0x13cc0ad86b91112 0x1e2c24e88970216 0x206427084e51092) (w 0x2b1e2df885d0f46 0xf1c4358ad913ed 0x199c35784f7077a 0x2440da4ac98546))) (q (q (w 0x2e256cc10b15a7 0x127414180830a16 0x6ec0f988490e4e 0x224c56c878b09c6) (w 0x2b1c4158ac910fa 0x21cc4a081c7002e 0x80a05cc2a30b7e 0x1622285c4e51586)) (q (w 0x142e28584e702ee 0x2e428581bb0b11 0xa8c2df8be90e96 0x26ea05cc0491336) (w 0x1db438782fb050a 0x250400b8be910e6 0x6ec4bd8bed0b7e 0x2e40ff81bd09c6)))))))) (q (q (q (q (q (q (q (w 0x266c1518049038e 0x2e64cd82a3060a 0x5bc0c982bf0555 0x94c2f842ab8602) (w 0xba443e8ab08a17 0x22ac17f88d90cce 0x1dd42d48a5f0fae 0x170c492898d0872)) (q (w 0x139400b81c7088a 0x16a41b245898092 0x26ee24b82be9337 0x1abc2df84f3100e) (w 0x1c5403f8aa110fa 0x2ac60e3830103ee 0x1d6c37c849f13b9 0x1de43e387fd1562))) (q (q (w 0x125c51a46f9838e 0xafc38889db0456 0xc040fb82ab05d2 0x225a4edc017038e) (w 0x276c3ab849f02aa 0x170c4c689170eea 0x13840e385890df2 0x251402484e5002e)) (q (w 0x1be628582e48b13 0x276e180889794de 0xb9251ac5e70a89 0x26342d482ff11b2) (w 0x15222c4c0490b12 0x138411f856118f2 0x159c2c14a6f89ca 0x2b0e0aa88b49563)))) (q (q (q (w 0xbfc49c4ac7893e 0x162616485889593 0xfdc1fd88e3100d 0x2bae444898095c3) (w 0x2bee2de8aed8d72 0x2c4c52f85910ca9 0x1f3457d8839028e 0xb2441f8017038e)) (q (w 0x2c8e33389809627 0xba4115826b1126 0x1fc14181c70556 0x1c6c58982c90602) (w 0xca2155c01703ee 0x22c04281110716 0x6c4509818f09ea 0x188c47a8503171a))) (q (q (w 0x19a4337887d1216 0x127c3cd83090cce 0x1d8417d81551066 0xe2e16487cc8653) (w 0xe9c0e3883f0652 0x138441887fb0efe 0x18142ba450389ca 0x2c4e14288ab1427)) (q (w 0x175c2a688390a4a 0x19542d48bfd14be 0x71c3e6814705fe 0x5c15585030592) (w 0x13943bf84e11062 0x51e2c488330ff6 0x18b4290864b0b15 0x8ac00681b30666))))) (q (q (q (q (w 0xb9449c814d02de 0x257429482ed05ce 0xa0c03f8afb1072 0x1dfc0e381f70e36) (w 0x1384418849d09ca 0x20cc1d381c70652 0x1dfc27088310ff6 0x5c41f838b09ca)) (q (w 0x1952155c1470b12 0xbfc172825317fa 0x51c15582c90f9a 0xaae45f81478b12) (w 0xe2e436855910cd 0xaae0a383850555 0x29ba281c2ff18e9 0x13842d8458985fe))) (q (q (w 0x2b1c3b7458b828e 0x29be27281c70f1a 0x29ba4efc49f13bd 0xaac2c589db0b76) (w 0x51c3178049028e 0x61e15181868557 0xbb446b8b4105c9 0xa0c03f81870b92)) (q (w 0x17220c3c83f093a 0x7dc3b0858b85f6 0x127446081870e36 0x20f43fd81c7107e) (w 0x276e0a388c0830f 0x16e441d82a3112d 0x61c41e82010602 0x20cc27088310efe)))) (q (q (q (w 0x139400b81470556 0x1b461c489793b6 0x199c176818f0616 0xef449c80990c46) (w 0x2be4006862910fa 0x4ec092811f0362 0x55424f81c70202 0x138441881f70ec2)) (q (w 0x9ba036c4e50efe 0xe8403e813b91ae 0x16b4115824d09a6 0x51410985f10322) (w 0x274417f850318da 0x16e441d82a300da 0x61c4ed889703ee 0x1fec418877f107a))) (q (q (w 0x5c0a382ab1066 0x1b60e384e109ca 0x2db426183010a15 0xafa0a3c201028b) (w 0x1224174418785da 0xaae17f825314a6 0x94c59543a18b52 0x1241d082ff0a17)) (q (w 0xbfc5fe43a189ce 0xe8444bc98d0b73 0x1221d0c06d0092 0xb9a4edc3a10a06) (w 0x2982537c5f10912 0x263457dc5a91a32 0x12427383a113b6 0xbfc58143a180da)))))) (q (q (q (q (q (w 0x187617f861c93b7 0x225a49dc93b09e9 0xe840dd80490c3a 0x16bc14f840e8743) (w 0x18741748209049a 0xbfc638429f85fe 0x2c0e14f8489112f 0x1be037849f1461)) (q (w 0x22fa518c3c70fad 0x16fc41543a18742 0x29061428a409657 0xe825a0c3770a91) (w 0x18746444b458592 0xbfc30ec2e70546 0x139c5a7c1bb168f 0x2d141d0804900da))) (q (q (w 0x2d5e1c282e696ab 0x17c412981910609 0xbfc30ec61d0912 0x1241d08b4516aa) (w 0xe861428bca8093 0x1eae1e387ab1841 0xbec1e4828311f5 0x20fc38d876112f6)) (q (w 0x138c41987fb103e 0xa143d548fb8402 0xa1458a88388f57 0xc340d98778968b) (w 0x13d435c88890c62 0x5c5da899710ee 0x19fc205840e96ab 0xef41e183bf19c6)))) (q (q (q (w 0x1c5c38687210e56 0xc2427a827d04fe 0x199c357830d1302 0x2d6647c8980881f) (w 0x6cc3858b638792 0x2402207c40f10fa 0x1de438a81b30792 0x2ed40a68b55081e)) (q (w 0x21dc49d440f802e 0xfca480c017132e 0x240456a85830732 0x8ac12682510352) (w 0xbf4207867705d2 0x1e3a1ccc017176a 0x125c0d4440f9862 0x207c174839904a2))) (q (q (w 0xe6617e84e702ee 0x199c44982bd04d9 0xa0c4c08ccb1277 0x1e0c3ff87d10e3e) (w 0x71c0f88bb50732 0x4f400b804900da 0x12403681c711f6 0x19dc3aa413d802e)) (q (w 0x30840a683bd1072 0x21f447a81b309ea 0x2444f886670cde 0x20fc3bf8761095e) (w 0x21ba1ccc7fb103e 0x60a3aac76b05f6 0x9f45a548fb80be 0x22ac18684f50eaa))))) (q (q (q (q (w 0x2d2e33386af0612 0x2d563b58155108d 0x30845b6c8f71155 0x5c0e383989723) (w 0x109e21389f09727 0x7dc0fa8b931065 0x4f6024806d027a 0x5c4cb887704e9)) (q (w 0xce619c845e84eb 0x13d427b8383094e 0x1a4c35c83ab075a 0x20fc38d83c915d6) (w 0xba43188a6a88bf 0x240427a822b0d72 0x4f446044a7932e 0x51e0a384e6827b))) (q (q (w 0x20c424f852709e9 0x7c427181bb0ec2 0xf240418283028e 0x71c3fd881f0e36) (w 0x4f400b804900da 0x6ee4528666828f 0x51e02481471065 0x15e2293c5250a41)) (q (w 0x25d413683ad1536 0x199c3368893129a 0xa1406c82ed0616 0x2445818839078e) (w 0x1fec40f84e70efe 0x160c1f384d2914b 0x1b363668b8c9203 0x20cc0fa81c71149)))) (q (q (q (w 0xa5468b889694d7 0x6ec1864a9b8ace 0x53c1df84548377 0x6cc22c84f509e6) (w 0x199c337887d11ea 0x12b4254867e829f 0x225c214890088ab 0x240614a82090ace)) (q (w 0x4f40a38a6b1181 0x4f6024806d002e 0x20c0dd41478592 0x7c43bf82fd0506) (w 0x162a535c81f038e 0x29ac1008761022a 0x1c6c3fd8833038e 0x7c40a284e6822b))) (q (q (w 0x29ac5a7820094d7 0x20f409e8115107e 0x12400b806d028e 0xbec25785c8822b) (w 0x6ea09ec83d107e 0x9b22e4c09105da 0x199c0a788930032 0x2442e4830b11ca)) (q (w 0xa1454d8838829f 0x203c0e3814f14d7 0x7dc3b0879b106a 0x2d3e00b81f50efe) (w 0x54400c85ff08a9 0x6cc136845901ae 0x19bc43e889311ea 0x172418588e50cce))))))) (q (q (q (q (q (q (w 0x2d3c53581518122 0x1d84273877f027a 0x20f408a81f703ea 0x1e6c41987fb103e) (w 0x1b40e3880f106a 0x1260a38049002e 0x235c115821304dd 0x1b6151819113a2)) (q (w 0x4563b1858b1099 0x51e179811911d5 0x1f9c3e7871d109a 0x1c7c0a387e888b3) (w 0x22d20a3c8590fa2 0x170c3e2458b82c2 0x162c24e892a8b93 0x11640a388eb8b92))) (q (q (w 0x13840248017038e 0x24ae270891688b3 0x243c1418cbf0fa9 0x17242e1898d0e22) (w 0x29ae04980171256 0x1240498459038e 0x13940248093181e 0x127c2e1875688b3)) (q (w 0x13842e489170b16 0x303c5a7c093128a 0x71c272845903ee 0x139a22cc0490126) (w 0x24c0d681470cb2 0x2e4e2718c0e828f 0x139c5d2c6591289 0x2eb604981c7035a)))) (q (q (q (w 0x1d5c1e482830511 0x170c3e587cf0e22 0x2e4c00b84e703e2 0x24c22c8bad0b92) (w 0x12404989450092 0x2440a984269727 0x1f2c3ba87dd0eae 0x2192213c5c90b86)) (q (w 0x21aa5d6c8631a26 0x2a565d6890f152a 0x2eb614285e90f11 0xb642df822f1529) (w 0x199c185827d050a 0x6cc314887d1222 0x1d5c04882f102a6 0x17242e187cb0eea))) (q (q (w 0x7dc00b81c7084e 0x24c22c8b9303ea 0x12404988bf0092 0x19bc1864427924a) (w 0x296e52d8c2688b3 0x6d421c88dd1129 0x31c246ec3c9111a 0xb242134a958606)) (q (w 0x109c0248930884f 0x45608a884a9727 0x33725e4c44d157d 0x16c42dd8729111a) (w 0x303e141860297df 0x16ec3b74bef97de 0x16c42c5849f182b 0x71c5c98bef03ee))))) (q (q (q (q (w 0x109c0248093002e 0x2e4e213862f09c2 0x16ec39488dd1059 0x303c0e381ad176a) (w 0x5c2138b930126 0xbc460a48dd8092 0x6cc0a98c14981f 0x30ae185866710fa)) (q (w 0x30ac618c0910b89 0x54c1164c2b981e 0x30c42dd876f045b 0x24c446e81f7181e) (w 0x1240498017038e 0x109c3178b93084e 0x109c272893291bb 0xa0c55f4b9391ba))) (q (q (w 0x7d43af88210e32 0x1f8c22681f109c6 0x1ba607c82d0efa 0x7d43f3871315da) (w 0x71c3bb81f109c6 0x30c60f8893280df 0x1ca43848bc90e39 0x212c144876e9793)) (q (w 0x2f241e485bb0513 0x303c618820109c6 0x109c46e8b9300de 0x1be02480170126) (w 0x1bc0fac1f51265 0x180a037c42711ba 0x5c037828303ea 0x237421380490126)))) (q (q (q (w 0x162a037c4270c5e 0x109c45b41f5893e 0x126024806f0126 0xb62037c3610e45) (w 0x19bc330830b04ca 0x109e43e8b2284cb 0x237641881190f9d 0xa0c03f82fd0375)) (q (w 0x5c5d88b9383b6 0x2e4c00b4bb18592 0x180e301871a9727 0x19625c9cbb11726) (w 0xb242e2465983b6 0x76c46e8cca9763 0x11643038b8c91bb 0x170c0ed87571793))) (q (q (w 0x5c141807f11ba 0x23765d784e11726 0x1fc213c4271719 0x237438d88310ec2) (w 0x2e4c0ed801709c2 0x1f2c08c8cca91bb 0x23740ed881f0e32 0x223451d48dd802e)) (q (w 0x113444a83d308aa 0x1d8c425844d949e 0x76c421879d1022 0x28ee00b807f0506) (w 0x138451d8bc91829 0x1fc57586b90506 0x1d8251dc1db002e 0xb2451d8831084e)))))) (q (q (q (q (q (w 0x13840ed801700fe 0x1c745638708884f 0x76c27084270e36 0xb24226882c884f) (w 0x11dc1418aeb0d72 0x20945da87190ebe 0x139c40f880d0f32 0x6b45c988dd084e)) (q (w 0x140a213c1db002e 0x158c51a444d8a16 0x843de85ab0642 0xef4364450b8a1a) (w 0x17c22b1c8ab19ae 0x1552226c2bf089a 0xff42214555852a 0xf441e68699042a))) (q (q (w 0x127427984f90d5e 0x22cc1e68b3c842b 0x854222844b088e 0x153c2fa85ff0d06) (w 0x142c45a87d502b6 0x1f243c987d3093a 0x85600b80850116 0xc0427cc56317f9)) (q (w 0x5c14282150fba 0x26342e1892b03b6 0xf842aa421580fa 0x2a7c15f87dc8ac7) (w 0x1f5a341c497093a 0x1f40d78563042a 0x170c4c68683116a 0xf5a10ac1db1256)))) (q (q (q (w 0xe0431b86951156 0x112c223843108fa 0x199c35784f309ea 0x6d4314887d12a2) (w 0x19dc32e43d783b6 0x222445587d707c2 0x8541eb89f90d72 0x1f2434188b5029a)) (q (w 0x24ac2e1898d0fa6 0x2de05b81db002e 0x9340068039018d 0x1e41748475047a) (w 0x199c455421585fa 0x1a560d883d790fa 0x20c41af850b106d 0x14cc1ac435f89c2))) (q (q (w 0x1344562846d07be 0xd7c41f8301057e 0x19bc48586fd11ea 0xccc45586670cd2) (w 0x5cc0b7800d0072 0x158c41c8215029a 0x5c03e86550b82 0x1a021afc7cd03b6)) (q (w 0x328a1efc839052a 0x6d415e81bb05da 0xd7c1ef828507ae 0x76c00b80b70f9a) (w 0xaf644488aa816f 0x2b0a1afcb6d09e5 0x263448b87570d06 0x2dc27081db0b86))))) (q (q (q (q (w 0x13e2285c049084e 0x2e3227cc28505fe 0xf7c27c807d07ae 0x1d84194883f0caa) (w 0x2dc28588310f9a 0x109c0ed80170092 0x1f2a05bc8c109c2 0xf5e40f83298b86)) (q (w 0x8f417440b7816e 0x13e616480b687bf 0x49404f821d17bd 0x5cc2d1450b8072) (w 0x5cc285800c8ac7 0xc14540468382de 0xa8c17e82e68d33 0x28d603c81a691bb))) (q (q (w 0x237454088dd0609 0x240c143058d06 0x22d42d84683800e 0x16c65408bfb03b6) (w 0xc2406689070cdd 0x23760c882ed04aa 0x237208acbfb0229 0x237604c806500b2)) (q (w 0x241e18488ab0ea9 0xf8427a86b91112 0x21f45a54a3b877a 0x27fc03e856d0366) (w 0xc7c1be8a3b0776 0x143428d85190b6e 0x47c59980f119a2 0x16c463788dd0306)))) (q (q (q (w 0x5340ed801717f6 0x31fa28dc1ad09c2 0x278c1ed839300fa 0x2ccc07884d300da) (w 0x16b40c185f1023e 0xa8c6368ac90a06 0x138417f81db002e 0xb0462b406d835a)) (q (w 0x1b42878c890a06 0x146c2c482ff1202 0x2dc27c830509c2 0x151a036c049084e) (w 0x1d821edc677047e 0x4540aa851b982a 0x76c37582a30b62 0x2dc27c830509c2))) (q (q (w 0x1b45a3806d084e 0x207a036c0b709f2 0x1b605b806d1762 0x2de1d683391129) (w 0x76c407883508bd 0x9440d041158122 0x452182c2fd05d2 0x4b400b85c70cb2)) (q (w 0xce617e83de822b 0x1b41d3811509cd 0x2b542534115835a 0x9340d384971616) (w 0xbf433b82e904a2 0x45446043df82ee 0x1b41d384e7028a 0x2c540cd4115835a))))))))) (q (q (q (q (q (q (q (q (w 0x6ec07c824d050a 0x76c17e830505d2 0x9345a241458122 0xc1417481bb01f2) (w 0x2440ed814505fa 0x232a0a2c177002e 0xd9a0cdc2e715fa 0x16141f683e71616)) (q (w 0x76c0dd82851072 0x514460436782ee 0xe9c2738049022a 0x2d5a08ac1ad00da) (w 0xf7a0a2c2fd02ee 0x12400b809103b6 0x6b403683a709ce 0xd9c1a78b0a87bf))) (q (q (w 0x9340d3813f01a2 0x320c17e8079060a 0x45416483df028a 0x5c048804902ee) (w 0x6b403683a709ce 0x12b425480b6822b 0x2bac5b186930d72 0x20d438d87610792)) (q (w 0x76c0968659101e 0xe9c27380170122 0x171c08a81ad00da 0x516471898c816f) (w 0xc24176844d0865 0x12240d9887d0cce 0x23ba1b3c1db029a 0xbfc3ee43df83b6)))) (q (q (q (w 0xc24333887d1542 0x1f5a1f3c1db05da 0xa142e188df166a 0xf7c1f381bb04fa) (w 0x5c04881db06ce 0x6b403683a709ce 0x22941cc41bb822a 0x76c0d680b70376)) (q (w 0x45400b806d074e 0x6ee16480b79182 0x16ec3b789f110e9 0x5340d9887d0cce) (w 0xbb430e436783b6 0x21f433383670612 0x2440ed814d0366 0xe143754367802e))) (q (q (w 0x45405b81bb06ce 0x1b40d683a709ce 0x76c0a8814e8377 0x20e454d871a829f) (w 0x4f40a782850506 0x1e6c3b082c9107a 0x2dc0dd880f106a 0x1b41d384e7022a)) (q (w 0x1b60ed8017035a 0x2de00380090311 0x139c0ed88eb1255 0x4560368093035a) (w 0x24c08a84e10651 0xa5455b411580da 0x245c4dd88b4827b 0x76c0498303131a))))) (q (q (q (q (w 0x5120a7c4e1029a 0x3dc20381458552 0xc0c03c81a101f2 0x24c535814f09c2) (w 0xc0c51a414f83b6 0x4540a7832882a3 0x45603680930092 0x9f406883bd11bd)) (q (w 0x76c0068039061a 0x237a0a7c0790122 0x53a0ddc5c31462 0x6cc43e86670092) (w 0x5d40b88091029a 0xe9c27381db028e 0x1b40498115035a 0x10dc0da414f802e))) (q (q (w 0x253447a83ad112a 0x199c33783bd10fa 0x95409f830901a2 0x76c0d381a305da) (w 0x76c0dd436780f2 0x2441b384bd13aa 0x5c0d683a709ce 0x76c0248147029e)) (q (w 0x24c08a83a7002e 0x76c5d2414780da 0x5c42488144829f 0x51c261814f02a2) (w 0x12408a83a709ce 0x4560368093035a 0x2cfa0a2c0f90345 0x4520a3c30309a2)))) (q (q (q (w 0x76c5a741158592 0x8b20a7c06d022a 0x17242e1875705e2 0x5c0a783290122) (w 0x454036809303b6 0x12742c541158592 0x16ec4258875029f 0x6ee27081db1262)) (q (w 0x76c0d6888d110d 0xe163e08866845b 0x21f41e888c71175 0x44c18686670d92) (w 0x206c176822d022e 0x126c24c87a510be 0x5c0ed884b0b16 0x190459c8866845b))) (q (q (w 0xe663d2881b0572 0x8b42f8856710d9 0x6ec2df839905da 0x127c3b78497002e) (w 0x138442581db0b16 0x21b41f08ab0845b 0x2fbc116827d050a 0x76c00b81bb09c2)) (q (w 0x230404989310b76 0x25aa0ddc06d022a 0x542116c09103b6 0xe6617988750986) (w 0xe64484849706cd 0x10e444681b3029a 0x237c1e48729045a 0x20b404881db1856)))))) (q (q (q (q (q (w 0x159c43a422d802e 0xa1443682f306cf 0x6d431382b48733 0xf7e2df843909d6) (w 0x5745438ce712f1 0x76c1ef8a970366 0x160c2a6839906ce 0x237c1de83bf0786)) (q (w 0x8b413e828510da 0x217c3d2882d0122 0x5c49881db1036 0x4540dd84e70b76) (w 0x6b4024806d0126 0x456029836880db 0x6ee186893b12d5 0x2ff2116c2f10e11))) (q (q (w 0x251a1b3c5610606 0x1b442b82c900da 0x1b603688330b76 0x20cc4a282c90c5d) (w 0xe661bd854886d3 0xf7e27084e50f01 0xf7c3be84e31041 0x245c271892887cf)) (q (w 0x1b449443ed80da 0x8560b68214884f 0x79c17d829b0615 0x20dc32a82150ec2) (w 0x310c342429b893a 0x82219c16d15fa 0x195467886691362 0x1d840f382fb0616)))) (q (q (q (w 0x20c38d829b0866 0x139424e85c3103e 0xa6e478807d1802 0xba40e2823d1889) (w 0x1a7c23e443382da 0x1c3c17d84310616 0xd84219875703ce 0x1f7424e84e50f96)) (q (w 0x2bf462281c4886f 0x30843eb444d82da 0x2634337879111ea 0x1d5c0f382fb0616) (w 0x127421b87d5089a 0xa6c3e687cb0fba 0x24a14dc07d09ca 0x5c14d84378b92))) (q (q (w 0x230421383ed0092 0x8ac1e488fe8537 0x5b410a82e90e36 0x20e210ac4e5103e) (w 0xc2c294866719ca 0x8543b081e705f6 0x195440f883706c2 0x856272849d0b86)) (q (w 0x5b40e281210335 0x1d840f389048337 0x33c4010859f0336 0x127410a85c30caa) (w 0x7bc2de895c8337 0x9c014871b0a42 0x195423a88cb0d0a 0x9ac32688f50b86))))) (q (q (q (q (w 0xb9c174822b00c2 0x66e0cd81c10386 0x1c3c22c84351941 0x1f2c219875703ce) (w 0xbec4ca41c389ca 0x2d443ab822b03ce 0xd6c1b087d5089a 0x13943e5898d0386)) (q (w 0x1c441e48cba8387 0x345d4809b0a1a 0x1934348898d08ea 0xba4115806104d6) (w 0x1f343e581c30382 0x109c46084e50336 0xa6c1f68049002e 0x175a0cdc43711e6))) (q (q (w 0x15ac66b846d07e2 0x1f3a0e1c5a917fa 0x1c2210ac77509c6 0x9d414dc1e703de) (w 0x82433b816d0386 0x2ff42d484e50092 0x19da0e1c2bf092e 0x70e5fe81c30382)) (q (w 0x230403689270caa 0x1f340e1898c84eb 0x230403682750eea 0x24ca0cdc19b086e) (w 0x87400641c38592 0xb9c49c817904eb 0xb2434c82a313a2 0x1b40e183ed8246)))) (q (q (q (w 0x24c4164819a87e3 0x24c20cdc19b07e2 0x1b6452043f18592 0x11362ad8a728867) (w 0x11663eb85c31071 0x2e1c38d445f850a 0x263223ac5c30caa 0x1f34244c7111a26)) (q (w 0xa0c13e845f08ea 0x66e460819b002e 0x1134286855d14f1 0x15641a78c12889b) (w 0xfc223acbf513de 0x1b40cd81c307da 0x209c2a788288337 0xf1c2fb87d48387))) (q (q (w 0x170c3eb87cb1296 0x17dc06943ed931a 0x20e43e683c70caa 0x97412783ed103e) (w 0x2302069c49d05da 0x117c06943ed8c86 0x5c48b88f307da 0x109c27184e50336)) (q (w 0x34c17f843681a7 0x26e43b040d38336 0xfb610e8bdc8337 0x1a6415189d10dd6) (w 0x1b460f81230592 0x5ac50e442781a6 0x34c21383f088bf 0xfc6127854681a7))))))) (q (q (q (q (q (q (w 0x3ce2cb80f30b31 0x2b542148ac509a5 0x1222213c5ed0be2 0xb243eb44298b86) (w 0x122416484288913 0x55c3b744a78b86 0x12a624b84cf1146 0x3e414c840301e9)) (q (w 0x1dbc16a809b001a 0x55c30481c5143a 0x12ec4d586d1029a 0x16b425485eb0a9a) (w 0x13944168361045e 0x17bc267876e81eb 0x269a254c2ed05e2 0x3d4433838b15ee))) (q (q (w 0xc842d684a91096 0x1ca4091853112be 0x129c460869910da 0x9f42dd84e509c6) (w 0x3d65d68283050a 0xa0c142827d094d 0x5c06982d10126 0x26c456800c8717)) (q (w 0x55c0e28a1d0ede 0x8bc1b088a3029a 0x139441684e31096 0x113443344a78246) (w 0x1ca4179849d094e 0x248c34c884b10da 0x1394271838b1182 0xa0c142827d0b76)))) (q (q (q (w 0x34c168809301ea 0x307c024806d002e 0x190c10440f580da 0xe2e164898d0b52) (w 0x2ff44bf854d0865 0x190428482ed0a82 0x1f54117836101e6 0x1f243e585a9121e)) (q (w 0xb444c682150f26 0xb2427285bf0b86 0xe2e2e1838b0912 0x7bc38882950851) (w 0x2c42214c5c314fe 0x1784380897514b2 0x1f5428680210b3e 0x10a43eb83c70bee))) (q (q (w 0x8543e582f3093a 0xb242e188f3131a 0x18421c5c4e50716 0xc0c1444429892e) (w 0x257c2c18427077a 0x17c2213c567052a 0x19bc18188f50852 0x7bc1e489810512)) (q (w 0x138c2b384270e52 0x31a213c4e5105a 0x17b404d803904b2 0x315c1528591001a) (w 0x682214c123058e 0x874006816901ee 0x1ca403c845f0852 0xa2418180d903de))))) (q (q (q (q (w 0x138c213886d078e 0x16ec272882d0d32 0x3d41c588c10246 0x5c06982d10126) (w 0x226a06cc04900da 0x14345d1837b0722 0x1ca422f84a710ce 0x5640f381ef0ede)) (q (w 0x217c40d84e50ade 0x212c24e82f30246 0x2a3c451415989c6 0x93c1ad837b0726) (w 0x2e0c5d1822b04a2 0x1ca4433845f0a1a 0xf1c5ba82890bee 0xbcc24e815910da))) (q (q (w 0x20b409180d91246 0xe2c46086991096 0x1b400b84e509c6 0x24c2dd85bf0092) (w 0x307c07a80d305a2 0x5942fe404980da 0x15141c985f080db 0xb243e840d387e2)) (q (w 0x1241b440d98b86 0x3d612e85468093 0x29e2036c16300d9 0xf0c1fe40d381a6) (w 0x11f4044808f077e 0x24920acc3af0752 0xa5438a41698092 0xa261de83c90b06)))) (q (q (q (w 0xda61ad84970929 0x17c21c5c1910fbd 0xff62a283f1090e 0x2992213c1cf0eb5) (w 0x159432e4429845e 0x5a616481688867 0x113640485bb0ff5 0xa22024c04902d2)) (q (w 0x5a61e388050ace 0x14342b083fd01a5 0xd840aa89e881a7 0x1e1c66e872287fb) (w 0x764384445f8fda 0x140c5374489839e 0x1fbc1178862894f 0x12245c7870a8953))) (q (q (w 0x1f8c04887768913 0x12f635a87ee895b 0x2112268c1cb0ec9 0x24e40c1445f88be) (w 0x7b440244d385ce 0x75439c44f98e92 0x7b4397453183b6 0x239c33a455b83b6)) (q (w 0x22d42c5814d0fbe 0x161632288088acb 0x25042b285bb092e 0x113c4ef875b0bb2) (w 0x1ce429887fb0216 0x98c02487fd0ef2 0x1d322b2c4e109d2 0x281a2ccc5bb0216)))))) (q (q (q (q (q (w 0x172656c85b1878e 0x1ae43188ad90ff5 0x17de22787fa8bd7 0x1ce40b485eb09ee) (w 0x13a413180490a62 0x15962b287790ff2 0x25022f5c3230a41 0xeac1b0880301a6)) (q (w 0xf2427b86af129a 0x1ff427287f90106 0x12439c844f09c6 0x15943fd84e904c6) (w 0x158425d880281a7 0x25fc4a08bfd0a9a 0x187627b86af0c23 0xb9c26780e501f9))) (q (q (w 0x1f7c0b681510342 0xb3c0b480790c3a 0x138c3fe84e50ff2 0x98c0248739089e) (w 0x1c540f987fb09d2 0x34e181856501a6 0xe2a313ca2505cd 0x5a42d4861d11b2)) (q (w 0x113c4a087f9059e 0x1fec27480490e72 0x139413184e30ffa 0xa64570438b8aca) (w 0x1f7c0ab862505ae 0xe2c17682cf05fe 0x1ae435786091216 0x34c3ad849f09e6)))) (q (q (q (w 0x1ce422784e30ffa 0x1fec27482630092 0x16bc07e40d38aca 0xe2e2f781ab170a) (w 0x18443ef816d0c4d 0xe2c24b84f10d5e 0x1fe4167816900f2 0x113c27187fd09ca)) (q (w 0x7843ad81c70ff6 0x1ce406981eb0e2a 0x159427482630092 0x34c0f0875b0606) (w 0x13a413180490e72 0x5a667e883e81a7 0xe2e3af84af105d 0x20fa197c37d065d))) (q (q (w 0x6322b2c74f089e 0x7ac397412f825e 0x75438341d983b2 0x207a0ecc1d90e16) (w 0x334c42545c58b8a 0x187645888388c23 0x20241de825913ed 0x20142dd88df0512)) (q (w 0x2cc3fc8bcb0b92 0x1de4298873909c2 0xa2627482630092 0x1ae431889e10ff5) (w 0x1ff40b0849d09e6 0x1f7c39c880b0512 0x98c02487790a62 0x12439c85f709d2))))) (q (q (q (q (w 0xa2606984e904c6 0xd6c1b08aef1005 0x11f421d81588b93 0x1abc4a6890b0b92) (w 0x20043cb84f31282 0x2a9c4024159893a 0xea22fbc3bd078e 0x1abc4a6890b16a6)) (q (w 0x20242e485f709e2 0x7ac38a89410b76 0x1fe424e844f02b2 0x138c27287fd0166) (w 0x34c39c880b0512 0x2ce27482630092 0x1fe422789dd15b1 0x14c439c84e10ff6))) (q (q (w 0x13a413180490ef2 0x2e412881a68513 0x5dc3fd82e705d2 0x12bc3fe875b05fa) (w 0x202c2748497093a 0x189e0a689e08bef 0xa8c31882fd05ce 0x277c49f86b90eb6)) (q (w 0x1ff4227810b09e6 0x6cc3508c288cb3 0xa2432c87fa8d0b 0x1ce43bc85310bee) (w 0x34c27482630092 0x10ac07e42898166 0x2e407ec1a1034e 0xba417382510542)))) (q (q (q (w 0x2e6274816d05fa 0x1ff427281590ff1 0x1ce4227880b09c6 0x98c02482890ff6) (w 0x1d6c0f080d309d2 0x2cc14487fb0172 0x98c02480d30e72 0x944e840b389d2)) (q (w 0x1fd40b0884c8173 0x20ac1e4872681a7 0x786048894e82b3 0x1f9a144c3c70e79) (w 0x270a215c75902aa 0x22143b145f787aa 0x12bc6234659941a 0x113c41c469f977a))) (q (q (w 0x270442346b58e92 0x1e465e388368e1f 0x1e9639b844f0fc9 0x217e396844f0ec1) (w 0xe6c66b4887895e 0xd44021489b8ada 0x1c9a021c0c7019a 0x7406143519962)) (q (w 0x21de13188768187 0xce2087c2b9021d 0x7c45d3433982e6 0x183e2ec860e914b) (w 0x329a456c0eb18d5 0xc745f948b1854e 0xe3628a838c916b 0xff245dc1d71995)))))))) (q (q (q (q (q (q (w 0x73c00943fd8396 0x73e1a68b2e8027 0x15c21a6c1e7146d 0xf241d545718606) (w 0x237618e8c1a918f 0x214246fc32306b1 0x42c50648e78a9e 0x12a4143872291d7)) (q (w 0x19f43f248ef845e 0x1c740e887408cfb 0x74438447e58f02 0x2406507872e91e3) (w 0x23c648081c911e1 0x241641b84530e8d 0x315a493c2a10019 0x13443c1492b8432))) (q (q (w 0x81a244c4890e3e 0x18cc119863f0002 0x145461740018416 0xabc11080010a22) (w 0x230c21482d904de 0x24444d9864b045e 0x60b086290c5a 0x1c2a105c8c50f0d)) (q (w 0x23c4480875103ba 0x30844868c2883bb 0x1e02110c157093e 0xaea119ccb51956) (w 0x9ca157c0910002 0x155a15dc2c1046e 0x9440214429812e 0x156c3bc44d184ee)))) (q (q (q (w 0x7ac38a45118a62 0x9a41d0826e8a2b 0x1f7c0f687368743 0x127457188ce8aaf) (w 0x18fe1e38bf68c67 0x231611e82ff05d1 0xc2a467c92705cd 0x145439c489d913a)) (q (w 0x109e21387788a2b 0x33a2478c49f1841 0x76c3a84901848e 0x233a213c42703ce) (w 0x318c3fc49118602 0xc2249dc8030ffa 0xe1416c493f85da 0x257e0ff8042928f))) (q (q (w 0x1b1a4bccb0d119d 0x3c42ce46c796be 0xecc1bd49a781de 0x7bc0f687068767) (w 0x1e1c614877c9357 0x1d6c0f287149363 0x74c39e429b8536 0x256e4ad814a9373)) (q (w 0xbaa4ddc23704f5 0x8b438949dd8486 0xa14323422d8612 0xa142ba46479156) (w 0x27a65cc87e693bf 0x2b2a4f7c97f0a75 0x322c2ef410f821e 0xbec4e049ff8456))))) (q (q (q (q (w 0x1c4457387d6941f 0x18141834a1d8f96 0x1c445cc87c48c0b 0x28c607f814a944b) (w 0x213251ac2f31145 0x28de434882f1852 0x21121bcc39306f1 0x8bc47f470f8e1e)) (q (w 0x31242c1484586c2 0x293e04087089477 0x29660eb81cd0e11 0x1caa532c16108fd) (w 0x1a845324a6b8102 0x32f43c146a1910a 0x1c620ecc1d90e86 0x29be41187f903de))) (q (q (w 0x1d6c39c81c90ef1 0x2a060e9872c94e7 0x2a3e0ab82f71145 0x13c254dcb9f0ff9) (w 0x20c47f490d921a 0x1d0c0f4871e91ff 0xe141b549ab9356 0xc8c598436b90ce)) (q (w 0x25d45fb853b01ba 0x1bec380894d12fe 0xd844e0854f078e 0x1b5e07586d681bb) (w 0x1c064e089151851 0x2a0248acc0b0f11 0x239c4294a81839a 0x1a5e34b878691cf)))) (q (q (q (w 0x27ca54fc54f0975 0xbc44514aa786c2 0x1d94657822f02ae 0xbc44c54ab790a2) (w 0x1d940e687829317 0x1a5a561c4270ffe 0xa4c13c469794ca 0x292a565c219158f)) (q (w 0xf1c3c44a4b8636 0xd144484ad58efa 0x2b8e142830695c3 0x14564d585150ffd) (w 0x2c02500c22f1401 0x166a34bc69702c2 0x32d416b4aeb8bca 0x2ade55b87fe85af))) (q (q (w 0x5a457c8af1009 0xf1c27c4afd92c6 0x1cbc0ef87509603 0x1df2539ca731502) (w 0x23fa540c75f1572 0x201438a83610796 0x331a47fc8771006 0x2d5437749039206)) (q (w 0x1eda377c8630f12 0x8dc17447b78b1a 0x2c5610d8b72961b 0x168a597c8cb0dd5) (w 0x2cc60c8867500ca 0x20bc41381c30a79 0x16342d187b6904f 0x1e1c55387888b47)))))) (q (q (q (q (w 0x239c42c47b78f1e 0x240e48189c091cf 0xc2413e82ed179d 0x2cce5da826a9383) (w 0x2cd63ad86cd1005 0x2cf6040828d12d5 0x2d163a881e30e15 0x1dd24e0c9c10619)) (q (w 0x1c425a3c7d103b6 0x1c163ba87d70e0a 0x6425a5cc250f0d 0x2d125a7c67500ca) (w 0xa644c74a5994b2 0x18ea4c7c219058e 0xaec175463b9922 0x14fa15dc2770382))) (q (q (w 0x26ec00b42eb86c2 0x2d4e13b8016968b 0x43e084810f0ee9 0xbd2547c4a5151d) (w 0xd6217ac8b504b2 0x24621acc029003a 0xbd626289cf05ea 0x1f8c3f686cd0eb1)) (q (w 0x221465b46cd8fce 0x337c38d4b578362 0x2db604081b496c7 0x152a5b9c24516a1) (w 0x6d22a5c24518f2 0xa144034b7580fe 0x2e3e17d85e0970f 0x19fa5c9c23704c1)))) (q (q (q (w 0x17aa5cfc45708b6 0x253413683ad0426 0x7a418686671126 0xef43df872706a2) (w 0x197413e8291052a 0x2944287855d184e 0xb2426e874b1056 0x19543ec8b1d100e)) (q (w 0x137459243518a5e 0x14bc1a88b1f0a1e 0x10ce1f1843286a3 0x273c2f5c5670cb9) (w 0x10cc4e38a5f0b5e 0x21fc590435186a2 0x19c258fc8b90867 0x42c59e4ba58a4a))) (w 0x2eb6164874a974f 0x5d3c727174e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(1,36271648783038509220282407),(2,14794586003383372562438),(9,2535548817783202240660741470543901),(11,1425454),(16,9187577560622870315190),(33,53198639705774138227523718),(36,15033811097),(39,12483739734),(42,8302025743848803926161),(54,122407096840672632358789126),(55,8633724794875492786192),(67,14955417426364607916704153666395979791),(73,1523798),(88,927837191354318991),(89,100611824025647),(91,981886983952621703),(92,8965959893569615552647),(93,129204898627759),(97,14026924169),(105,9298140900131283918875),(108,1121519462786007127),(110,309519165923789313520307920956),(111,136905372819632),(121,1099011914909302966),(122,129207784415402),(126,56825417187140972361957516),(132,100065758928919),(135,100066162573335),(138,12175328513094859710491),(151,5760432135305116150217077826986007),(157,3793251322183626716508730083762190),(158,132506923630737),(162,66498779112442267255906444),(163,16980222109),(167,37782510941182860168790047),(168,9335043381186522202257),(172,8929151952371149709393),(180,1134992874514653270),(194,981886983952629915),(195,1139547611231649853),(200,1094478076094898346),(205,16241623068),(207,121508719665298),(220,6493974576207536177288),(221,19647073926784454924427278),(225,8855491110951476633678),(231,1135044011537080521),(236,1008893188151312417),(238,711654513233231905),(240,279803768576604378913216659487),(250,29319808824921777947009053),(259,1324087979945549830),(260,139104597450940),(261,747786512751789650465547075598),(262,23757471843),(264,720663361888641039),(266,100061598367774),(272,279806791223248854758038175773),(275,2974031),(278,96720928460606464999030800),(281,981871590654828571),(282,66498926925102680015872140),(306,1059696320886729280101571313679),(314,100616522317962),(320,8782736492798451267549151449448495),(324,7600743167640612773912),(325,1292559484488859662),(333,85771571437601),(335,1139547611097161882),(341,1139544862049919163),(342,8929061901822569136274),(343,2312459641490674747247342876098591),(346,517249969341432039186687935647780430217282),(349,6899906539067949793439),(350,1950120765420855328),(351,1139547611231649980),(363,94906506713487256108621874),(369,6936818042713054355603),(373,13355929156955451023402),(378,1139547611097473245),(386,842261101785858196),(395,297140974714950986839901093940),(396,14794739153262386675778),(404,113261912186958),(405,212947450041573385342862573574),(407,4746623651983399795855580090941575),(408,133606434652190),(412,12550643851),(417,1032515441575152628214060523546),(422,563003285641371677),(424,1121529364297293938),(425,119310502117542),(426,16175079625),(428,8560262142083443318919),(431,34155733486843122430631968),(434,1099011914909565140),(435,1139547611231772829),(436,986403777450582091),(437,337598991677406690229001257338119525982234),(440,12987052816778589241376),(444,1053963823470985419),(450,9150639005139001606187),(452,85767947010076),(453,9298086840441269624910),(454,37480722275694266527842370),(458,129207784546474),(460,71335294308875746952953994),(464,91281500151093737711550502),(473,8043721780623295242378),(491,13825917006),(493,129207784399002),(494,1094498968963309715),(495,13892272158),(499,6040436766),(502,842273746840707227),(504,129758144512189),(510,34156102417216046910119953),(511,282280555275775397087943393298),(519,9298140884736309698590),(520,132505379938449),(521,9298276025712023183453),(522,1085497267669598384),(527,8043694749126906568850),(530,133605831155925),(531,86871888371745),(532,1058442681200550027),(533,8043618171433854951451),(537,1292601816894627872),(539,12483739706),(550,2031680),(554,123314123386407213708361757),(556,16107618416),(559,5801348568476083368658189708288032),(564,123709622419609),(566,136903761952921),(568,26296534869538143171977230),(569,136354476007576),(570,1139543212648005808),(580,1008893188419747873),(593,1139547611231617225),(595,1139531114865975474),(596,8855491099955487432747),(598,7600896314764337471503),(601,123709890977992),(602,874060931337305936670510252112),(605,109411771653779054783848495),(606,8855274904080005603375),(616,53199193144128995025076358),(617,65893393987040002270527634),(618,100065759387672),(619,4169401058205087563793),(636,1080947480969617441),(641,139104127246514),(645,932345738448478343),(648,86871619936289),(649,123155906691105),(650,123155504037921),(651,7674638256169058181256),(653,16644276252),(659,13288915049),(660,616566981956874076480680198176),(661,931039717331005828322908766248),(662,1621361843598065704),(664,83569393541151),(666,1121528814205935828),(677,581900130816564151434351984796),(680,3579082729848245190688),(681,13577366650333038387277),(682,8892267480221964443790),(683,837753100084658209),(685,711652310518341665),(687,37782510941183410327388192),(689,102814874558598),(690,1134990677303369817),(696,139104395591837),(701,96768768532615),(706,1139544311152443456),(708,1139539912234066076),(709,29319845736439718850330655),(710,846779546028187787),(716,1116976276310319127),(720,139104932995248),(721,8965964399368870273158),(723,13724918087124272185396),(728,10588940058399395668000),(730,9298280542513307254996),(732,1139547611231781051),(734,106390084321065885076029457),(738,16644685902),(740,1094424742532309056),(741,166580374077472),(742,4612208486566060097565),(743,76473745654662473696542925),(755,1058462474557808840),(756,139104395444254),(757,139104932995280),(761,12322825909438941618190),(762,14351864145614343323654),(763,111225787599529899735777297),(764,8670811983992216232071),(765,1747451634491129890),(766,14942159955973048975366),(767,15089733908562725388294),(768,1842027226665910306),(769,16644177936),(770,202864257892400),(771,3514655),(772,3547451),(773,1017927327051800742),(775,702630267856855070),(776,16644784218),(777,3481873),(780,3449113),(781,3547417),(782,16644964464),(785,3416349),(786,12765583798204147130397),(787,10552235715935009497113),(791,16644833376),(792,3547423),(793,37783211944481459865616416),(794,1805998429646946338),(795,14499591248083033849922),(796,1801505829296980022),(797,102816082608267),(798,3186983),(799,100949475383920686996774982),(800,18943669321190374361728577888852500514),(801,16712081597),(802,139104933011676),(803,4169256920475211399182),(805,3481903),(807,3547439),(808,1819520227806462006),(809,788210208870621318),(810,1982519),(811,1414228693312036890),(812,86446239585456102966550550),(813,124258706972807),(814,136905372827856),(817,10551893412126692425745),(818,1090000867430719627),(824,4169432579004432777248),(825,14647165200672710262850),(826,1094478076094898330),(827,15906332826),(828,14942313105852063088706),(829,3579064710499651502097),(830,1116994972370542650),(831,15052993570294320398402),(832,9187410890596977344598),(833,981871590655615111),(834,264946977058585738679398121486),(836,1562793056464879630),(837,3023183),(839,3481935),(840,3514703),(842,34154552692529633180205078),(843,38883123725234639562891388470669000718),(844,2031858),(845,3449175),(846,15772238001),(847,76169927396920719559073873),(848,27808651527885493341773846),(851,3514715),(854,96218408804497),(858,1080947480969617497),(859,127556637876359),(861,1017914133046411399),(863,13577366650333239771184),(864,7600878300365559554063),(867,3568289389565677743199059641352937964952633376),(868,794833976715789493584905240608),(869,32644945066125572801159182),(870,38884340952089902338576044580126580750),(873,1058448728514674830),(874,1878069771875745852),(875,12483715223),(877,9187573055923529982127),(878,202864257794080),(879,1441187618846146589),(880,127557241856135),(884,1062952877964779659),(885,12550815898),(886,14161502355),(887,2676407964343780667517497733288232014229774350),(888,8892375600151817486536),(889,3449209),(890,2312358119223893354409706884513798),(891,66497856896837421320347796),(892,1139531664621789362),(894,3416445),(895,133605831188693),(896,309519165923766794971609792538),(898,4868228962808583673061341435002906),(903,940906974040123966614305194044),(938,9298239962829606625341),(953,136355549880529),(968,1053965468308422745),(978,837753100084912186),(981,279805884528888647386187292704),(986,34155991763778151360233489),(987,7342856270845887489854323978526750),(988,1012662457632960654842441908230),(990,136904365957321),(992,9150422825756194070571),(1010,8043492068451037167649),(1043,896344759624742151614636867626),(1058,264946674421302480245042307086),(1071,702645111263797276),(1083,131951059410991),(1084,12322934001327489499206),(1085,14832836817),(1086,3383583),(1087,2629919),(1088,190769629986848),(1089,1292568831210160160),(1090,10551947470165694996502),(1091,5756068766866727477337),(1092,3547457),(1093,238048629882912),(1094,157784281055264),(1095,10551785325185745502233),(1096,133606435258566),(1097,3383599),(1098,12986944725439260139551),(1099,139104395952315),(1100,3383611),(1101,76171182140358783877128334),(1102,19647258394225192691089440),(1103,1508768004556062768),(1104,136355146186839),(1105,27808651491857247890653210),(1106,716158662683549838),(1107,6493907013966452818001),(1108,103366643761179),(1109,1441214007527989280),(1110,103366643605651),(1111,1080949679992578107),(1112,134156727574675),(1113,14315123807345938333762),(1114,1121528813467541680),(1115,16643711040),(1116,10551947470165694996494),(1117,292759816382890001),(1118,139104597016753),(1119,16644489303),(1120,2031798),(1121,11142315338119512449038),(1122,139100771532939),(1123,12322861933837510909966),(1124,226503757791264),(1125,1094477525801844870),(1126,1441220604597854256),(1127,6936818045460759527558),(1128,109962371203209),(1129,132506923163787),(1130,102816283074587),(1131,91583030719768197303885838),(1132,16980541611),(1133,1445688469694529562),(1134,1008923428546789520),(1135,8560262142083443261511),(1136,127558516924591),(1137,1139547611231568050),(1138,19647258394216945615552526),(1139,9298240005718076661856),(1140,3121505),(1141,86441406101644783734988825),(1142,1121523865732104345),(1143,594281947880267333963476230187),(1144,106389641527147222668673053),(1145,16912924796),(1146,3514721),(1147,2892097),(1148,1445708812874547232),(1149,8043492070650799079567),(1150,29319698112943135964528654),(1151,594281946330502151987746168874),(1152,1058470171944280203),(1153,309519165923766780676683456544),(1154,1053925883809448025),(1155,96723363809133160428855328),(1156,29319845722916825407553568),(1157,3383643),(1158,1562802403186245712),(1159,1139547611231772854),(1160,76471457997153916479946886),(1161,1292566082363932698),(1162,8855491084563197567006),(1163,14631223386),(1164,139103322218696),(1165,10604142622),(1166,16241639454),(1167,100617126535338),(1168,15100198990),(1169,16913465468),(1170,1491008),(1171,842273747645841542),(1172,12215107614),(1173,1117024664151318703),(1174,100617260753046),(1175,139103053766856),(1176,16644522042),(1177,16644292638),(1178,123709622239385),(1179,846779546565206150),(1180,103366643826827),(1181,104580717454789893650120730),(1182,1062978718233223343),(1183,175934544551968),(1184,1982528),(1185,819738701575430231),(1186,123157516910679),(1187,6369290704535133481679323430084634),(1188,133606435037354),(1189,133606502391978),(1190,3383631),(1191,34155733468823776722681870),(1192,3416411),(1193,133606435078322),(1194,12765664863547799822362),(1195,1139547611231748312),(1196,2744607),(1197,534854176644378894203255701640),(1198,136904834941014),(1199,4543695553870128572376666044727430),(1200,129206375235771),(1201,127556637876399),(1202,100617059385486),(1203,1134992872366907451),(1204,1139547609688015048),(1205,2398292919958622093326),(1206,8265123215508995563547),(1207,842269899086766219),(1208,194068164771872),(1209,132505715417264),(1210,3481969),(1211,133605831123122),(1212,6936818045462168944774),(1213,1135030266030686301),(1214,15772238013),(1215,3383659),(1216,1441187618040840209),(1217,2398292928205429145614),(1218,123155503849561),(1219,3023211),(1220,132506990485670),(1221,1855518784564232221),(1222,16241836119),(1223,453138950417373309717425946650),(1224,2028448957264014187361744988487686),(1225,247607957051741242705001398278),(1226,19647258394225192691040270),(1227,1080977169931051089),(1228,9298280539211013521520),(1229,9335174031210079535316),(1230,132505379938511),(1231,129207784136843),(1232,1008875042450677789),(1233,72846488503903778604712080),(1234,129207784038539),(1235,133605830647955),(1236,3481963),(1237,1008889889078911009),(1238,12685009038),(1239,122406174417886809864421391),(1240,856725236946700783730016108570),(1241,3416427),(1242,139102986403949),(1243,9187573052623585460403),(1244,7600743148397011410975),(1245,102816082608270),(1246,1080959577744744497),(1247,1080943079768596527),(1248,11806758476523107786784),(1249,13577366650333239574576),(1250,702630265642000443),(1251,136904298930380),(1252,138554706460759),(1253,8707628864760642625600),(1254,121510196502728),(1255,132506252378321),(1256,1094477526070509718),(1257,1094477526070542490),(1258,136905372631185),(1259,1099011914909311159),(1260,2398346963154150572054),(1261,139103993028762),(1262,842270998598467723),(1263,13577312604388730609711),(1264,10551929440923711389721),(1265,1094498968359362743),(1266,1139544311153205436),(1267,309504657042854804172140847118),(1268,36225235722844402671085378305479933969),(1269,14027399334),(1270,134156727967954),(1271,1860046026913366090),(1272,1441220604597633053),(1273,13356005721448725102666),(1274,13355909257),(1275,136905372598448),(1276,12986944727638752886807),(1277,104576031414278396255133725),(1278,16712081616),(1279,114854852747382799903588395),(1280,264948790484262719457119920175),(1281,8965941876972687024262),(1282,96218744414354),(1283,1292586425275514912),(1284,29319698112917294823981070),(1285,23879015370781403396653070),(1286,10551803340134145040406),(1287,114852565058373786924490781),(1288,62871522110311706454532236),(1289,1445717610041507888),(1290,29319845736440270149648410),(1291,136354475475033),(1292,98417968996486),(1293,34156139337730741036646417),(1294,911196412064095052748571549750),(1295,1589814654229102662),(1296,29319698112943136233275424),(1297,29319698112917294823981078),(1298,30908242657111673064529238687224348704),(1299,122408351372412926619615298),(1300,34155991763778153507848224),(1301,932341341542989959),(1302,37782916796576828725092377),(1303,136355549880537),(1304,534854175943384603354314457224),(1305,139104060145757),(1306,309512818472836928721450778650),(1307,856730678146176996341057290266),(1308,1121529914053107925),(1309,1085481871218172070),(1310,24181431311140196295327761),(1311,1292583126337929242),(1312,111225344855148633803726895),(1313,12765561280206010277917),(1314,1094503917638238408),(1315,1562802403186180128),(1316,10551947470165627813902),(1317,1008927827197239452),(1318,10551929453568162258970),(1319,5756032712776511356943),(1320,127558517113032),(1321,16980541660),(1322,10551947485558790660121),(1323,8043708269824413597895),(1324,711654512695713825),(1325,616566985609833868914660343952),(1326,124256626532487),(1327,136905574195416),(1328,1139547611231781084),(1329,102816082436238),(1330,12765561280206010277919),(1331,62870046267194771252543623),(1332,13356465095208189386826),(1333,9297807599670978142223),(1334,12765561280205473407007),(1335,1008919575892967457),(1336,9298276039463033012434),(1337,86871888822305),(1338,1508759207657734176),(1339,3579082724901046706193),(1340,8707921672962785788108),(1341,133606502392010),(1342,1139544312227045589),(1343,616566981956874076480680189984),(1344,856716772695067061192363753550),(1345,846779546229530781),(1346,66497229585940075653529739),(1347,8296213655892576140887563882840074),(1348,16617195862012035563948715911994859530),(1349,4612172457219889520669),(1350,1121529914053034197),(1351,4612095886679368613917),(1352,96218677100679),(1353,2292152473388911681105456876044358),(1354,139104395952285),(1355,157784281153568),(1356,37782289463144990367801366),(1357,981868288160776225),(1358,238048629981216),(1359,896306371543924372040243961903),(1360,10551929453568162258958),(1361,27808651527870649867649046),(1362,1914073277308387342),(1363,109412398870107956041179215),(1364,1080981022584717456),(1365,792729753094414482),(1366,13577366650333239771216),(1367,309514329630174497402702397472),(1368,139104395854000),(1369,9298212923638247186507),(1370,1121528813534691528),(1371,38884462676264129820563821101253615663),(1372,12765709898993713274909),(1373,66498742345056558871937164),(1374,9335169527061367455956),(1375,29319808829428677921341469),(1376,1121529913046376658),(1377,123155906789409),(1378,139103053611165),(1379,1085463728604979342),(1380,139100771729547),(1381,1085468127255470222),(1382,1441205211435073561),(1383,14020088509751939129436),(1384,8744747586220979339412),(1385,10551893420373096783894),(1386,8855364983771751915550),(1387,3579064711051689197600),(1388,86441406191725022686732313),(1389,9298276039463636992210),(1390,1504253408134668358),(1391,1445708812606111776),(1392,1094503917638262985),(1393,1441214007528095791),(1394,37783211944482009621430304),(1395,13577312602188029632529),(1396,133053122068510),(1397,9335147006313444819122),(1398,1589806405744066577),(1399,16309379274),(1400,109962371137673),(1401,15168250022),(1402,1094477525197996179),(1403,8966180598542350631118),(1404,29319845686869884500394006),(1405,9335174031210750632114),(1406,127556637876270),(1407,927825092632322126),(1408,8855121755855695503393),(1409,1139547611097424059),(1410,16174940361),(1411,1139543212648169673),(1412,10588913033502559690766),(1413,121510733349021),(1414,103366643802266),(1415,37782916796570231252451357),(1416,127558516916398),(1417,4169450606597081784352),(1418,96768768483463),(1419,87421711769734),(1420,127558517203150),(1421,9298280542513911275736),(1422,9298280542513911234761),(1423,37782289463144990367801358),(1424,1441220604597854240),(1425,1855518783758925841),(1426,1121528813534781646),(1427,10883876259756947619846),(1428,139103993299131),(1429,133054732099662),(1430,1089974476467519658),(1431,1094477524124123270),(1432,8965964399369407144070),(1433,91281500151110780208930858),(1434,4746470112355399432226868566417422),(1435,139104060407965),(1436,139103993299101),(1437,9335137998015416770772),(1438,34155069282428490340286481),(1439,139102986543292),(1440,1062978719373934731),(1441,871610736541905742518072639502),(1442,102815478431790),(1443,8264961087019841667105),(1444,91819355553930),(1445,8634058098081557733406),(1446,1094503914685292727),(1447,1094478076094898315),(1448,133606435012778),(1449,96768432914478),(1450,8855419025868774957083),(1451,86445058993852977741291542),(1452,29319845686888027516043281),(1453,1445681871819456526),(1454,123615100291544634567647238),(1455,1441220604597805088),(1456,117269494144196338226946082),(1457,711647911733485583),(1458,122407096840658888262115334),(1459,123709890822301),(1460,1441187618846318624),(1461,122105197422654854925770786),(1462,10551893412126692392977),(1463,819708462119526425),(1464,1139513521471725722),(1465,1094503915624816815),(1466,10551749296938616537105),(1467,132502896590990),(1468,119861331779730),(1469,819708462119526417),(1470,97318524469390),(1471,11745411214),(1472,29319845736440270149992480),(1473,8670987648019868237962),(1474,8117414157133615882380),(1475,1089933789570146351),(1476,16980345009),(1477,103366643761299),(1478,10551947455322220896270),(1479,14020088509750529499165),(1480,34155733486838174628306976),(1481,8707709982337003806860),(1482,8265082710607321956496),(1483,8966135548799832473746),(1484,309519165923712737481087778833),(1485,132506721845419),(1486,1017922379652120710),(1487,123314123386405014953541657),(1488,11806208973588706598929),(1489,15772434634),(1490,8596691689091371499552),(1491,338961450312164721972801541301325042810911),(1492,15167774855),(1493,100615985488010),(1494,1121529360404070424),(1497,711647911263723535),(1498,927828394320977935),(1499,13577312602188029493265),(1500,34154552692529633180172302),(1501,36558191914892600202963949795669016714),(1502,9298086833846011830353),(1503,7600896314770914394139),(1504,15033172023),(1505,12987070831177165439005),(1506,12322934001327489499150),(1507,8634085116382599127127),(1508,27505460689152772346716174),(1509,927828388952268815),(1510,846779545692659851),(1512,103366643810479),(1513,824256600088977543),(1514,1135043461848514738),(1515,1085463728605094034),(1516,96217938935951),(1517,534850549165912247018506551430),(1520,124258639724678),(1521,133606434980006),(1522,1139543759182545066),(1523,121510666330258),(1524,8929233021562488823895),(1525,139103993348271),(1526,102816082509966),(1528,8264857502583775559738),(1531,12322906976431257542726),(1532,12322906976431257542670),(1534,1139547611231781052),(1535,15167963241),(1537,71032730812578761746538634),(1538,1032515441575152628765896966170),(1539,1135028616763613340),(1540,1630427866926506026),(1542,123709286932626),(1544,123709286916241),(1547,96768768655499),(1548,132506923581615),(1550,15906234534),(1551,10604453918),(1552,12987016787981905813536),(1553,65289410570967669760229521),(1555,136905372827824),(1556,12765628834750780792858),(1558,16108036313),(1559,13355929156955920621615),(1561,129203220398110),(1562,8043735295270669844679),(1563,124258304319667),(1565,1017930077709983923),(1566,842269899086880907),(1567,12987016787981637378080),(1570,87421443301514),(1571,7600761199081552486428),(1572,130303940485286),(1573,981899631557959818),(1574,1094498968896159890),(1575,1094475325906346131),(1576,8965941874773059690639),(1577,13356005721448725102634),(1578,702614872478982169),(1581,134700376170642),(1582,8265069165717538734161),(1584,15033327712),(1585,12765628834200420999194),(1586,13355924648408021327914),(1587,8043492070650799120522),(1588,128103306305670),(1593,1139547061408899260),(1595,103366643826731),(1596,65893947393870761792094364),(1597,500184299868763656465291255862),(1598,1058449279075877039),(1601,102815746990234),(1603,153824247165813226898073070772647151149090),(1604,1139547061408858300),(1606,626465670110198494160244326538),(1607,102816284008587),(1609,1657454962584387632),(1610,1139547061408465073),(1611,129207784317098),(1612,8080516174183870578843),(1613,133601266843678),(1614,86869069873182),(1615,1121528813534494894),(1618,10551929462364255281166),(1620,103366643802259),(1621,981870484633411611),(1622,86446239585456102966550542),(1623,8265123242997524987979),(1625,8633913996085943459883),(1626,711654509138894875),(1628,837756402310529047),(1629,827014676003959742973000204302),(1632,1085495067438088337),(1633,12322780866295170981919),(1635,11806425149670160719904),(1638,8302030247994227081244),(1639,102266796662923),(1640,1099011913835569335),(1642,15906300079),(1644,6936696433977169379421),(1648,91284746309640615218200616),(1651,123315045737123898500644930),(1654,711616025426518031),(1658,10671095894),(1659,124258639724687),(1660,20771215915288153484462596383238602758),(1661,1139544311153000630),(1664,824255500577259655),(1665,136905372336299),(1666,1121529914053107921),(1667,96768768655375),(1668,1085497267669303441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087696 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c6142809108e1 0x21ac32a87d9175a 0x1e2c26e882b06a2 0x74c5d64baf9076) (w 0x19543ec8baf175b 0x8ec2874baf8f16 0xa3c58a827317c2 0x19543ec82191763)) (q (w 0x1f6441d8ba7179f 0x1e2c1a8886b0caa 0x2ebc00b84dd1056 0x1e2c32a87d9175a) (w 0xd4634c84df100e 0xffa065c2510195 0x2fa21ffc40d0862 0x19543ec86990592))) (q (q (w 0x2441d6440d86a2 0x1036206883a974f 0x2e4e17e80791725 0x1c9a5d6c0a3179d) (w 0x2fa45bf8bad09ae 0xb243a581ed1076 0xb04403835110aa 0x168226bc6550fb2)) (q (w 0x135c43545a18522 0x340c43544d78b42 0x1c9c13e828d04e6 0x1e2c03e8bad12d6) (w 0xb1c0808bab16fe 0x1f64164874b03da 0x201c1a888550caa 0x1f6426b85a18432)))) (q (q (q (w 0xbfc49b44d78caa 0x2eae32a87d9000e 0xc3443581590d91 0x7b413e8291051e) (w 0x19543ec82c90e96 0x1b26403835110aa 0x19543ec8239123d 0x2592364c4d70d92)) (q (w 0x8e43648baf814e 0x1b2632a87d909ae 0x1e2c5e7c1530365 0x21f44b2807d014a) (w 0xc0c566876d0cce 0x2eac3f886c905da 0x1d2c0f684d70472 0x215432a87d90592))) (q (q (w 0x259226bc80706a2 0x19543ec86c98472 0x1db417680fc959b 0x1d2c0f689f10612) (w 0x2eae403835110aa 0x40c083845b19f1 0x23d45b684f709ea 0x2eac333866f10fa)) (q (w 0x80c41581590f16 0x17c02b80a50e4e 0x11c5668097014e 0x1e8c40c885d0016) (w 0x1f64164874b03da 0x201c1a888550caa 0x17fa023c4d710e6 0x42c41d4acd8206))))) (q (q (q (q (w 0x1d2c0f6878b036a 0x215432a87d90592 0x21f403e880706a2 0x2fa441d4bab8cce) (w 0x2eac272815909ee 0x1f64164874b03da 0x201c1a888550caa 0x2eae5d6866f11ea)) (q (w 0x9ca171c2a105c5 0x8dc171800d004e 0x9f43b687f105da 0xc344f88b210612) (w 0xb243a581ed1756 0xd4442a86550fb2 0x11c26b8873100e 0x19544b287d885c7))) (q (q (w 0xa642d042e385c6 0x2c84333889905aa 0x8ac11b87f105e6 0x135c439804705c6) (w 0x1f64164874b03da 0x201c1a888550caa 0xb8e0bb8c82808f 0x6d2023c0470d31)) (q (w 0x135e03f828b8516 0x201a2d0c5b115a5 0xef456b45b192e2 0x2eb617487f09757) (w 0x2f7620b80d51321 0x13da5efc30d100d 0x16c61a888550b62 0x9f434c852f1981)))) (q (q (q (w 0x11c3df82830e4e 0xcf401b4be9900e 0x46c18482b3026e 0x143068b610c2a) (w 0x329400d80530bea 0x2e9c1d581b301ae 0x2fa4415809115a6 0x25342d8828304fe)) (q (w 0x1abc44486310c36 0x206442e84f70d72 0xd4442a86550f46 0xde02387bf100e) (w 0x1fc4439829f18e5 0x53440382ef05f2 0x81c137411b85da 0x193c04885fd00a2))) (q (q (w 0x18f43188ad301ae 0x8ac1698bac840f 0x2d84103801904de 0xc24176811b16d6) (w 0x19543d1881910ba 0x534403827f0122 0x1efc3188ad30c9e 0x21ca08dc82b008e)) (q (w 0x1ae427986c71562 0x1e8c40c885d0236 0xef402387bf100e 0x215401b882b0786) (w 0x2ac208dc27d06a2 0x1694295420784fa 0x339c51386010d8a 0x2174438820710e6)))))) (q (q (q (q (q (w 0xd4442a87a31032 0x11c3df827f0ade 0x81e27989f7100e 0x19ac33786f311ea) (w 0x20ac1e183bd0236 0x9f41a88855006e 0x1bcc35782068237 0x46c0d9862b10fa)) (q (w 0x1efc04883bd04fa 0xdc41583c3008e 0x59a08dc35110aa 0x187c33f84550932) (w 0x6402880050bfe 0x9b413588c301ae 0x21f44498ad30366 0x15644328bdf0cce))) (q (q (w 0x21543d1881910ba 0x11c3df809106a2 0x6402885fe800b 0x6cc136826b01ae) (w 0x24443e889315a6 0x21cc67388c90033 0x1e8c40c885d000a 0xf0c02387bf100e)) (q (w 0x215401b882b077e 0x2af2002c11b06a2 0x339c20588730cba 0x2f7c33380190cfe) (w 0x206442e8497000a 0x11c3df83bd0f46 0xdc41583bf0786 0x154408d835110aa)))) (q (q (q (w 0x201c1a888550236 0x22245f4830c800b 0xd4442a84f30d72 0x21ca00cc005100e) (w 0x138442440518be2 0x59e439849d0237 0xd4442a86990bd6 0x640028037077a)) (q (w 0x297a002c40d0f16 0x2bb439340198b5e 0x641de841109ee 0xd4442a86990bd6) (w 0x103402387bf100e 0x1fc40f986f6806f 0x22244c08b210e4e 0x27f41de84f70d72))) (q (q (w 0x10b41a686430eda 0x14bc52f8b1b0b6a 0x1efc403835110aa 0x21cc2068005008e) (w 0x260201bc699006e 0x56456b420795be 0xa0c206835110aa 0x201c02387bf0e4e)) (q (w 0x16272800482b3 0x2c940ac813d0a1d 0x1a642978037000a 0x21ac5c385b0800b) (w 0xde02387bf000a 0x41408684171321 0xb243a58135026e 0x9b4134804d1076))))) (q (q (q (q (w 0x206442e82290446 0x2e1c32a87d90f46 0xdc1e683d110e2 0x23d4279866b0c32) (w 0x1443588ab0cde 0x215440380470f7e 0x126408d410586a2 0x43629686c30c6e)) (q (w 0xf4440c885d020a 0xdc1e3882b079a 0x22ac33788f509e6 0x11c3df800510d6) (w 0x4161a88855100e 0xbb42a685db00a1 0x4142ba4051892e 0x19bc47a84f300a2))) (q (q (w 0x1efc5c388071156 0x21ac1a88855008e 0x2e1c40386dd000a 0x1443580470f7e) (w 0x1efc5c388070b96 0x146002886b008e 0x2122082c9b50ae9 0xe342a4849906e6)) (q (w 0x153443288190bb2 0x21241b985488237 0x153408d8873155e 0x2e1c403835110aa) (w 0x2194115800510d6 0x46e02387bf045e 0x2afc4398b390ed9 0x21942708849155e)))) (q (q (q (w 0x1efc5c38807045e 0xdc1e3882b008e 0x14435835110aa 0x5437a4137892e) (w 0x22744ca804b01b6 0x206409b82d905aa 0x215448486550f46 0x199c44c8b8706a2)) (q (w 0x144358807198e 0x2c9a09bc0470f7e 0x338402580db002a 0xb6416a889d132a) (w 0x46c0868574802b 0x217409b820f002a 0xf4432a87a31032 0xdc1e3882b079a))) (q (q (w 0x2e1c1a888551212 0x25d433388991126 0x21ac4038cc70cda 0x5602387bf000a) (w 0x21cc00182ff0209 0x1384424849d0932 0x2e1c1a88855113a 0x331c3368975092e)) (q (w 0x1efc002886b100e 0x2dc2001c655008e 0x29544f0876d029a 0x20ec3a5878b1092) (w 0xd4402484e509c2 0xc1158167008e 0x199c43e80150fe2 0x20ac0288cc71212))))))) (q (q (q (q (q (q (w 0xdc1e383d1079a 0x2e1c403835110aa 0x11c3df800510d6 0xc2e386988007) (w 0x3540d84003881a 0x1d2a002c1030266 0x11c00181ed0092 0xe1a88855100e)) (q (w 0x32200ac9730295 0x2945bb40378332 0x12e0488a0a808f 0x141a028c3c711f9) (w 0xeca06ac1fd08d2 0x127423e40db8722 0x43610b86d2820b 0x3208dc09714c5))) (q (q (w 0x4f65158137814e 0x323a0acc9510905 0x2cc3ff41678582 0x5e40bf84e68167) (w 0x300c2c6854a83fb 0x83e26e84db09be 0x2d12111c21d0d75 0x342114c07d0122)) (q (w 0x219a134c25504b6 0xe4c1bd429f86c2 0xa445cd8b7685a7 0xbe618082be85df) (w 0x22e2180c9cf0afd 0x14d219ec161147e 0x28cc27a43518032 0x1ec44c0866f11ea)))) (q (q (q (w 0x1c644118a6f0522 0x190c1a88c27077a 0x1fe42b389fd13aa 0x26744fe43518032) (w 0x1f9a00cc01906a2 0x2f421a8c65916ae 0xa1433843738522 0x29441a2851c8767)) (q (w 0x103626e85c48817 0x141a20bc2190651 0x34401f814916ce 0x17941b2414980f2) (w 0x136c26e8af7098a 0xa342bb44558a1a 0x83c03189ac88d3 0x13742868b511706))) (q (q (w 0x1f2a107c24509b6 0x2cac40f429d853a 0xafc417452b89ba 0x14b61848b2105da) (w 0x27843e582c90e79 0x13343af4535949a 0x2c8429682f1105e 0x14d443e86670612)) (q (w 0x1cf416483288a5b 0x1fe429681d30a6b 0x1f8c0b0840d103e 0x137441084df0efa) (w 0x2782296c52b09b6 0x22c45bc454b83a6 0x207c2e187cb19a2 0x14b426e84db0ba6))))) (q (q (q (q (w 0x152a2a8c52b081a 0x2224318830911aa 0x27fc413455983a6 0x20bc0e186d10e06) (w 0x207c2ac87f88aff 0x16442bf84df0efa 0x175c2cf85090a1a 0x1034295855112ae)) (q (w 0x207c29a84dd0a5a 0x23b229ac4dd081a 0x103426e881f082e 0xb2a20bc5350a3e) (w 0x313220bc4170572 0x154615189e30dda 0x14ac29a84170f96 0x105e29684db09ba))) (q (q (w 0x25a4295c2ff167d 0x14b420685331232 0x14344eb4535882e 0x16fc2e180030f96) (w 0x174429684dd103e 0x20ba2bfc417081a 0x13741eb45358a6a 0x209c17e8c7687af)) (q (w 0x1b4429a85d91502 0x14241fb85590d52 0xc4eb8cd10546 0xb243fc873d0b7e) (w 0x105c2e8857f07ae 0x207c3be840d0a5a 0x137c26d84dd1042 0x53424b847e882f)))) (q (q (q (w 0xbfc28182e70be2 0x734440848285cf 0x21a43b8880b06c2 0xbb417f82fd0f1e) (w 0xb9c55984828a6b 0x2282173c6eb029a 0x319441b886917fa 0x94c17386a51352)) (q (w 0x137c29a82e50456 0xa8c375814d082e 0x84c1d042e78a12 0x31944e888630f76) (w 0x1334115823718ce 0x2b2428185f105ca 0x105c26f84db05fe 0x193c15186eb09ba))) (q (q (w 0xe8635289a90d52 0x1dc440581cd0611 0x8ac17282ed05fa 0xe843c7886918ca) (w 0x1aa435288891352 0x1424151841709be 0x14d621f81b08743 0x734184866710fa)) (q (w 0xbb417e87711016 0x6dc21e83ae8ab3 0x1b3c04886310d22 0x8dc63287c30da2) (w 0x5342ac82e50456 0x20fc43483610dd6 0x142420b84df0f1e 0x84c46b8266887b)))))) (q (q (q (q (q (w 0x274404881cd050a 0x218c3dd87690b92 0x26c4614848118ce 0x125c266822b046e) (w 0x2b2428185f105ca 0xb9c1d0843d05fe 0x105c26f84db09ba 0x99e15186eb029a)) (q (w 0xbfc2818bfd0c21 0xb9e15184db109a 0xb9c13389a71899 0x99e26d82a30dd6) (w 0x2ecc43b898311fd 0xb240668a73002e 0x8ac1268251016a 0x32a464484fd09fe))) (q (q (w 0xbfc28185f11716 0x2426e841709be 0xb1c109816f0016 0x20fa173c6eb01d2) (w 0xb9e17383a19392 0x2b242818c8d0be1 0x136c17383a105fe 0xb9e375826709be)) (q (w 0xe8642485bf1061 0xb9e13384db05ce 0xb9c2878c371231 0x1a62133c5d904ce) (w 0xbfc2f8856b12d2 0x10f611d80f485cf 0x223a2acc091036d 0x222c3fd457f82aa)))) (q (q (q (w 0x9ac11585488b4b 0x153449e87b30b96 0x1fec2d286e30aee 0x20dc1ad80930796) (w 0x33d43bf45a586c2 0x16940eb81ef0b5f 0x143c20545a58ff6 0x27f429786810aba)) (q (w 0x16c641c8699184e 0x17263bf8b630365 0x172e0f381cd0b5d 0x9741b945db8ec2) (w 0x7122f5c2930b06 0x30f445282791692 0x1d843bf816d0142 0x20cc3fd81e703b6))) (q (q (w 0x71c04985eb07de 0x74c2d742938526 0x1cfc2d7c7fb03da 0x137c02442938526) (w 0x1241f781488bd7 0x16bc39f8293038e 0x1fea149c7fb0bb6 0xa5414945af8b96)) (q (w 0x3407b83048527 0x16bc3b08093038e 0x137c3bf81d30e7e 0x1d8404983390ff6) (w 0x28bc29045cb8b5e 0xa4c28385db88d6 0xe406480270052 0x74c39f80f91822))))) (q (q (q (q (w 0x1d843fd84df0efe 0x17f62e581c70b5e 0x67c2ffc24d05d1 0x24c0e380d10bfa) (w 0x30442e580390012 0x1dfc0e9873f01f2 0x16bc3b087fb09be 0x1ec0ce80d4833f)) (q (w 0x1d8407c8c11033e 0x1dfc0e9873f0b5e 0x71c18287fb09be 0x6762d787610126) (w 0x18b44ba85270af1 0x2d141428091036e 0x404015802d004a 0x71c1de85010296))) (q (q (w 0xa4c20b814d1072 0x1dfc0e9873f0072 0x6742b187fb02da 0xae04985af0ec2) (w 0x1ec0cfc2fd0355 0x1cfc0e3802b01aa 0x1fec0b6877f03a6 0x24c2d78761033a)) (q (w 0x52c01280c88057 0xac66684fd0332 0x74c39f8039038e 0x158c3fd816d0efe) (w 0x24c2d78761033a 0xa401385da8057 0x65c60880c90a0e 0xe401580f9032a)))) (q (q (q (w 0x5b43bf81d30e7e 0xa4c0e3819d0ac6 0x16bc3b087fb0126 0x5b40508bec8057) (w 0x76c39f877f0bd6 0x1d84015883303da 0xae04987fb0b5e 0x1c6c41981ef0ff5)) (q (w 0x75c3fd40d58056 0xac38d84df0efe 0x1274279402b81aa 0x6561b08a7681ab) (w 0x320ccc88d0365 0x1f520cec0971952 0x20fa149c8370b86 0xc162a6854f0b72))) (q (q (w 0x149e1828a130619 0x16be01585d70a4a 0x33020ddc0910375 0xa4a2dcc52f052a) (w 0x2ff411f88f318a6 0x230417e867705d2 0x176e17e804e8b97 0x176c174822b0b95)) (q (w 0x1af410685b91072 0x15fc0a68b650ec2 0x22c43e897f0362 0xc344b5871b0cce) (w 0x1cfc08789171176 0x207c26e804909c2 0x203c3cd81ad0376 0x19542e088c10056)))))))) (q (q (q (q (q (q (q (w 0x6ee131804f0f9a 0x137c2bfc0490595 0x6ee0dd877f04c6 0x2dca2dcc88b0d51) (w 0x30a4240883706b6 0xf6e28683da8b97 0x13d428489ef0d5d 0x309c1de840b0a9a)) (q (w 0xac1b0829113ee 0x20da2fec52f103e 0x17f40a683db87b6 0x207c01585b90b96) (w 0x20fc17c87608b97 0xbe624b849d093e 0x20e42fec9711841 0x245c40f82f90b96))) (q (q (w 0x230401584e309ca 0x195402781bb002e 0x111425a45cb8f9a 0xf5450d88f309ea) (w 0xa3c12c871b17fa 0x32a41498aab060a 0x12041ad8aef046e 0x5c586814d0056)) (q (w 0x23043e686550376 0x16e601585b9009e 0x11fc0d8811107fd 0x1d841e883cd02aa) (w 0x242c47a85db09ea 0x2424333866f10fa 0x20d42dc82ed0616 0x1dfc3e685c10056)))) (q (q (q (w 0x207a088c8330b96 0x44441884e10bfa 0x27da088c8330056 0xac27a83bd0522) (w 0xac088883912e2 0x20cc0dd80171182 0x1f4531871a8223 0xac02781b30cc6)) (q (w 0x19dc613430b8efe 0x21f4185814d0522 0x172c015830d0cce 0xbe441884e1103e) (w 0x5c46088330222 0x1f3432a804f0376 0x270c0bb83da8617 0x153453088f302d2))) (q (q (w 0x207c1e384970aee 0x230417c883109c2 0x1b743e68655009e 0x20cc088830b1072) (w 0x149c4ae41118056 0xbe632a802b0a4a 0x167c47984a10bb9 0x1af42d789570cf2)) (q (w 0xf04284820d1632 0xc142bb853b078a 0xd842e0880f106a 0x136c48b84dd103e) (w 0x444107829305f2 0x23040dd80170caa 0x1c0c368804f0f9a 0xa4c17c86db1072))))) (q (q (q (q (w 0x6ec00b8111041e 0x13c46087cd0caa 0xc34336888912ea 0x1fea088c7fb0056) (w 0x1c0440f41bb850a 0xa4c48b80a3094a 0x252c479814d02fe 0x3446587610dd6)) (q (w 0xbb417e825d05fe 0x8dc531819d012e 0x9f4146871b162a 0x1f3432a87fb0222) (w 0x190c1b94097809e 0x67404b8838833b 0x44204bc04f1182 0x6ee04b80170376))) (q (q (w 0x164452f846d0595 0x190c129856905ca 0x6ec41c8c9f184e 0x13c3e686551182) (w 0x13e04b811104fa 0xa14455809116b5 0x97412c8c7c812f 0x105c26f8cec8223)) (q (w 0x9645fe8b2c8377 0x86c51542f9849a 0x20c44788832860b 0x139427184df103e) (w 0xa342fb430b8056 0x1234078840686e7 0x28743e343c5883a 0xffe2df804e87b7)))) (q (q (q (w 0x12f2246c98d009d 0x9be136826f11de 0x1286223844b0cfd 0x264a25ec44f09ed) (w 0x4cc11280110566 0x6d409a830d000a 0xace2868b82844b 0x9ca293c1cd0dbd)) (q (w 0x16e610c85af84aa 0x17c4bc45cb8486 0x90c2e5800704f6 0x89418445cb8432) (w 0x16be2d782e4844b 0x21ac2edc5bf1071 0x1d8c53687588bef 0x143434c45fd8ea2))) (q (q (w 0x20240e6876e8c1b 0xac30fc5bb0c2b 0x211c0b087ee8c57 0x18f629887fe8c6f) (w 0x6a232cc9a10ec9 0x7dc611467f8842 0xf061e086788d03 0x286235dc0ef11f5)) (q (w 0x18c06d46c3804e 0x9261248bcc81b7 0xb4a01bc193006d 0x2ca4130854900ba) (w 0x2dd20c9c23f0ac2 0x934613456183ae 0xa3444186628d8b 0x1b6e14882728d8f)))))) (q (q (q (q (q (w 0x1c2a36ec8771665 0x211a376c789176e 0x74c31e46ef8dde 0x144628887430f06) (w 0x276c4978ac50305 0x16fc00146f39652 0x1bde14289c28deb 0x15d2393c5bf0ff5)) (q (w 0x15d63c4878f122a 0x277a264c4c90a55 0x14ae3ff885311ce 0x240a3a5c6b510a5) (w 0x1fec41f876105f6 0x1e8e37a895d106e 0x1ec6287800717c1 0x211a144c1ed0511))) (q (q (w 0x1efe3c488630d0a 0x202a3e1c23d04c1 0x1de23e6c86f050a 0x1e243be87830f56) (w 0x330a207c783081e 0x214a3d5cad312b2 0x1e8a3ecc99718ba 0x32406383b10d3a)) (q (w 0x1cc561897b03fe 0x12463484e10672 0xec600b800709ba 0x1d1c3a782850d7d) (w 0xa8c1d846bf8e92 0x20c45b18b8c8763 0x21f437a891d0336 0xc3419c87a38cce)))) (q (q (q (w 0x76400b80b310ee 0x76626e804909c2 0xa8c0ec80990761 0xba4332851e83b3) (w 0x8f412a82590763 0x1fc603980428a3f 0x1e8c1864819800e 0x137456184e110ee)) (q (w 0x1e8c04c87f08f47 0x5c0ff80b30a3e 0x1240ec82c10672 0x26626e80070546) (w 0x26604c8243175d 0x14bc29083b513f9 0xba204cc0990582 0x766030805f0c86))) (q (q (w 0x95412c857d0761 0x17442904243847a 0x13f419a8409085e 0xf8c4e789c709b6) (w 0xb7c3e143b1800e 0x2e542b4807700d6 0xec40ff881907e6 0x8f40ec81cf0486)) (q (w 0x264160833901f6 0x27f415182c90542 0x1e24142857480ef 0x29cc483894081f7) (w 0x60433b8b4083b3 0x229c5d941ff847a 0xd6c03183af0752 0x90e12d825512fa))))) (q (q (q (q (w 0x247216fc2291239 0xba40a682df0366 0x29cc11e82a30486 0x90e4fa83230672) (w 0x6cc5aa8c2112d9 0xb7e207897b0452 0x247441881bb1719 0x148429282df0336)) (q (w 0x7fc37a881f0486 0x19bc43e894d11ea 0x5c3d881d90cce 0xce416082c914e6) (w 0xa8c04c80770b96 0x66c18585b080ef 0x241c33788f50dea 0x190c0e281c7040a))) (q (q (w 0xce426f854900c6 0x5f411e82e90cee 0x190c48188388133 0xbb437a883f106e) (w 0x26ac04a80428337 0x66a04ac007038e 0x5c05980950132 0x96c12a82bb0bd6)) (q (w 0x8f419c82e912f6 0x138c26f817d0586 0x20e203bc2a300ee 0x9142a340959722) (w 0x165c24283648133 0xf1c57f419b8dfe 0x2f3c3c741ff8e96 0x652102c7f50ee2)))) (q (q (q (w 0x153c4014195893a 0x15e42b987cd050a 0x1e2404886ee8487 0xaee414886f0ed6) (w 0x21f40aa85351571 0xcc448a42df9216 0x19a437e85e305be 0xc2e25286f50cce)) (q (w 0x1b12198c5d9120d 0xbcc3ac819104a6 0xcc6198830905da 0x5341d8c2a30dd5) (w 0x21f44f0835107e7 0x1dbc08583310cce 0x1d5c396875b0ea2 0x16ec37a85c314e6))) (q (q (w 0x1184180433188ee 0x297c29787830a9a 0x167c18585290bc6 0x1e343bc8b8f05f6) (w 0x199c33482df0dfa 0x1f7a180c4a50b76 0x8ac1ad89d7151e 0xc2e4a58a7b0a1a)) (q (w 0x1ce408580350269 0x201452f82c9088a 0x18d418588030a9e 0x167c2d383170dca) (w 0xe3c20c82b70a9a 0x63c0c685e30bc2 0x1fdc3cb8809094a 0x201201ac1551002))))))) (q (q (q (q (q (q (w 0x309c2cf8803159e 0x94c126859b0a1a 0x2d3c0c180f1134e 0x1f7c15181910cea) (w 0x1bec01a82ed05ee 0x1de416f86170c42 0xc044f888090f8e 0x1bd42e1818b094a)) (q (w 0xd623b85bb0b7e 0x1c543fc81950ffd 0x60e208899d139e 0x1274668858b0fbd) (w 0x16ac54687ff0836 0x201432e81831472 0x6a20c1c54d0a9e 0x1084201841d083e))) (q (q (w 0x62e28689ed06ca 0x2f2c0d487bd1399 0x101c19e80f101ce 0xd6c3bc847707ee) (w 0x6c421f8482831b 0x1984303818f8d4e 0x6342ce829905b6 0x1f7c0b0818b0b56)) (q (w 0x8fc128824f002e 0x8ac1ad818d8476 0x200c4a58a7b0a1a 0x11dc37a854d0306) (w 0xd43ad85bb1012 0x60e3bc85c30f8e 0xd6c3bc822b0319 0x16ec404850d15de)))) (q (q (q (w 0x5a0c6c6f508ee 0x23843fc83230096 0xc8429987bd1122 0x62c3ef85ab02c2) (w 0xe5412f825d169a 0x2bbc1ad818d0a8e 0x202423b86f50a1a 0x1de42e187c70b76)) (q (w 0x1b3c318818e8097 0x6ca0c6c53f0da2 0x1fe20c7c1610002 0x16fc157819589ba) (w 0xd840ca42b78b86 0x200c4b2822b031a 0xeba0c6c5c30f8e 0x1fe449d83610876))) (q (q (w 0x18b44a8868f09ba 0x63403e81b30c52 0x53c3ff82b70f5a 0x636401847702c2) (w 0x5bc1158c091899 0x1bd415186750322 0x18c43138738832b 0x19d40ca86d10592)) (q (w 0x200c0c687df05fa 0x1f1c3bc81830096 0x1bd42e188090eb6 0x12e01a84770b76) (w 0x18c445581b10f11 0x225447341839112 0xeec20b83bd0e96 0x319448a835b1052))))) (q (q (q (q (w 0x17640ca854118a6 0x9428481910456 0x3410e89d1005a 0x5bc23b82a3189a) (w 0x63637a8b4f0cea 0x63443186950f0d 0x4040c186b90da2 0x3410e82c913a2)) (q (w 0x94c1268017184e 0x6440a6816f046e 0xbf45a68675169e 0x323c633418d8dea) (w 0xb241984195925a 0x6343758195002e 0xa8c025803508ee 0x4944e8418d8dea))) (q (q (w 0xbf4598821d059e 0xd42dd818d0ede 0x158400b418d8dea 0x1ae40a68631161a) (w 0x12742de83d515f2 0xef45ac8016832b 0x6543eb89fd033a 0x11941654195893a)) (q (w 0x45215bc9d5151a 0x11f423f854f0d0e 0x111c21882b50ce6 0x13cc61083cd07a2) (w 0x1aa435c870309ea 0x1f4c3e485bb0b7e 0x5a08ac49d0b86 0x53458682b59156)))) (q (q (q (w 0x45444486310362 0x65438882b70fae 0x16ec3ed87750dea 0x12c01a875705fa) (w 0x4562e1818d0fa2 0x17ec00b827f1115 0x22242fa8b0d16be 0x285435c8053029a)) (q (w 0x45c21f89f91702 0x127408a81130872 0x1f243ba804b0fa2 0x1d5c17e87d30f26) (w 0x44e01a85c3031a 0x1c1208acd0513f9 0x69420b8079029a 0x7e426380f90356))) (q (q (w 0x6563828416822f 0x65403c8c1114cd 0x7e40b9816f001a 0x45e03e82fd022e) (w 0x2440b9c4dd0f95 0x6cc08b8b0d002e 0x16ec3ed811505fa 0x1dd408484410dea)) (q (w 0xaf400b41098b86 0x18c4084814d161a 0x1f6c08a87d705fa 0x4262e186f50b76) (w 0xa4a08bc3cb0759 0x1bd41ad836115de 0x120c0d783ae832b 0x1a4c3548417032a)))))) (q (q (q (q (q (w 0x1dd4220843f0212 0x16ec2e187db022a 0x298c38841098dea 0x1f40488081002e) (w 0x654534417382e6 0xacc3e58ba90faa 0x163410d84dd04f6 0x2ee400b82370b46)) (q (w 0x5cc0da86291366 0x44c08a87d70212 0x1dd43ed875705fa 0x11dc2dd85c3031a) (w 0x42637a804b006a 0x6d4112804d0a79 0x2224318861b12fe 0x1e9427986b90d5e))) (q (q (w 0x1fac3f08795093a 0x186c112404d8e6e 0x1ae40af88890c62 0x12743d284f515f2) (w 0x27f408a83bd0fd2 0x1cdc3f587e10f2a 0x5c03e8b7e8227 0x222431888ab036a)) (q (w 0x1b44553852c82bf 0x153c02687e902be 0xb2465c81130fde 0x1fb428487770096) (w 0x1f142dd87f30a1a 0x57e37a81090b86 0x13425684dd0fd1 0x44c3f7854f0c8e)))) (q (q (q (w 0x1ddc02582c91972 0x1fcc28687ed0a12 0x5c10986f50b76 0x170c3e2815f0432) (w 0xe9c296404d8212 0x14bc20589fc8227 0x1e941418baa82bf 0x1fa43898a8d08da)) (q (w 0x4541f0899d07b2 0x238400b815f13fa 0xa142af41738a5e 0x5cc3f788e1002e) (w 0x170c3e285bb0fe6 0x23b43d2418d8dea 0x238408987e9031a 0x16ec3f985c30f8a))) (q (q (w 0x11c416487368227 0x1fcc3bb87c50fc6 0x1fbc47080170226 0x1f142dd87f302e6) (w 0x1fba089c6f50b86 0x16ac0c5418d9626 0xdb4128824f0642 0x153c3f68aef0a8e)) (q (w 0xee45be418b8a9a 0x5c10c85230c16 0x5cc3f7818b031a 0x1fcc08985330a4a) (w 0x11dc2e187c50b76 0x2ea45bf418b8dea 0x2bba0c6c21917c2 0x11043f68cc306b6))))) (q (q (q (q (w 0x222c5dc854f0d26 0x5c14284ad1626 0x14940c587e3031a 0x1340b987ef0226) (w 0x1f143ac87770fe6 0x16ec37a85c30212 0x22f2026c04b006a 0x16ec3a641098b52)) (q (w 0xbc01689d08227 0x2e601380b882e7 0x1e3a0c5c9b90ef9 0x6cc3c087510686) (w 0x656333866910fa 0x202c0d983430c51 0xc243bc875b0ffa 0x22b40064195832a))) (q (q (w 0x60c0d88778835f 0x94c5f241838c62 0xb6e10d8af2857b 0x1c5216fcc2f10c5) (w 0x29643ad87790396 0x7260e488ea8397 0x6ba023c239008d 0x44404c41af969e)) (q (w 0x44601585c88133 0x15b217cc25505f1 0x5f45f642bd857a 0xc2e55b88408603) (w 0xc0218bc1d71679 0xa3c2684301814a 0xe3e0d686968663 0x3720a4c1f70291)))) (q (q (q (w 0x220c0d940dd893a 0x27721dcc07f0506 0xbfc2f743d58302 0xf8613e8d0687b3) (w 0x562204c6cb0eed 0x5663148a0b0876 0x3362207c6890901 0x1046241847d029a)) (q (w 0x2c3a20cca6b0f1d 0x206220ec3c70a9e 0x113c510441f80be 0x159424e874088cb) (w 0x11c627b84f5089e 0x2f52256c5570fd1 0x2645f582b3199e 0x143460c892b0476))) (q (q (w 0x13466258548898f 0x8ec46982910b06 0x325c13b451f8aba 0x267c1744529934a) (w 0x34c51b452d9706 0x1640d545358f1e 0x1fd202cc189030a 0x1e3c434884d055e)) (q (w 0xbfc37c4185905e 0x20840b087e28a7f 0x12416745578efa 0x15860b08c628abf) (w 0x211c43182af0fdd 0x15ce11d82b28ad3 0xe5e1d183970a89 0xe8e656842b0365))))))))) (q (q (q (q (q (q (q (q (w 0x622215c5291705 0xd8419e452980be 0x1e3c42687f510d2 0x2c0574545905e) (w 0x2ed45a245758012 0x2acc426458d80fa 0xeac5e28c5c8b63 0x14ec11383aa8b7b)) (q (w 0x17261178c64844f 0x20ba214c28f0851 0xd8411345cb893a 0x1d6417d87f48bf7) (w 0x1640d2460b92ce 0x6962e5882080b3 0x1bc209ec13d04f5 0x5a13dc42310f6))) (q (q (w 0x2c0427845cb850a 0x78c38f461789e6 0x78e14d87650ffe 0x339a14dc60b0fbd) (w 0xf0e27984f70786 0xb5e3a882f105ad 0x5bc00588cf15d1 0x18860048a730b46)) (q (w 0x32313c2fd14e5 0x189c58a896f0c42 0x6e2310cc1f051e 0x27c2313c09d0072) (w 0x18d63bc875114e6 0xfe435e83c117ed 0x2a9c23e820d0876 0x18d425c878106c2)))) (q (q (q (w 0x22244a6890b12fe 0x167c56787030df6 0x14cc4ab85d70f1e 0x1e143bd83370592) (w 0xf0664d84970b0e 0x2a2c38083f30eed 0x1d441b0854f05f6 0x24645b387810f1e)) (q (w 0xfe63bc84970966 0x326c1fc84670781 0x1dfc4948933082e 0x247408a83c18f12) (w 0x17043e743f99266 0xff43ea44b39092 0x19543eb87570e22 0xff432a87ca87fb))) (q (q (w 0x1bd2259c4b315d2 0x12e612a825917fa 0x152441b8c291241 0x199c485848106b6) (w 0x5343fd802b061a 0x12e4049883105d2 0x12dc24b824d04fa 0x12e65c4825904aa)) (q (w 0xe822e0c5a90de9 0xcc46f43a18946 0x2b9c05e81170a4a 0xf2c4ba86130d1e) (w 0xe8430840bd851a 0xe8626d891909f6 0x1522309c5671a11 0xd6c3c5822b15d6))))) (q (q (q (q (w 0xfec4d882d90532 0xbc416b848107ee 0x1ddc3bc8a4302ae 0x242c44c84970ea2) (w 0xcdc54481b682af 0x299465a836306ba 0x1d7c3ac85fd1232 0x137426f87670ea6)) (q (w 0x21f4266849709b6 0x201a16bc0931216 0x27ec401845512aa 0x1d6c3fd87f902aa) (w 0xe84266849709ba 0xd761648756866f 0xd8e26685c30a36 0x18d60648257019d))) (q (q (w 0x191e0e68b8d00fa 0xe8427f84fd06c6 0xd8e485833710fa 0xcdc1b186470ec1) (w 0xe8427f84fd099a 0x24ca19bc90b10fa 0x1bd426f83c105ea 0xbd626f83370efe)) (q (w 0x95412681910599 0x22b426943378972 0x134e26f8c1e86c7 0x1b344558bd10f75) (w 0x73429386850f7e 0x19565fe88b68c8f 0x19763fd85bf100e 0x16fc3b68bfd0a35)))) (q (q (q (w 0x191e32e86470ec2 0x55465a82e90eb1 0x105c2a48647029a 0x97c309826904a2) (w 0x137c02b80bf05a6 0x133424b84db09ba 0x2fe03e84ff09fa 0x32d43ac82ff0bfd)) (q (w 0xb922ffc14d02aa 0x256a309c2e90d76 0xa3c05a46478dae 0x198651880090016) (w 0x184c34e835b0bf9 0x25446148769049a 0x198408081b70c52 0x1d7c3ad830705da))) (q (q (w 0x17fc13e807d092e 0x17f60e6830c860f 0x17f412c82550cb9 0x2fc068827d060e) (w 0x131426684db09ba 0x137c27d84ff09fa 0x134c17a86670742 0x2fe27f84fd0c6a)) (q (w 0x1c4217ac59b0de9 0x1c6c2e186030592 0x72c13e8bc90102 0x2fc26f83a1099a) (w 0x11544034307882e 0x20422acb350b7e 0x105c18387fb0e2a 0xe8405f84cd0396)))))) (q (q (q (q (q (w 0x2cd2183c49709be 0x1c543fc8081160e 0x72c27e849709ba 0x17f648c84cd09be) (w 0x2f245da8291002d 0xe8426e83070bfa 0x9f426684df0396 0xcdc16b4307817e)) (q (w 0x2043b083a10dea 0x13743af80bf0e12 0xc1c3ad88c9099a 0x9f426684df0396) (w 0x199c5d042d7817e 0x1de43a8877702ae 0xb0c17c82cc860f 0x2e2a17cc2ff06c6))) (q (q (w 0xbfc17c8a31049a 0xb5c3bf870b060e 0x136c26e84df04fa 0x13ec27f84c5099a) (w 0xb3216bc0bf0742 0x105c49683fd11c6 0x9dc129823b0b06 0x39c09c83a109fa)) (q (w 0x4e626284cd01fe 0xc3411585491669 0x160c20b88770dba 0x13340e584fd092e) (w 0xb3626f84dd176a 0x199c16685e505e9 0xe8c316887d0c96 0x72c26d84dd176a)))) (q (q (q (w 0xb3604984cd09be 0xb4c1668139002d 0x137407f80e70016 0xe8426284cd09b6) (w 0x1f1c36f87c481ff 0x4e616285c30eae 0x45a116c8bb0459 0x1f7c40286a10876)) (q (w 0x8b438a87f90bfa 0x4e413c8017176a 0x18b443e868f0cce 0x3fc0a5810116ae) (w 0x125c26e80930c8e 0xe8427d84ff098a 0x133426f80bf0396 0x1fe207fc4d305ae))) (q (q (w 0x72c24b87fb08aa 0x137400b8bb5099a 0x2ac44df413989be 0x8b600b81cb061a) (w 0x53437a83b10ead 0x6d40d987610232 0x8b4333887d171a 0x137400b8bb50272)) (q (w 0x133426f81cb09fa 0x4e411b82768273 0xe8416b84d301fe 0x25ac60f40ff817e) (w 0x96412a827d0cba 0x2bc03082c504e6 0x28c408080250256 0x3fc03e80b10aea))))) (q (q (q (q (w 0x133426e80bf0396 0x137c27d84ff098a 0x1ddc0ab898a80c3 0x11fa05fc7510ef2) (w 0x21f44858351087e 0x32d4049849709b6 0x146a07fc4cd09be 0x133407f86670dbe)) (q (w 0x2f459d87ee81ff 0x198c040862d0d9a 0x55465a8758817b 0x8b64ab88c082af) (w 0x1bd427d891906ae 0x22da162c0610126 0x24c0e580bf01fe 0x3fe26f84dd099a))) (q (q (w 0x1f8c3ef80bd0e25 0x72c05f815701fe 0xb2448c8357007e 0x125c26d84dd058a) (w 0x13ec27e84c5099a 0x24c03083a109be 0x2e2c1268138817b 0xfc1d082ff1952)) (q (w 0x2f448c803d001a 0x325409c40bf80c2 0xe8416489370322 0x246417f803d007e) (w 0x2f9201ec061017a 0x2fc11e803d045a 0x24641ab80bd09f6 0xf626f8c1f00c2)))) (q (q (q (w 0x18665581570fcd 0x99a05ec6f50125 0x1a644fe84b90326 0x2f437a804f05fe) (w 0x2fe26d84fd09ba 0x2e343b08ad90e59 0x128c16740ff8122 0x2fc01e891909f6)) (q (w 0x2fe2df8092807b 0x252a09cc5bb0b09 0x55e05e824f04ba 0x170c30a818f10cd) (w 0x24c30889310b76 0x864460418f8122 0x93c0c7801704e6 0x161c01e82550c8a))) (q (q (w 0x55c05e84db082e 0x1f40488b5282af 0x24c436f8138831f 0x199c28d8093007a) (w 0x136c15f83a310fa 0x187c05e803d02ae 0xf40ab82bf0126 0x9640c74193817a)) (q (w 0x17c40c9818f84a6 0x55e01e841702ae 0x95420a41938ace 0x55c0c985f114fa) (w 0x24ca0abc03d017a 0x55c0c9c91d0c8a 0x5420abc4df007a 0x74c5b6871d03f6))))))) (q (q (q (q (q (q (w 0x5342ab81610ffa 0x137c01e84db09ba 0x137c0c941cb82ae 0x63c59b4193807a) (w 0x72c2a581b70ff2 0x55c04984dd0216 0xbaa0c7c193007a 0x2ce466a88670f82)) (q (w 0x23042e286110a9a 0x24c2dd85f1057e 0x21f44d98667127e 0x13740c781d30c52) (w 0x2f40ab81390326 0x4e626d803d0126 0x16ec09c86450e99 0x4e605e803d0126))) (q (q (w 0xf40c7c6450de9 0x4e609c89310126 0x16cc07c825f0355 0x1b642bb861c8327) (w 0x1484109826d1126 0x2ed443b83bd069e 0xc8400b8507068a 0x2aac09f8143018e)) (q (w 0x69c5c281ab0a52 0x2a540a3825904be 0x16b42a684dd04a6 0x4e40fc85f10326) (w 0x17bc26f84db02ae 0x75c3634139807a 0x55c1818138827f 0x1f1c0eb87108273)))) (q (q (q (w 0x24c15f86f48287 0x55c181803d0272 0x55e0b983348273 0x14b20c9c6050aed) (w 0x11a20e5c2e50b22 0xa8c173422d8796 0x8f601e81390a7e 0x225c2648cfb0579)) (q (w 0xf417f85f11652 0x143c61b42678272 0x14fc13382a3047a 0xf601e81391652) (w 0x4e612b80c9052d 0x8f63c684530e5d 0x6420c5c18b0ff1 0x263a133c25b04a2))) (q (q (w 0x1fcc40482f102a6 0x54c0d881010ede 0x24a15ec76f0fe6 0x54c15e87db149a) (w 0x1d3215ec76f0fe6 0x137441e80490392 0xaf400b8091105a 0x7263b787f3179e)) (q (w 0x27da15ec5871639 0x24b2162cc270736 0x269a166c2a501d2 0x236c29342d78a1a) (w 0x75c1dc42e785e2 0xbd626789e485d7 0x1cb43a181e70e71 0xc1e0ef876485f3))))) (q (q (q (q (w 0x128219bc34117b9 0x170c65d4341950e 0x9ac1158549122e 0x1b8c36c864f129a) (w 0x50e0a18774868b 0x2ac26e80b3002d 0xd46199821d0062 0x113c2bd827d0f69)) (q (w 0x137405987ff002e 0x1b8429788050a4a 0x16ec40482c90e72 0x1ce402281d106a2) (w 0x202437085330592 0x5a022c7150b76 0x27c26e80b316fe 0x8742728779008a))) (q (q (w 0x1442022c00d0ff6 0x584241435189ca 0x436055810c86af 0xd8e10b82371455) (w 0x32a1d0c41b0295 0xd3c19740cb849a 0x144a197c0070636 0x67c63343b989ca)) (q (w 0x1bac20383c50842 0x3344151826713a2 0x1b8432d85d10a1e 0xd8c0248203043a) (w 0x139427080070012 0x13742af419f89ba 0x67e1b1819f0407 0x8741998be30d31)))) (q (q (q (w 0x1bd40884363833e 0x199c641887d029a 0x26f411f830d0f46 0x1b845f183630a5e) (w 0x24022821d0666 0x5c1dc84e5000e 0x43626e819f021a 0x4463a681d30f19)) (q (w 0x2b1c370832f0a6d 0x138410182170bf2 0x4320cfc10d013e 0x13741a842038a16) (w 0x90c35a84f6865f 0x236406583bd0a56 0x1ae437182e5047e 0x534633818305fa))) (q (q (w 0x404094801f0dd6 0x60e00b8007058e 0x12045cf815b0f71 0x154c24e80d506b6) (w 0x20cc39f883f0776 0x20d4407879b1062 0xef4485897511ea 0x19b4337891d0dea)) (q (w 0xa1445586710cce 0xa8c28786f30bee 0x174426e818309ca 0x196c29985250a5e) (w 0xcbc10e83330dc2 0x1c0048045001e 0x67c086809f09c2 0x27c53180170406)))))) (q (q (q (q (q (w 0x85c5bf40d5821a 0x152c3a4410d8156 0x1b820adc7890c6e 0x61c13241838a5e) (w 0x162c3038001092e 0x214c00b815b0a22 0x11415c810d0592 0x1fbc2df80070012)) (q (w 0x8741998be310c6 0x6b442380930dea 0x13740c180d50c6e 0x214c288814e830f) (w 0x61c43784dd0592 0x3543f78093035a 0x1e220c3c183108e 0x61e0c1818709ca))) (q (q (w 0xb241a88ba50dc1 0x1c0048045050a 0xc20cfc10d002e 0x113c16181350066) (w 0x14ac07d859b0216 0xc7c32284070d7e 0x14941dd837d0726 0x8745f180d50126)) (q (w 0x1b842e884e50666 0x19b44ba866b0c32 0x1140cf83bd1156 0x43400b80070012) (w 0x60c27082c906a2 0x117c1178cb88063 0x27c135820b036a 0x21f4449803100fa)))) (q (q (q (w 0xa1427288ab0cce 0x1c004804501aa 0x5c199821d17c6 0x13841648351021a) (w 0x1bd426e84e1030e 0x2782018c0d50126 0xce3a7878f01a6 0x1e1a022c2f30c81)) (q (w 0x10841d0409f8812 0x4361428a2881f7 0x60e10b82370db5 0x224411f86650731) (w 0x3fc41841878aba 0x21f40cfc6f5123a 0x29cc20b81d90cce 0x1d82101c0170592))) (q (q (w 0x15742a4420b8b7e 0x9961d98016842f 0xb0e45588f7187d 0xcbe3c48b990ef1) (w 0xb7a199c36b0fe5 0xa3439542df92fe 0xa36590830d10de 0xd4600680a916fd)) (q (w 0x1221b1c68b176d 0xa1c26b436b89b6 0x7b422e8206850f 0xdf65668b9e840f) (w 0x2c7a1c9c42d15a1 0x86436d43998102 0xee612a82e48743 0x227a1ddc2190b5d))))) (q (q (q (q (w 0xf2c29083ab0a4a 0x24dc1ad87150052 0x1f412a869d051e 0x1fe4139827d0da6) (w 0x201410c82a1027a 0x9141dd82450742 0x86434e8272827b 0xe86006896500c6)) (q (w 0xc3fe83fb0679 0x2bc4a581d109c2 0xa3c12c835b0e2a 0x1de4005807d0d3a) (w 0x49c08f87fb0e72 0x8644b282730742 0x4f6496813d0fbe 0x3407689531281))) (q (q (w 0x3b6496813d048e 0x3b40168be31281 0x280a016c219125a 0x3b610c827314ba) (w 0x93409ec2591295 0x2504016850d01da 0x7445b6402d8f5a 0x3408f82ce81db)) (q (w 0xd8e1b18116848f 0x12c28483dd0ff9 0x93c5fe880b18a6 0x16ec404822b04a6) (w 0x12c27087fc8743 0x9cc12a81091016 0x8642dd88090742 0x26cc01687fb1006)))) (q (q (q (w 0x1ce40e881b50c52 0xa944968101023e 0x250405580a7001a 0x2ae3d680ad0ef2) (w 0x14bc4fe83b712c5 0x1fec0558805116e 0x27ac52d40ab8f5a 0x11344fe8291022a)) (q (w 0x2ac4a087ad0432 0x261c55640ad8e2a 0x195440543a198a6 0x149412787fb0742) (w 0xa428489631892 0x305c115800d14ba 0x200c3d6821904e6 0xede4028941005a))) (q (q (w 0x1fec65284db0a25 0x18c44a68bf90ffa 0x2edc1b186e30db2 0x20141e587790a4a) (w 0x42422643638e2a 0x253436c89c31016 0xd8c4b18323022e 0xb4401827d04aa)) (q (w 0x1eb410c894118a2 0x1fe405688050796 0x15d41db87150156 0x1eb410c894118a2) (w 0x1fe405688050796 0x2592055c7150156 0x2ac056c279049a 0x2b2055c7ad0432)))))))) (q (q (q (q (q (w 0x1eb410c80ab00fa 0x2ac14787ac8157 0x71c0d08a7286c7 0x14f43688631036a) (w 0x2ff4402880b0a9e 0x94c1278251184e 0x1f41158803048e 0xb41668c510ef2)) (q (w 0x24b4070811f0202 0x341528be10a12 0x28c1398c171282 0xd8c58a821904f2) (w 0x2922016c7ad0156 0x153425d40018002 0x3865f180028157 0x26ac05081c70661))) (q (q (w 0x1ab2166c7430ab6 0x1d0c2ad89ab0436 0x4a426a42cd859a 0xd8e3a1855b0e7e) (w 0x1b421dbc5c30e7d 0x8bc14285410502 0x14243a3874906c2 0x14842918be30a5e)) (q (w 0xedc39a82ad059e 0x1ccc272873d1536 0x5b42568009059a 0x26c0e38363038a) (w 0x156c27182f91356 0x1143a742818e86 0x95415981090e8e 0x1d340dc827d049a)))) (q (q (q (w 0x1bd42df85bb0b86 0x138c272873b0e62 0x8c0e3855b0e7e 0x1c16687330502) (w 0xd8c0e2816d095a 0xbe44d5809b038e 0x1352011c7430ab6 0x8e39f8023043a)) (q (w 0x8ac11782b30e8d 0x1f464b8818808b 0x228c207822b008a 0x1d2424e82f30512) (w 0xd6c1b3815f0e9e 0x14342a88ba3095a 0x2a6c0e389ab05f2 0xb3439984e50e7a))) (q (q (w 0x1cd42dd874d0dea 0x156c39f84e30b86 0x127451a40458e86 0x26a405585ec8137) (w 0x30a445186a505da 0x1912055c22f06c2 0x1d3c2d480ab092e 0x1ccc256822f0136)) (q (w 0x16ec3a686f5059a 0x1143a383610e7e 0x138c54d84e50e7a 0x2cba022c7430ab6) (w 0x1bd4022816d0672 0x156c011873f05f2 0xec426a40238e86 0x1cfc37a814d0e7e))))) (q (q (q (q (w 0x1bd439f40458046 0x126424d88b28137 0xa061ad8ba28157 0x185c2dd852f0e99) (w 0xa0423e890b0d5e 0x28043a3850d1122 0xc8c399873d0e7e 0x1af410680ab0876)) (q (w 0xc94193806d0bea 0x1cfc3a2873b0e62 0x161c0b281630e7a 0x2ae50f84f080db) (w 0x1d242dd89fd0e99 0x11e405583bd0512 0x1cfc2718a9b08f6 0x2ae2ad84e50e7a))) (q (q (w 0x1a6c1d782110885 0x11f435286a30d1e 0xd845778746841b 0x1d3a108c73d06b6) (w 0x83424b849d02a2 0x1cf439f806d0156 0x2a6c0a6809b0422 0x71c2ad84e309ca)) (q (w 0x2544218847c80db 0x10d41d440ab8d1a 0x1b427784ed0156 0x114256809b0422) (w 0x2a6c4d582f90046 0xb34272873d0e7e 0x8e3a1855b09c6 0x2043e540458e72)))) (w 0x204416406d8e22 0xa1c38e409b8e52 0x106c781108e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459641489936854962546992660494),(1,1982578),(2,86448526675461624815624211),(9,2535548817783202240660741470543901),(10,596747853951963501626255376520),(11,1425454),(12,1139547611097399374),(16,9187577560622870315190),(17,1008889883777048600),(21,704545),(22,12281446446),(24,136903090692231),(25,5801393134317497642352485331558432),(26,5829734127279257419805),(27,66800826086393288456257672),(30,2072801),(33,53198639705774138227523718),(34,123155503128600),(35,132502896500875),(36,15033811097),(37,5829734127279257681952),(38,5829734127279257632800),(39,1491030),(40,34155733468823776454246414),(42,8302025743848803926161),(44,4462669911486872350414054800654482),(48,8043618172539943247899),(54,7600878292668978028559),(55,8633724794875492786192),(59,9298280512273448853643),(67,14955417426364607916704153666395979791),(73,1523798),(74,594240538702696449274649370656),(75,34155069282436737415774239),(76,129207784399023),(77,9150512881256066441231),(79,4746544408705659745456456798027790),(85,12359732910584870133834),(86,100617059352718),(88,927837191354318991),(89,123157583757359),(91,981886983952621703),(92,1094477526070321287),(93,129204898627759),(94,1982650),(95,1523827),(97,14026924169),(101,936842740469186696),(105,9298140900131283918875),(106,113812004331655),(108,1121519462786007127),(109,119860794843279),(110,37783101309056312618377276),(111,136905372819632),(112,129205905178738),(118,10551893411576533925905),(121,1099011914909302966),(122,129207784415402),(125,7859263322892843270280),(126,56825417187140972361957516),(127,708148856186422557187770679327),(130,12765709902292852555850),(132,1139547611231387825),(134,279805884528870633537433624608),(135,100066162573335),(136,9150296712871999447073),(137,136349643104280),(138,136905507086561),(139,12322933991431280402446),(141,102816082436235),(151,5760432135305116150217077826986007),(155,932341339932188806),(156,72543223819645215950618760),(157,3793251322183626716508730083762190),(158,133606434807978),(159,34155069282443883503108113),(161,819742003264143393),(162,66498779112442267255906444),(163,16980222109),(164,8301971678659351879825),(167,37782510941182860168790047),(168,9335043381186522202257),(171,8966045471310599381175),(172,5821276887632230846348690110758926),(173,5801363423756554793225886947270721),(175,136905372745934),(179,842273747377643659),(180,1134992874514653270),(185,1094484123408851079),(193,1085470326815842439),(194,343043510197258061073494111458073199894560),(195,40047760313750241626164662877933756571),(197,927828394858102817),(198,124258639863983),(199,139104932823127),(200,1094478076094898346),(201,4169450593402942357552),(202,41875611032554197509655314256770580494),(204,2398292919958622126094),(205,134156727894237),(206,136905372426415),(207,5801368375515678908071657339215904),(210,9298140911124588765262),(215,8965964399369407094918),(220,6493974576207536177288),(221,1080987611398791183),(225,8855491110951476633678),(228,86447346525261846580297759),(229,606664070164329536047505957034),(231,1135044011537080521),(236,792357796398584180031326715951),(238,711654513233231905),(240,279803768576604378913216659487),(241,123155772473377),(250,29319808824921777947009053),(254,1008919578779279507),(255,72543814246047864993816657),(257,41875732786451682127723134571116740764),(258,708177871660773688811612012558),(259,36573585072016539659739153),(260,139104597450940),(261,10469924892),(262,4868318094491412269968084883996694),(263,1094503917168320687),(266,100061598367774),(267,132506923385002),(272,279806791223248854758038175773),(273,124257096319111),(274,29233222134314316329596799642261265991261227237386),(275,32644945174223510810738702),(276,842264395085242383),(278,13577312604387052888081),(281,981871590654828571),(282,66498926925102680015872140),(286,9150296712869919252510),(289,911200040096166663786538336303),(291,1116993323036393606),(292,1058449279075737739),(306,6419975901588790714400),(307,133603213631629),(308,936852637080494216),(311,747788327911460538984306098190),(314,100616522317962),(317,1085495068377948360),(325,14508844018487257410486286),(326,96723363809126563359186976),(329,15704965226),(333,1135009371148230714),(334,7600878276727670267955),(335,9150638968849547518027),(341,1139544862049919163),(342,8929061901822569136274),(343,2312459641490674747247342876098591),(346,1441247545854009376),(347,1121529914052755601),(349,41875550224951558840868848560834469920),(350,9298280541962477576307),(351,1139547611231649980),(353,34155733468823776118824992),(354,136905372573872),(361,995415378242396298),(363,133606434627731),(365,124258304254087),(367,1022611016632481673851699683375),(369,120409073991837),(371,2398342465052081365018),(373,2398346971400487780369),(375,132506721837198),(378,1139544310683238557),(384,102816082550923),(386,113811198918791),(387,8264843959344669401113),(389,4746638510286148659736794567761967),(395,4169319980765129392145),(396,14794739153262386675778),(404,113261912186958),(405,212947450041573385342862573574),(407,4868169531711694908423551915900945),(408,6457081085311338004614),(409,41210814413745933865844880046157168666),(411,136128400686889749762659555718424179056646),(412,12550643851),(414,27506087995559712257204238),(416,3189142692455342283396361881810283811928391690),(417,1032515441575152628214060523546),(418,502295990223256213039910209210082237210638),(422,563003285641371677),(424,788221204926447754),(425,119310502117542),(426,16175079625),(427,12765556771658043711519),(428,8560262142083443318919),(430,1121482079390318620),(431,34155733486843122430631968),(434,1099011914909565140),(436,986403777450582091),(437,14698266777),(440,12987052816778589241376),(441,111225787599529899735916561),(444,1053963823470985419),(446,136129065463146919049809389030130734678022),(450,9150639005139001606187),(452,85767947010076),(453,9298086840441269624910),(454,37480722275694266527842370),(455,4746311655727807407251948566659086),(457,74055451198996003905839258),(458,129207784546474),(459,129207784546445),(460,309512515798619631598134616081),(464,37783101309060161378844714),(465,86446239720617418101612558),(472,133603213631642),(473,4169432579004432769056),(476,102816284025002),(480,8966198607443301482526),(481,8276094665860160089353458796740640),(490,986391134678147211),(491,15100985422),(492,139104597278907),(493,111230030769542853118722102),(494,1094498968963309715),(495,13892272158),(496,96218407903247),(499,6040436766),(502,842273746840707227),(504,129758144512189),(505,133603213631515),(508,123709890478110),(511,1491059),(517,127558517137614),(518,16644841550),(520,856711332602670283501880361034),(521,9298276025712023183453),(523,16107970638),(524,9297870661063897899023),(526,309519165923789306371334471709),(527,6493974575108494336139),(530,133605831155925),(531,86871888371745),(532,129204361502859),(533,8670987648019868278954),(537,1292601816894627872),(539,12483739706),(542,129207784415407),(550,2031680),(556,16107618416),(562,240186664709775268365698596889),(566,136903761952921),(568,871585958027008451779867836448),(569,136354476007576),(570,1139543212648005808),(580,1008893188419747873),(582,1982646),(595,1139531114865975474),(596,8855491099955487432747),(598,1008908581313396769),(601,4908937406032765380840719876587664),(602,874060931337305936670510252112),(605,109411771653779054783848495),(606,12986944724889504055321),(611,9150679564476636315823),(616,71335294308877396354613386),(618,100065759387672),(636,1080947480969617441),(641,139104127246514),(648,123155906756641),(649,123155906691105),(650,123155504037921),(651,7674638256169058181256),(653,16644276252),(655,1085496717443973295),(660,8043618172539877081231),(664,83569393541151),(666,7018337715373481954060030612308060),(674,41875428490876228158385511650449162254),(680,1094498968896233655),(682,8892267480221964443790),(684,10551893420373029634070),(688,104576031409769848825667615),(689,102814874558598),(690,1134990677303369817),(692,326709956585003475463318658877276886925343),(696,139104395591837),(697,8966176085595867439242),(698,927828394523099279),(703,15033876654),(708,1139539912234066076),(709,29319845736439718850330655),(710,7600900822768723034127),(716,1116976276310319127),(720,279803768576604364068803043350),(721,8965964399368870273158),(722,279801955114087981224439193614),(723,13724918087124272185396),(728,9298212975317508284491),(730,9298280542513307254996),(732,103916131180714),(734,827011653689239581708784320526),(736,139104933027927),(738,16644685902),(740,109411734719758510718410799),(741,95665095450673),(742,4612208486566060097565),(743,76473745654662473696542925),(749,16107069552),(755,1058462474557808840),(756,139104395444254),(757,11678245017),(761,12322825909438941618190),(762,14351864145614343323654),(765,32644945174229558191841294),(768,1842027226665910306),(769,16644177936),(771,3514655),(772,3547451),(773,1135009371148263485),(774,16644923619),(775,702630267856855070),(776,16644784218),(779,106394327247843223807918159),(780,3449113),(781,3547417),(782,16644964464),(784,6899870500373311791134),(785,3416349),(786,12765583798204147130397),(787,53199193144131744341041287),(789,136349911097375),(791,16644833376),(792,3547423),(793,37783211944481459865616416),(796,1801505829296980022),(797,102816082608267),(798,1008889883709939743),(799,100949475383920686996774982),(800,18943669321190374361728577888852500514),(801,16712081597),(802,139104933011676),(807,3547439),(808,1819520227806462006),(809,788210208870621318),(811,1414228693312036890),(812,1008892086827352125),(817,10551893412126692425745),(824,4169432579004432777248),(825,14647165200672710262850),(826,1094478076094898330),(827,15906332826),(828,14942313105852063088706),(829,3579064710499651502097),(830,1116994972370542650),(831,66498779342142890883367052),(832,65289410557456870878118033),(833,981871590655615111),(834,264946977058585738679398121486),(839,3481935),(840,3514703),(844,2031858),(846,15772238001),(847,76169927396920719559073873),(848,27808651527885493341773846),(851,3514715),(859,127556637876359),(864,7600878300365559554063),(865,98417968996495),(866,136905372827819),(868,100617059156107),(869,32644945066125572801159182),(873,1058448728514674830),(874,1878069771875745852),(879,1441187618846146589),(884,1062952877964779659),(885,12550815898),(886,911196410293036462894704099358),(890,1982551),(891,111225787599529898595065903),(894,3416445),(895,133605831188693),(896,309519165923766794971609792538),(903,940906974040123966614305194044),(915,942144),(933,1080987066072694873),(938,9298239962829606625341),(953,136355549880529),(968,1053965468308422745),(978,837753100084912186),(981,23879015370789649801011222),(987,7342856270845887489854323978526750),(990,136904365957321),(998,1135039055814598703),(1004,1080987069696835665),(1010,8043492068451037167649),(1036,6493974573458757107851),(1058,264946674421302480245042307086),(1071,702645111263797276),(1083,131951059410991),(1084,12322934001327489499206),(1085,14832836817),(1086,3383583),(1087,2629919),(1088,190769629986848),(1090,10551947470165694996502),(1091,5756068766866727477337),(1092,3547457),(1093,238048629882912),(1096,133606435258566),(1097,3383599),(1098,12986944725439260139551),(1099,139104395952315),(1100,3383611),(1101,76171182140358783877128334),(1104,136355146186839),(1106,716158662683549838),(1108,103366643761179),(1109,1441214007527989280),(1111,1080949679992578107),(1113,14315123807345938333762),(1114,1121528813467541680),(1115,16643711040),(1116,10551947470165694996494),(1117,292759816382890001),(1119,16644489303),(1120,2031798),(1121,11142315338119512449038),(1122,139100771532939),(1123,12322861933837510909966),(1125,1094477525801844870),(1126,1441220604597854256),(1128,109962371203209),(1132,16980541611),(1134,1008923428546789520),(1137,1139547611231568050),(1138,19647258394216945615552526),(1140,3121505),(1145,16912924796),(1146,3514721),(1148,1445708812874547232),(1150,29319698112943135964528654),(1152,1058470171944280203),(1154,1053925883809448025),(1157,3383643),(1158,1562802403186245712),(1159,1139547611231772854),(1160,76471457997153916479946886),(1161,1292566082363932698),(1162,8855491084563197567006),(1163,14631223386),(1165,10604142622),(1167,100617126535338),(1169,16913465468),(1170,1491008),(1171,842273747645841542),(1172,12215107614),(1174,100617260753046),(1175,139103053766856),(1176,16644522042),(1177,16644292638),(1178,123709622239385),(1179,846779546565206150),(1180,103366643826827),(1184,1982528),(1185,819738701575430231),(1186,123157516910679),(1187,6369290704535133481679323430084634),(1188,133606435037354),(1189,133606502391978),(1190,3383631),(1191,34155733468823776722681870),(1192,3416411),(1195,1139547611231748312),(1199,4543695553870128572376666044727430),(1200,129206375235771),(1201,127556637876399),(1202,100617059385486),(1204,1139547609688015048),(1205,2398292919958622093326),(1209,132505715417264),(1210,3481969),(1211,133605831123122),(1213,1135030266030686301),(1214,15772238013),(1215,3383659),(1218,123155503849561),(1220,132506990485670),(1227,1080977169931051089),(1228,9298280539211013521520),(1229,9335174031210079535316),(1230,132505379938511),(1231,129207784136843),(1233,72846488503903778604712080),(1235,133605830647955),(1238,12685009038),(1239,122406174417886809864421391),(1241,3416427),(1243,9187573052623585460403),(1245,102816082608270),(1246,1080959577744744497),(1248,11806758476523107786784),(1249,13577366650333239574576),(1250,702630265642000443),(1251,136904298930380),(1253,8707628864760642625600),(1255,132506252378321),(1256,1094477526070509718),(1257,1094477526070542490),(1258,136905372631185),(1260,2398346963154150572054),(1261,139103993028762),(1264,10551929440923711389721),(1267,309504657042854804172140847118),(1268,36225235722844402671085378305479933969),(1269,14027399334),(1272,1441220604597633053),(1273,13356005721448725102666),(1274,13355909257),(1275,136905372598448),(1278,16712081616),(1280,264948790484262719457119920175),(1282,96218744414354),(1283,1292586425275514912),(1284,29319698112917294823981070),(1285,23879015370781403396653070),(1286,10551803340134145040406),(1287,114852565058373786924490781),(1288,62871522110311706454532236),(1289,1445717610041507888),(1291,136354475475033),(1296,29319698112943136233275424),(1297,29319698112917294823981078),(1298,30908242657111673064529238687224348704),(1302,37782916796576828725092377),(1304,534854175943384603354314457224),(1308,1121529914053107925),(1309,1085481871218172070),(1310,24181431311140196295327761),(1311,1292583126337929242),(1312,111225344855148633803726895),(1313,12765561280206010277917),(1314,1094503917638238408),(1315,1562802403186180128),(1317,1008927827197239452),(1318,10551929453568162258970),(1319,5756032712776511356943),(1321,16980541660),(1323,8043708269824413597895),(1327,136905574195416),(1328,1139547611231781084),(1329,102816082436238),(1336,9298276039463033012434),(1337,86871888822305),(1338,1508759207657734176),(1340,8707921672962785788108),(1341,133606502392010),(1343,616566981956874076480680189984),(1345,846779546229530781),(1346,66497229585940075653529739),(1347,8296213655892576140887563882840074),(1350,1121529914053034197),(1352,96218677100679),(1353,2292152473388911681105456876044358),(1355,157784281153568),(1356,37782289463144990367801366),(1357,981868288160776225),(1358,238048629981216),(1359,896306371543924372040243961903),(1360,10551929453568162258958),(1361,27808651527870649867649046),(1362,1914073277308387342),(1363,109412398870107956041179215),(1364,1080981022584717456),(1365,792729753094414482),(1368,139104395854000),(1370,1121528813534691528),(1373,66498742345056558871937164),(1376,1121529913046376658),(1378,139103053611165),(1381,1085468127255470222),(1383,14020088509751939129436),(1384,8744747586220979339412),(1386,8855364983771751915550),(1388,86441406191725022686732313),(1389,9298276039463636992210),(1390,1504253408134668358),(1392,1094503917638262985),(1393,1441214007528095791),(1394,37783211944482009621430304),(1399,16309379274),(1400,109962371137673),(1401,15168250022),(1402,1094477525197996179),(1404,29319845686869884500394006),(1405,9335174031210750632114),(1406,127556637876270),(1409,1139547611097424059),(1410,16174940361),(1412,10588913033502559690766),(1413,121510733349021),(1414,103366643802266),(1416,127558516916398),(1418,96768768483463),(1419,87421711769734),(1423,37782289463144990367801358),(1424,1441220604597854240),(1425,1855518783758925841),(1426,1121528813534781646),(1432,8965964399369407144070),(1435,139104060407965),(1441,871610736541905742518072639502),(1443,8264961087019841667105),(1445,8634058098081557733406),(1446,1094503914685292727),(1447,1094478076094898315),(1448,133606435012778),(1454,123615100291544634567647238),(1459,123709890822301),(1460,1441187618846318624),(1462,10551893412126692392977),(1463,819708462119526425),(1467,132502896590990),(1469,819708462119526417),(1471,11745411214),(1472,29319845736440270149992480),(1473,8670987648019868237962),(1474,8117414157133615882380),(1478,10551947455322220896270),(1480,34155733486838174628306976),(1481,8707705472689995227281),(1482,8265082710607321956496),(1483,8966135548799832473746),(1484,309519165923712737481087778833),(1486,1017922379652120710),(1489,15772434634),(1491,12322785372643577421855),(1492,15167774855),(1496,1089984371266732177),(1498,927828394320977935),(1501,36558191914892600202963949795669016714),(1502,9298086833846011830353),(1503,7600896314770914394139),(1504,15033172023),(1505,12987070831177165439005),(1507,8634085116382599127127),(1511,10551803340134145040398),(1512,103366643810479),(1513,824256600088977543),(1514,1135043461848514738),(1515,1085463728605094034),(1516,96217938935951),(1517,534850549165912247018506551430),(1520,124258639724678),(1523,121510666330258),(1525,139103993348271),(1528,8264857502583775559738),(1531,12322906976431257542726),(1532,12322906976431257542670),(1534,1139547611231781052),(1535,15167963241),(1538,1032515441575152628765896966170),(1539,1135028616763613340),(1542,123709286932626),(1544,123709286916241),(1547,96768768655499),(1550,15906234534),(1551,10604453918),(1555,136905372827824),(1558,16108036313),(1559,13355929156955920621615),(1561,129203220398110),(1562,8043735295270669844679),(1563,124258304319667),(1565,1017930077709983923),(1567,12987016787981637378080),(1570,87421443301514),(1571,7600761199081552486428),(1572,130303940485286),(1573,981899631557959818),(1574,1094498968896159890),(1575,1094475325906346131),(1578,702614872478982169),(1581,134700376170642),(1584,15033327712),(1586,13355924648408021327914),(1596,65893947393870761792094364),(1597,500184299868763656465291255862),(1601,102815746990234),(1603,153824247165813226898073070772647151149090),(1609,1657454962584387632),(1612,8080516174183870578843),(1614,86869069873182),(1623,8265123242997524987979),(1625,8633913996085943459883),(1628,837756402310529047),(1633,12322780866295170981919),(1635,11806425149670160719904),(1640,1099011913835569335),(1642,15906300079),(1651,123315045737123898500644930),(1659,124258639724687),(1664,824255500577259655),(1665,136905372336299),(1666,1121529914053107921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087696 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84602785c31965 0xa140c59d0005 0x238c00141098212 0xa84093892c850f) (w 0x194a144c0a9001a 0x2bd400142b3813a 0xac2e1835c859b 0x29cc60f81cd0a36)) (q (w 0xc96315893285f3 0xbe419282c91249 0xd440542f994e6 0x1fec26d803d0ffa) (w 0x2ce059802c864b 0xbe41928327924a 0xd440f43258eb6 0xd8e41788210ebe))) (q (q (w 0x20e400b8acb0e35 0x1c0403e80910102 0x129402788370d0a 0xd9e0aa803505f6) (w 0x2b600b82190159 0x2e321dbc07d0122 0x16c441f83b702b2 0x136c0aa836711e6)) (q (w 0xfcc1d14159807a 0x27c4333887d0366 0x56448b884d076e 0x136c01e8363064a) (w 0x282a0acc2f909ba 0x8cc1db833d0876 0x170c02683610eae 0x1d843b187710ed2)))) (q (q (q (w 0x137417c836302b2 0x1e3a0acc03d09b6 0x1d443bf8781006a 0x136c17c81590467) (w 0xbe41194159807a 0x6ca119c03d09b6 0xbe41b18a97076e 0xf4192860b09ba)) (q (w 0x564286855100c2 0x10aa030c23309b6 0xd43ab42338476 0x13c2e188f3122e) (w 0xbe426d803d00c2 0x16a40cd8644806b 0x9645e8857e80c3 0xd8e01e82ff0bda))) (q (q (w 0x46c14786271195 0x71c31e8513084e 0xd9e0ed81ad09d2 0x76c1b380490c79) (w 0x7b4193436789d2 0x13a402483a3808a 0x7ac53187148777 0x14440228bd903da)) (q (w 0xb8454841eb89d2 0x4860e38121038a 0x2f6409083010019 0x4861dd82a703d6) (w 0xeec09086210a25 0xc9a090c4e906ce 0x13a4289862103b6 0x13940fe86ea83d7))))) (q (q (q (q (w 0x3410d89ba854f 0x7ac18082a717b2 0x4861dd812109d2 0x1f5a0f5c4e90745) (w 0x13943e580dd056e 0x2d1c10a871105e6 0x48414988f30f8a 0x7bc0ed802b0b86)) (q (w 0x7ac16484e9064e 0x12405184e683d7 0x153c36a868c842b 0x19c0a242a797f2) (w 0xf941bd805d1822 0x8441d087d6828b 0x13c2e1829311e6 0x142468289ad002e))) (q (q (w 0xce407c80f300b2 0xb242eb852502b2 0x13f41de84df0b56 0xf426d85050a02) (w 0x143c55a40598016 0x28e426e8aa9063a 0x2aa406f84dd1552 0x16ac24640df89ba)) (q (w 0x37c2be82c90bae 0x37e28084dd1552 0x1dda0acc4dd0815 0x8463bc878f119a) (w 0x1c440a183990f89 0x249449488f3122e 0x5642c882e50b86 0x105c01e84db09be)))) (q (q (q (w 0x175c1268255009e 0x140401e82c90b6a 0x17ea0acc0df139e 0x1f543eb87dd18f6) (w 0xaa42c685c30f9e 0xd942cd85090a32 0x136c027841709be 0xd9e60684dd007a)) (q (w 0x2f6a1d0c04f0dea 0xe8400480e901c6 0x15242828501077a 0xd3c1fa839b0722) (w 0xd425940e389ba 0x152412a80e3034e 0x137c2e8824d052e 0xe6c28284fd09b6))) (q (q (w 0xd3c1fa839d0722 0x137406f89cf02b2 0xb2424640e38592 0x1c9408c88ba82b3) (w 0x15e437683db100a 0x13745da8877068a 0x105c02784df09b6 0xd9c2ba8278868b)) (q (w 0x143428c8345002e 0xfd41b2839b0722 0x1374292834f0ba2 0x4541de84df09b6) (w 0x50c58f87c4868b 0x1dd43e787c70fba 0x1f405783390b86 0x13c01e84db09ba)))))) (q (q (q (q (q (w 0x28121b3c4df006a 0x9dc4d683a1970a 0xe7419a852106ce 0xd428284fd0636) (w 0xe821d1c4dd09be 0xd9c13b89ad04a2 0x13f41d1832113d6 0xd9e26f80350a0a)) (q (w 0x87c29089eb0669 0xc321b3c4dd06ce 0x22242e189250286 0x2ed443b83ad0d26) (w 0xc8c0148279002e 0x13c26f84dd0a42 0x50c59143a1882e 0x170c44987110f8e))) (q (q (w 0x5c5da887704da 0xd9c1d082130436 0x13740ac8115068a 0x38c06f83bd09be) (w 0x62206fc2c9009e 0x100c17e852900b2 0x3e421781a30356 0x1e45778c110b56)) (q (w 0x37c0ac8035028a 0x13f426d84dd09be 0xb2c02cc5010a0a 0x5160ad880481c7) (w 0xeac57189cb0ff9 0x1b8c36c8889129a 0x105c01e84db0486 0x1d240e9856882b3)))) (q (q (q (w 0x136c1db8159100a 0x9b615c84170b0e 0x1e2448a82850325 0x5c13687790f1e) (w 0xbb412a824f123e 0x1641de84df007a 0x64e28085d70a4a 0x2e9c1db8441036d)) (q (w 0x2224318894d0422 0x137c12186e30db2 0x6de049803d082e 0x211c3f783b71089) (w 0x5c0db878910c6 0x2dc40c833104fa 0x69c0a685290312 0xef426d8193170a))) (q (q (w 0x105c02c850509fa 0xfbc1f2803d0ada 0x1e428085d70a4a 0x6aa0dbc4df006a) (w 0x6dc17e8cd10842 0x16ac071803500f2 0x304428284fd09be 0x1a409e804281c7)) (q (w 0x312c06d805d000e 0x136c26e80e315de 0x622071c0590a0a 0x2e1413081a70482) (w 0x94403a84d0827b 0x190c01a8b4d027a 0x2aa42be855d0596 0x141427e84df09ba))))) (q (q (q (q (w 0x136c2eb80e300b2 0x14341b241898a02 0xd20c4c4db0312 0x258434e897d027a) (w 0x137c1cd8391073a 0x4f628284fd09b6 0x95c6258067034d 0x13f426d84dd0d3a)) (q (w 0xbf401a40678a0a 0x8fc0e581b789be 0xfd20e5c4db09ba 0x137409e89cf15c2) (w 0x38c0c485d10b56 0x34145548aba827b 0x137c01a82cb04ce 0x16428284fd09ba))) (q (q (w 0x2aa20c4c1b701c6 0x84607184dd1472 0x200c121c10b062d 0x1e1c3a3872310c6) (w 0x3b40408b0884db 0xbcc1db82a681db 0x1c4c39587250e2a 0x4fa153c417007a)) (q (w 0x1ce418bc2f302c2 0xd1639b874f0e92 0xa9c1a2810b01d9 0x3b620b8093007a) (w 0x1c2c3bb81e9065d 0xa9e39787790f1e 0xe6c1ce81931575 0x13742eb834f07ea)))) (q (q (q (w 0x164282850109fa 0x27a44234193939e 0x1ff442687e50e3a 0xa9c0c9859f01da) (w 0x8444e7841704da 0xef426f80350596 0x136c09e80e300b2 0x38e0c48093007a)) (q (w 0x61c28740ed817a 0xcd4375852f0816 0x136c26e80090542 0x4f61f1803d039e) (w 0x2ad4613855d0a1d 0x62617e8aba830f 0x77415d86711281 0xe744b085250312))) (q (q (w 0xfd443b85b50722 0x13f41de84dd1552 0x136c02c85050a02 0x137c01e8017039e) (w 0x1dc2168bba8313 0x15f417482e50bae 0x273c126825704aa 0x13740c4813d030e)) (q (w 0x141427e84df09b6 0x4f601e81cf0a02 0x2ddc1398167015d 0x137426f81830522) (w 0x143c67b4167846e 0xe444b0821912ca 0x137411b816707ea 0xb2c09e803d039e))))))) (q (q (q (q (q (q (w 0x3b6071805901da 0x36e62580db1031 0x56437581451071 0x2d429286c3083e) (w 0x102c67b8ba9002e 0x137c26d8607123e 0x13741658505077a 0xfbc1f2803d0ada)) (q (w 0x1f4127825505da 0x25040158308827b 0x566176866f0dea 0x31c4fa88d10a45) (w 0x96c12a8159027a 0xcc209ec50f0a0a 0xb9405e41599a02 0x234416080c704a2))) (q (q (w 0x29cc0cf41678a0a 0xb8405b4183802e 0x984021801f058e 0x137c03c81b9034e) (w 0x10e28284fd09b6 0x60e0ec887f0305 0x56400b81670086 0x105c28284df09b6)) (q (w 0xfbc1f2803d0ada 0x137c5d480b48087 0x2f20acc4dd0a1e 0x1ba41308159046e) (w 0x15b416580430182 0x3b409e83ef07ca 0x164071803d039e 0xac1d988388087)))) (q (q (q (w 0x175c29286f51282 0xef455d81ab085a 0x164282850109fa 0xa3c00b81830183) (w 0x136c09e8043018a 0xf407181cf09be 0x16407683ef082e 0x19c63c80bc8087)) (q (w 0x136c12682550d3a 0x1e4060406789be 0x137c01e80170406 0x36c4be82cb07de) (w 0x141402c80e300ce 0x3b402184dd09b6 0xb2c02180670176 0x2aea021c0e300b2))) (q (q (w 0x230202cc25704aa 0xe6439240678086 0x12e02587fc8177 0x2f638581d30e0d) (w 0x2f40f481d70e5d 0x137c0218932817b 0x31621986628183 0x12c06281610c21)) (q (w 0x75c45b404b8126 0xb1a025c0930096 0x180a062c14b15e2 0x10c06089230096) (w 0x171426d803d09be 0x10c49884dd0086 0x36e021840c8097 0x342b18a8513a5))))) (q (q (q (q (w 0x3e40628125023e 0x140427e83e9139e 0xa8c26f80350a0a 0x3342062c0670096) (w 0xec40b785b7181a 0x137c01a80c51552 0x12c021803d09ba 0x316021869900ce)) (q (w 0x20dc1b083f31479 0x248c2a8804d0a1a 0x12c30182d10d32 0x19c06d844d017a) (w 0x136c01e83bd0086 0x136c30880c509be 0x10c26f89330086 0x31626f89328097))) (q (q (w 0x36e0498551009d 0x10c26e85370815 0x38e02583eb07de 0x2bf2076c0430c1a) (w 0x153c11387730376 0x20e441b815706c2 0xfac049804f1062 0x12c1f784170a12)) (q (w 0x137426d83bd0086 0x4f607180ed0a1e 0x148410e81b71661 0x137c0ab80350ee6) (w 0xfac1f7804309ba 0x52e071850f0096 0x1a9c241843b17ed 0x24c436781610d22)))) (q (q (q (w 0x52c4508aa706c2 0x105c060850900ce 0xef4021804b07de 0x184409e80e301da) (w 0xfbc30e84db0086 0x10c49180430096 0xbcc16c4043807a 0x19e4a580028097)) (q (w 0xa060c5970005 0x143400140e38b36 0x4f6465800281db 0xa0a5c5870a1d) (w 0x165400141578b22 0x59e2c7800282b3 0xa0c1c5a90005 0x101400141898802))) (q (q (w 0x67e2c980028327 0xa0d5c2a30005 0xa9400141bb8b56 0x7662c385b4839f) (w 0xa0eeca710005 0x274400141e994c2 0x84656d80028407 0xa113ca8d0005)) (q (w 0x2244001425b9472 0xa9637f80028547 0xa153c9770005 0xd9400142bb94f6) (w 0xb662128002858f 0xa156c5870559 0x2bbc00140218042 0xcd65ea8002865f)))))) (q (q (q (q (q (w 0xa1a2ca450005 0x2ff400141918322 0xd966688002869f 0xa1b3cb970005) (w 0xafc0014391969a 0xe666268002857f 0xa1cdcc050005 0x2d44001439d921e)) (q (w 0xe8e57d80028743 0xa1d5c5870d31 0xf7400140f381e6 0xf164d380028777) (w 0xa1edc5a30005 0x2cc400143dd969e 0xf964db800287c7 0xa1f4c9d30005))) (q (q (w 0x255c00143eb9336 0xfce2c38bb087df 0xa107c20f0005 0x19d400143f59292) (w 0xade15b800287f7 0xa0cdc19b0005 0xd0c0014115822a 0xec61d880028687)) (q (w 0xa0d7c1af0005 0x2e40014195832a 0x5ce0b980028173 0xa1fecac10005) (w 0x191400143c18782 0x100e2b980028803 0xa202c4c70005 0xbd4001426784ce)))) (q (q (q (w 0xb5e16b800285eb 0xa204c5510005 0xd4001440d989e 0x1860308002806b) (w 0xa090c1210005 0x6dc00141eb83d6 0x72e0e58002836f 0xa0c3c587030d)) (q (w 0x2ed4137400381b6 0x864630840c81b7 0x1cac463885884df 0x321a207c82f0b62) (w 0x7b4011441587a2 0x107e1e38a208047 0x1f543eb863f0f95 0x10960ef87c68843))) (q (q (w 0x109e56c844f140d 0x1f4426684250ead 0x1f42212c73516de 0x1f1c0f3842b807a) (w 0x13345bd87d0885b 0x3112217c42d0eae 0xdc06481c500e2 0x1c414780c6806f)) (q (w 0x1c605081c5188a 0x1c40cb81bf0d01 0x124050803710f6 0xde562803f099a) (w 0xdc038cb470f8d 0x1d5c266842f0e22 0xde0e38425085a 0x542063c03d00e1))))) (q (q (q (q (w 0x6e2064c039162e 0x32402480a1051e 0xf401b81c7018e 0xdc2168756806f) (w 0x1f1c0f6842a806f 0x1f4201bc0370e6a 0x31c3e381ef09be 0x1dd201bc0370e22)) (q (w 0x1f440e680c789be 0x3263ab87c703ce 0x1520cbc0ef01c5 0xfc5b380f90282) (w 0x139426e807080ab 0x9e4502827680e3 0x1c4405088a5051e 0x1f1c5a387d103de))) (q (q (w 0x50a0a0c0c90092 0x2d20a1c14109be 0xd640ab87c51272 0x4e458885d70d96) (w 0xfc299854f06c2 0x141c0338b670faa 0x93449a88c10b7e 0x71c2b7825504b2)) (q (w 0x10c3e580370fba 0x9f402784db0f9e 0x1ea436080c90286 0x1c60a084df00e2) (w 0x1f5a078c0f11819 0xa3c0a18071052a 0x3c40cb40718286 0x118c23585b7001a)))) (q (q (q (w 0x68c283805f07fe 0xfc01c805516ce 0x1c403c80d1019a 0x71c0a080430286) (w 0x31a01bc0c9006e 0xdc39a87c703a6 0xfe1fb80c08073 0x1cd401c8b6f0fa1)) (q (w 0x5241654037806e 0x284201cc28f0086 0x11ac23389c700f6 0x1f1a02ac04303f6) (w 0x2b6443e86671156 0x1f5c02781490e6a 0x1542838b67116a 0x13743e580390f52))) (q (q (w 0x7ec01b84df0eea 0x13202ac8c10086 0x3b4038c7d5055e 0x141c5b385331622) (w 0x1f2c3ba8043006e 0x230401c87a909ba 0x136c3e7803d0fba 0x1ee02781fb09be)) (q (w 0xa2c11583f500e1 0x1ec49a89c7021e 0x1ea4360805504fa 0x1dd401b88c10072) (w 0x13c26e87cb09be 0xf43ee84db0f9e 0x1f3a01cc04f0b7e 0xbcc09f816109b6)))))))) (q (q (q (q (q (q (q (w 0x1f7202ac4df0eea 0xe43888055007a 0x1f5c26e87cb0f8e 0x37c4fe40558f8a) (w 0x230401c80550596 0x15604c8b108073 0xdc01e804d0fb9 0x1f3c26f804f05a2)) (q (w 0xaa038c03909b6 0xa5428b407b8b7e 0x31e29983ee8133 0xc1a064c34706a5) (w 0x31543ff40d183da 0xa02068c04501a2 0xa1450940df81ce 0x5d4006410f998e))) (q (q (w 0x79427a413f82e2 0x50642c872b177a 0x11d44fb814b0815 0x8ec0a541438a5e) (w 0x52613c827319ee 0x5220a1c6430285 0xb844b241498432 0x6fc0e083ff125a)) (q (w 0xffa0bac4df0092 0x137c02482e90b72 0x137c024823702ea 0x8fc625821682eb) (w 0x57c321814b0492 0x65e27284e313fa 0x5d40dcc5bf0e7d 0x86c5eb40bf817e)))) (q (q (q (w 0x2a454841758012 0x11bc16283208153 0x2fe09680be8383 0x27dc46e814303b1) (w 0x13940a4412d8a5e 0x1a4c2d285bc8287 0x20f4096888b1072 0x1ecc0418283040e)) (q (w 0x1c6c40f83c90292 0x138c41888330e7e 0x2cc05f851509ca 0x33da096c5bf09be) (w 0x9cc13c82450296 0x4b609683fe8293 0x7361de89f70fb1 0x25cc4fb88dd0381))) (q (q (w 0x20c2d288c68383 0x1ecc418871b103e 0x1abc4a685bf1072 0x111428a84e309ee) (w 0x7040a189bd039a 0x139409680bf08e6 0x318426f83ff0166 0x65c1d5408389be)) (q (w 0x20c13182970126 0xa244dd40838b7e 0x13c04982190602 0x20e2df8083002e) (w 0x7fa05fc41310ad 0x542096c3bd13fa 0x82c41f81f302da 0x24c24b849f093a))))) (q (q (q (q (w 0x24c40f8197012a 0xeac41888330056 0x137c04183ff0166 0x2562df84e309ca) (w 0x20c272821907e5 0x25400b408387fe 0x2c9415e40838106 0x14cc0ec4095956a)) (q (w 0x27144054143863a 0x58451f41518c16 0x251c4984197910a 0x5460a8829a839b) (w 0x7663e781970f89 0xaa0f2c48b17cd 0x2e4a0f7c0370b86 0x33428a41ff851e))) (q (q (w 0x230c186807d038e 0x1b4414288890c9e 0x159c12f8c2f10a6 0x258c3ff801704b2) (w 0x14241a385c30fa2 0x11b441983eb0642 0x60c2eb842310f6 0xd3c1cf854d10a2)) (q (w 0x43c00b40cd857e 0x1ffc0688c4905e2 0x1d942a687e90592 0x20cc1528519128a) (w 0x214c0848ac50642 0x334292852f0a66 0xafc1a7839f0fd2 0x4cc19b8134819b)))) (q (q (q (w 0x170c4074109870e 0x4ce1de89fc821f 0x81e189831106ad 0x41618983110209) (w 0x21e41e381e714e9 0x12dc26188130eba 0x85e188830f092e 0x7a2124c4e11019)) (q (w 0x14ec40e854d042e 0x26cc3fb831513e6 0x136c40988790d1a 0xff20f4c30f0622) (w 0x87457983210312 0x2e8c1b78377001a 0x20540c4c0ed0776 0x16ec40d824903d2))) (q (q (w 0x205c08787c9101e 0x1cec08587aa83d3 0xc4418787af06d6 0x247a10bc4e1101a) (w 0x203c10b82911a06 0x138c3bd81db03d2 0x204c08787c90fee 0x16ec40741e989b6)) (q (w 0x85c0f4881a842f 0x41424e8a4683d3 0x27541de88130a2a 0x207416489fd022a) (w 0x1f24297822707de 0x9260f48811021e 0x92412cc2171035 0x97e4fe82588493)))))) (q (q (q (q (q (w 0x9e6082849d1219 0x9e4409825b139d 0x97c1de82171036 0x11140f48811103a) (w 0x100412c42178492 0x85c124887b04b7 0xb2439d421784be 0x92608787c9089e)) (q (w 0x119212fc2d9058d 0xc3c40983c70046 0x85c40b87f70622 0x137c3bd42798e76) (w 0xebc40983b70507 0x27cc367869110f2 0xc4418780ed102a 0x205c08787c9062a))) (q (q (w 0xb2413c4289842e 0x203c144881d007a 0x7a408787c90812 0x2e0424b83d88513) (w 0xc4c18881830492 0x76c0f4880f1022 0x1fdc40684e50ef6 0x85c14484171026)) (q (w 0x924026881c8493 0x1394409877b03b6 0x203c144880d082e 0x85c0f488110fee) (w 0x1b22124c25905a2 0x29e08787c9014e 0x1dec19e81d70e2d 0x2dfc206807d0146)))) (q (q (q (w 0xc4410c80a7001a 0x7a440887f70626 0x1f2401882490fc2 0x13943bd40a3821e) (w 0x150436786a7040e 0x1f8418a8311045e 0x29e0f488110492 0x3419081cf054d)) (q (w 0x1ef45d1837506da 0x29c40a822f81da 0x206c01880a30f5e 0x43c3e4880f0b76) (w 0x8ac02540a3901a 0x1fdc01e8965103a 0x204c354860902c2 0x1ebc10b881710f2))) (q (q (w 0x81c352868f1986 0x9243f081e91022 0x1f24188830f0146 0x48c0e2404b821e) (w 0x1d74407827903e2 0x25442418625029a 0xc3c40988790d1a 0x9243f083130622)) (q (w 0x205c05181e91022 0x1f24025877b042e 0x12c3bd84df021e 0x254410382828097) (w 0x12c03e83af0d1a 0x2044188830f0146 0x29e12487e103d2 0xc4c23e849704b5))))) (q (q (q (q (w 0x29c4098105103a 0x1a344a881e91022 0x28c025807d075e 0x203a025c311061e) (w 0x6d2025c04b0b7e 0x2224318830d07c2 0x29e0e582a88147 0xb1c18f837b1745)) (q (w 0x3b426e8399014e 0x1c00480e1043a 0xe641f28404814f 0x100a070c0ed06ce) (w 0x137410780e10016 0x38605380ed173a 0x73c1e280df0351 0x150c006839707e2))) (q (q (w 0x2e8c5c1837b05a6 0x30340f2867e81bf 0x6a40fc8c5a820b 0x14cc2db410f834e) (w 0x30408782a516ce 0x17403480f5020a 0x37c005899f1746 0x137c26e803d006a)) (q (w 0x38405382a301da 0x3b41ca8c3a80bb 0x1a402a836680d3 0xdec0058399080e) (w 0xe84190832d0692 0x15602e80ed072a 0x295a034c1a90069 0x1741ca83a109ba)))) (q (q (q (w 0x1560768055063a 0xd12053c32d0bcd 0x38607682c70ba2 0xc6c0708c350421) (w 0x17407680a714f2 0x29e202ec2bb007a 0x3b402e831f09ba 0x1742a1832e80bb)) (q (w 0x102410f405580aa 0xb2407e405d8496 0x93c01a810f09fe 0x77450284df043e) (w 0x2c032805b080e 0x92a003c2c7000e 0xd202dc4090432 0xc841d2806596ce))) (q (q (w 0x9445888533014f 0x16c02184df04a6 0xb8416e8b0d00aa 0xe6420381dd06ce) (w 0x1c02d84dd06fe 0x137c053405b80aa 0x68426c40a78086 0x1a603480e189fe)) (q (w 0x1a2073c4df01ce 0xc6c073828101ca 0x94c12889ad014e 0x241e2805d04e2) (w 0x1c1bf84df00b6 0xb2a003c05509ba 0x9d41b3405b839e 0x95c2ba827680bb))))))) (q (q (q (q (q (q (w 0x137c07b80e10d02 0x132c19084fb09ba 0x3ac0e7821f0596 0xba4140805d0012) (w 0xe62e1803880bb 0x51201ac4df0069 0x1bf43038535159e 0x9b4324864d12a2)) (q (w 0xd2c09c80cf01b6 0x5c05a85330a3a 0xe410c83350592 0xd45b38355082e) (w 0x2f841098007059a 0x67c07880090016 0x10c1528497080e 0x137c00184ff09ba))) (q (q (w 0x136c02a819b0b3e 0x26b434080ae8073 0x1c5b3805d00b6 0x73c5f0821f006a) (w 0x2c1e280e501d6 0x137426f84db0012 0x13ec15280390502 0x94457980a680b7)) (q (w 0x136c1748677000e 0x2d9c3414007836e 0x19202ecaf317c2 0xbc09e406989be) (w 0x301c29983390a3a 0x137c26d805d00d2 0xde41b3800709ba 0xe40ee828109ba)))) (q (q (q (w 0x16c26d8055054a 0x1c61b8064800f 0x1e26f80390502 0x23cc3e8834d0ead) (w 0x10e4506402f8b86 0x24a401787c50eae 0xc24333887d0b86 0x24c0a8832505f2)) (q (w 0x20242dd8092805f 0xcec029832a8073 0x14450480d70036 0xf1c04881e10b42) (w 0x954508401b8096 0x14e17e819080a3 0x9cc03e827d0331 0x98c01682450da6))) (q (q (w 0x244c0d8405b8432 0x210426f878080bb 0x1ff43a08a9b03a6 0x1c540e8877880cb) (w 0xda034c0bd0e72 0x23a42ee40a78b86 0x2f60ef86de816b 0x12c04780890be9)) (q (w 0x3b416f86ae8113 0x15341f586170a12 0xafc1a782f5092e 0x22bc43785bf0c3a) (w 0xbb423b883905e6 0x21bc0b6804c811f 0x644129834f0eaa 0x170c30e87d707f6))))) (q (q (q (q (w 0x1fbc17688390b7e 0x13e43a5808f019f 0x9d2047c4e910a6 0xf741fd820302de) (w 0x25fc63240d7824a 0x127420087dc81b7 0xa4c1b080ab092e 0x2fda055c04f0b86)) (q (w 0xa4c21a84210266 0x1394055804f0b86 0x8ca055c3ff1182 0x38627184e501da) (w 0x160a055c3ff0156 0x39e1488b7704a6 0x3ae02784df1289 0x13c26f80ab1289))) (q (q (w 0x17ac4a180ea8157 0xca2055c04f0156 0x2ae055804f09ca 0x2ae05584e3122d) (w 0x3942a38ad1005d 0x4f4006823b087a 0x6ec190828105b6 0xdbc243848f0926)) (q (w 0x3b419780211202 0xde40d34021873a 0x7c40b589ad00d6 0x8e403a84e7014a) (w 0xbf41f1402f8092 0x2454272812c80d7 0x23d42f184f308e2 0x2c84334866f0dfa)))) (q (q (q (w 0x11dc179858b14fe 0x13a419381eb093a 0x13cc096847080eb 0x8c18440a589d2) (w 0x1ae444484e90166 0xef44fe87ee81cb 0x11f421d8bf7083e 0x24c427287e306c2)) (q (w 0xbcc3f687a5009a 0x8c24e809301ca 0x242c4a684e90166 0x22ac06740e58d5e) (w 0xb446818237002e 0x644167830d04fa 0x2224072830905da 0x13a405980230d72))) (q (q (w 0x1cfc22b8318819f 0x13a44c288350c72 0x1d402640e58096 0xcfc15c85d901ca) (w 0x1d2c1e6812d09ca 0x13cc50b83bd13fa 0x2cc01180cf09ea 0xe6a011c49d09d2)) (q (w 0xe4437582ed029a 0x36404940758356 0x33e26d862f09b6 0x18c435783710391) (w 0x19ec2f98693129a 0x1ca404d81530792 0x13843f9878d0ede 0x136c27184890126)))))) (q (q (q (q (q (w 0x171404985bb019e 0xb243e5409b89c2 0xe2a072c631149a 0x13dc27a84450032) (w 0xb2414e85a681e3 0xbdc2f080130562 0x6433c81410dce 0x171c222844709d6)) (q (w 0xf4c1e78799104a 0x11b207ac04b0e32 0x20bc24b80190b9e 0xef407a8bc309e6) (w 0xe2a078c75f01e2 0x1f6427a8497031e 0x39435c870301e2 0x11dc1f387e3177e))) (q (q (w 0x138c244809309c2 0x39604d80cf09b6 0x10642578a4f0c1d 0x63c21a83ad01e3) (w 0x1f6427b84f5092e 0x136c271848909c2 0x1a4c5a140f58d26 0x63c078869f020b)) (q (w 0x138c24484e1092e 0x33c04d80e509b6 0xa44558410f8126 0xac42df85a68247) (w 0x50417b80130bc2 0x1c8433c86e70246 0xefc389870b0e1a 0x111c1de8c470792)))) (q (q (q (w 0x43c27984f50896 0x24c270870301ea 0x136c02484e30912 0x39404d85c7019e) (w 0xb2403640138096 0x3d60a98bcf149a 0x311c1e487130e16 0x5741a084f6821f)) (q (w 0x1d9c3ac87530366 0x814257860f0956 0x138408784f501e2 0x136c27184890126) (w 0x18c4072809b019e 0x63a009c04b0026 0x122404984f5092e 0x26c06784db09c6))) (q (q (w 0x48c4cb40f18026 0x138400980f1077a 0x4e06784db0092 0x1c4c38580f50e11) (w 0x2f3c16487c4819f 0x24a2078c0811542 0x39407884e30592 0x4c35c8631019e)) (q (w 0x24c26d84890136 0xd72078c4e109c6 0x3c41c480811542 0x4c35c8631019e) (w 0x138423b809b01ca 0x136c27184890126 0x1de03b89268027 0x53416b84a905cd))))) (q (q (q (q (w 0x5fc3b587ef0f12 0x5c0b8817b100a 0x136c429409b8bb6 0x26c4968458819f) (w 0x2ba04dc0ef01d2 0x5c4b2891f051e 0x2c004822b0952 0x15041b485e081cb)) (q (w 0x39454e86d10e06 0x218c43782f309c2 0x1424076859f0306 0xeec40280e30c3a) (w 0x64c3f7809b039e 0x3960d685db08b2 0x176c074c13d0dd5 0x2e04d800b0012))) (q (q (w 0x2c07284e30f11 0x1e240ed80ce8017 0x2e00584e3100a 0x2c8204dc2190819) (w 0xedc58f40cf91f2 0x3be0258a8681cb 0x22ca078c04b0ce5 0x12c2fa40f58096)) (q (w 0x48e0258b5c821f 0x339a099c04b0c81 0x12c4d741398096 0x516025838c8283) (w 0x892043c04b010d 0x12c20a41538096 0x5be02583c282d7 0x4220b8c04b06f9)))) (q (q (q (w 0x158c049404b8096 0x5ee0ea84268213 0xab2070c08301c1 0x28943eb418f843a) (w 0x170c492829311e6 0x27f44914193809e 0x20bc1de83c710de 0x18c430d8152833f)) (q (w 0x288c35c815d1112 0x42c0cf889502a7 0x1e9c430874f0aca 0x202c0ed82d10126) (w 0x1ae461f886e833f 0x20bc10c80a3033a 0x28e41f810b1016 0x16841de89fd10dd))) (q (q (w 0x1fd4051801702f6 0x1d3c2b2819f0216 0x20fc47982c90a62 0x138441784e30f1e) (w 0x28e49184db10b2 0x5ee2d880d31415 0x14c12780d707c5 0x6b40e982f90e9e)) (q (w 0x1f40ca40d79016 0x5043284195935a 0x21f44f081030332 0x309c333874f0f9a) (w 0xc244ec85c70592 0x202c15c87a71246 0x97412a86eb029a 0x40e17680170356))))))))) (q (q (q (q (q (q (q (q (w 0xc441780971331 0x8ac00b880b035e 0x248c0c88253049a 0x1ac4af41418206) (w 0x20bc395803109ba 0x4ec03e809100fe 0x99c0a082030426 0x8ac49182c9049a)) (q (w 0x6ac00b81030322 0x24b203fc1ad1016 0xbb40a689d90202 0x6ac11b82e507d2) (w 0x80a03fc07f1016 0x5f40bc81bf04ea 0x80c1f683b08207 0x1baa09dc07f0f1e))) (q (q (w 0x49c094800d02fa 0x1fc3c7813b0356 0x79c26f885880ff 0x1e3c1d8816d0ee2) (w 0x1fe405807f01ae 0x10a4039889b04c1 0x1ce11c8047051e 0x184417981610665)) (q (w 0x248c49885bb1266 0x184206bc09d116e 0x180c4988933062e 0x98c016861d1246) (w 0x141c24b80d70162 0x136c01e8417185a 0x24c26e804309be 0xb3c0fc80290a42)))) (q (q (q (w 0x9401382ad006a 0xa4451d40d78012 0x7e406b80990162 0x137402184df059e) (w 0x9c1568035003a 0x211a00ec009004a 0x21bc3f787890176 0x1b44444828c8133)) (q (w 0x90c38e40bb98ca 0x1fd206bc7410f02 0x1c2a05dc0bb009a 0xf2c43e87131172) (w 0x9f418686710cce 0x35c05d822b04e6 0x9b4131802d0132 0x141c0e381fb0162))) (q (q (w 0xb24299841716ce 0x149400e852f0baa 0x10c26f85090a42 0x24c01e84db09ba) (w 0xab401a802900fa 0x760048025004e 0x1e40fd826901f9 0xa400e85228163)) (q (w 0xab426d8055004e 0x760048025004e 0x153c14280910d95 0x2dfc433801706c2) (w 0x248c2dd861d00aa 0x24c26d803d0756 0xe410e801d082e 0x24cc26d86111262))))) (q (q (q (q (w 0x16ec088402589be 0xe12013c09309be 0x166402a805d16fe 0x136c01383ab0b76) (w 0x58410e801d0126 0x15541758728804f 0x16ec07381f9002e 0x9c092818f006a)) (q (w 0x2417980c502c2 0x9400e80930086 0x24c401e80391246 0xb24012c4db0c22) (w 0x2d2c48a809e804f 0x32e436884ba8053 0x25ac445854f01ae 0x24c4de826d0132))) (q (q (w 0x3f202ec0170122 0x2c403c803b00a2 0xa2004c00903f6 0x26f40c28bb500ba) (w 0x45420b800900d2 0x10c01e82b900aa 0x9c26f80b709ba 0x9404985bf006a)) (q (w 0x745bf801709b6 0x1544014009843a 0x18a44d98a9f0b7e 0x27f401688050ab2) (w 0x1ff439c81610216 0x202c3ef87f90ef2 0x24c01280270012 0x10c26f84db007a)))) (q (q (q (w 0x32c034400989ba 0xd400f812500a6 0x16fc02682030172 0x24168804309be) (w 0x1fec01e880b043a 0x82a00ec4db0ffa 0x8ac0a681551906 0x20e414280970332)) (q (w 0x207c418809113fa 0x16fc48d83ab0056 0x137402184df09b6 0x662012c01d0012) (w 0x93411482551152 0x16fc48d802b103e 0x9e10e814904fa 0x137426f8025002e))) (q (q (w 0x26ea012c01d0012 0x94004821d0172 0x25ac026877e8053 0x2ed44de8069041a) (w 0x93406582cf13ee 0x4941158029002e 0xd40298101003e 0x9403f82030172)) (q (w 0x136c01e821d003a 0xb4426e804309be 0x167c01f40098012 0x7e008804a803b) (w 0x47407b80150641 0x23642dc85ec802b 0x5c2012c219183a 0x13d424081b10702)))))) (q (q (q (q (q (w 0x21f424f815509e6 0x19bc47a86671216 0x115c22d81448053 0x1b8c61f84f51482) (w 0xf1c142888b0d72 0xfe0768b108077 0x12e08b806f075d 0x285a028c08d0245)) (q (w 0x1d0c2b2873f0b82 0x94132874a80bb 0x175c2928a5f025a 0x285c02e87430aca) (w 0x139439c8045088a 0x1cfc022858b0e5e 0x159402e8a53092e 0x1cba037c7370e86))) (q (q (w 0x294c24b858b0156 0x1cdc3a1856500ba 0x642037c73f00de 0x17b41b1808d84a6) (w 0x114037809985fe 0x1d0c2b2805d0372 0x14cc497406f8e82 0x175c529806f013f)) (q (w 0x285c222856500ba 0x53c026405d8e86 0x1d0439f872f00df 0x2a4a058c05d0e86) (w 0x8c197874b06b6 0x285c39c843514fe 0x1d0c3a0849d0e7e 0x139439e81b900ba)))) (q (q (q (w 0x2de05880ab0162 0x6e40d581030dd5 0x1d0c05b87a50162 0x2c602280b10156) (w 0x21f40da80510361 0x33c09c83090cce 0x1cc43a28439025a 0x1cf439f87430896)) (q (w 0x138c022872f09c2 0x1ce41798a170162 0x2be2028c73700ba 0x1bac0a68177110e) (w 0x1d0c39f8439025a 0x11439784e100ba 0x6ac50b80b109c6 0x1cfc26a80510372))) (q (q (w 0x24c49b804e80a3 0x276c084858880bb 0xce448840b18126 0x6c4105814d016f) (w 0x214045887d0052 0x1e6c455896b0cce 0xa1448d8831106a 0x24c17f805d002e)) (q (w 0x20c27380310ff6 0x2141354029809e 0x13d41e681710462 0x199c337889311ea) (w 0x1e6c01481071156 0x5c142891b106a 0x1fec04982ff00ba 0x1e441d380190e96))))) (q (q (q (q (w 0x139c02780310162 0x113c2228a170106 0x15ac4b4402980a2 0x1ef401484970be2) (w 0x139c01880b10296 0x24c17f804f0106 0xa650b8051089e 0x24c0278109016d)) (q (w 0xa60148564810b 0x21f4311812f0361 0xbec18486670cd2 0x1bac0a6810910be) (w 0x139c48d803100ee 0x1fec0498a170106 0x20c424e85d9009e 0xa60148051089e))) (q (q (w 0x2ffa045c1811189 0xec29c83b30296 0x4b4013821d002e 0x138c270881f0ff6) (w 0x22c0068b030e96 0xa417f84a70542 0x13c0498565142e 0x3201dc051089e)) (q (w 0x1dc375817f0302 0x222c13e81868163 0x13d45c886b90e96 0x9c00b812d0286) (w 0x138c270881f0ff6 0xa401d85d90162 0x13c0498a17088a 0x1d2a05bc051089e)))) (q (q (q (w 0x8ac12680971a06 0x5c05b816905c6 0x138440f87fb004e 0x176405884e30efe) (w 0x13c04980290076 0x318450b8051089e 0x138c288402980f6 0x25e0c180988077)) (q (w 0x19a418440b78126 0x1ac42f82fb0686 0x1fec01584e70062 0x13c0d586eb029a) (w 0x285c05b85650126 0x40c028844f1062 0x24c02781ab0dd6 0x173205cc051089e))) (q (q (w 0xd9442f81690b3e 0x159405c849102ee 0x6ac3fd86eb016e 0x113c015804f0126) (w 0x2de0148051142e 0x125c2008b2110b1 0x10c443e8aa30cce 0x2104085888502c2)) (q (w 0x280400b40b98fd2 0x10c40768bc7004a 0x142424b80b71066 0x285c20081830336) (w 0x1fa442080bb8052 0x2e43c184e51046 0x14401488330ffe 0x290a062c0b7142e))))))) (q (q (q (q (q (q (w 0x21043b2897b1102 0x1e42065c85905e6 0x33e1ad8caf065e 0x3c00b81f30661) (w 0x27f408780890fb2 0x58c1de807d01ea 0xea41d78add02ca 0x242c067847d0906)) (q (w 0x32c5908667129a 0x213c3cf84350862 0x1fa4420844908a2 0x2e43c184e51046) (w 0x14401488330ffe 0x2dc0628859142e 0x3e05b8833128a 0x22617f8503069d))) (q (q (w 0x2fc40df821d0405 0x2104419804d0173 0x22442c86eb05a2 0x285c014800f0356) (w 0x2dc4198945016e 0x100404f83ee801f 0x27e03e80ac8113 0x199c43e81b515b2)) (q (w 0x22405180ad9642 0xa450b84450ffe 0x1e0c08584e11046 0x20cc028800f09c6) (w 0x2f043e880b70fd2 0x19644ec40c5816e 0x1ffc375814d02ee 0x28c27187830356)))) (q (q (q (w 0x1e0c0858097128a 0x2dc419805109c6 0x285c0078029018a 0x26b40398350801f) (w 0x1461378bd90432 0x242c208825d07e1 0x57c4298ae30cce 0x2752039c01701da)) (q (w 0x4cc142874b044e 0x14400b8073178e 0x2ec42c80cf05e6 0x71c419879f0862) (w 0x1e43ff82b90fd2 0x111442080d10a2a 0x13944118a170052 0x2de05b800f0a22))) (q (q (w 0x2dc05dc0ab0a21 0x5b437540b7801e 0x6ac28880d1018b 0x3c01480b70176) (w 0x12c2007c00f0076 0x3c43558b21017a 0x1a8443e83830cce 0xa60858197110a)) (q (w 0x16c43e80ff002d 0x1c0418488370cce 0x129404989fd1072 0x4243fd876105f6) (w 0x16e03b86eb029a 0x20c440f877f107e 0x137c01e80430126 0x241d584db09ba))))) (q (q (q (q (w 0x1ec1ff85bf001e 0x199c06d8904816f 0x8ac17683090c1a 0xd43fd805307c6) (w 0xc40f80090a12 0x13c41e80931062 0x3c05b84dd09b6 0x15414f819680a7)) (q (w 0x8f405b867d0862 0x212c26e882d09be 0x13205dc00f09b6 0x212c01e887509be) (w 0x2ec16884db08a6 0x14c229823d0216 0xd2029c00f09be 0x24c05dc00900d6))) (q (q (w 0x1a8402640bd809e 0x15421a843102f6 0x2f426f803d076e 0x3c05b849709b6) (w 0x158402588628197 0x5ec4a8868f009a 0x10d421886290c5a 0xedc4fe8055036a)) (q (w 0x2f426f803d0086 0x32c28381fb09b6 0x3c01a8043088a 0x10c4014404b816e) (w 0x12c41287e30ff2 0x112422884dd09d2 0x2dc02980bd0216 0x10cc0da4029801e)))) (q (q (q (w 0x20843f387fd076e 0x137401e8029109a 0x2dc26d80bd0216 0xd840ec4029801e) (w 0x1542e184310526 0xf5c48b84db017a 0x136c05e810b0052 0x1c2a014c00f016e)) (q (w 0x141c4ba81fb045a 0x245459083c10cda 0x10c4fe80550f12 0x1de401a84dd0efa) (w 0x136c01e84df0f1e 0x111401484df0eee 0xa600780b700a6 0x137c01e804d11e5))) (q (q (w 0x14e05d82d1017a 0xa405d84db122e 0x1cfa014c0b7001e 0x1cd2065c0290226) (w 0x1cfc2e184390096 0x137c39784db0e82 0x3c26e80290e7a 0xa43a080530196)) (q (w 0xa605b800f09b6 0x10c402a83b7071d 0x62c03287df09b6 0x125c01584dd09be) (w 0x111402181c70a0e 0x2dc00784db0262 0xac053802903a6 0x71c28383f90052)))))) (q (q (q (q (q (w 0x137c22280430052 0x2ec053404b801e 0xa401580b70096 0xe3c39b404b801e) (w 0xdc05d8055076e 0x2dc2e184310872 0x71c28384970056 0x1d0422280430052)) (q (w 0x1cf426f872f09b6 0x3e00784dd0096 0x5ba014c1530979 0x199c3578b690c02) (w 0x2b64472887d04fe 0x12e179810b0122 0x3b41a2831d058d 0x1722029c4e309ca))) (q (q (w 0x258c28e80170a12 0x32e17689d8816f 0xd3411f82e30415 0x136c4198093001e) (w 0x292c13d40cf8b7e 0x642978085112e 0xd7a00cc03d0126 0x20e43b08017093e)) (q (w 0xc400c808500ba 0x3c41884e7074e 0x20cc167804f035a 0x6604982ff007a) (w 0x9c00b801b0219 0x207c41c8927078e 0x13840458b03094e 0xf441982ff0032)))) (q (q (q (w 0x24c02781ad001e 0x6e16785bf0f36 0x207c021800900b5 0x13c0d682cf09ce) (w 0x16e418883f0126 0x42402ec34d0ec1 0xc441980770dd6 0x13c167800f09ba)) (q (w 0x20e203bc83f0126 0x33c161814b012a 0x2c44198027002e 0x1dc40f805b09b6) (w 0x13c049801b107e 0xb3c00785bf0e4e 0xaac1d1401b835a 0x24c0d582cf0306))) (q (q (w 0x6403b4027809e 0x6605e81ad09ce 0x9c0bb805d00fd 0xec405e88330032) (w 0x3c02780930ff6 0xad40ad40198036 0x9f403e820904ee 0xc2418681b505da)) (q (w 0x23640d688890c62 0x3340b080ca804f 0x13cc42087e901da 0x125c0cd80270d72) (w 0xb3c00781830802 0x16e018822e804f 0x27f4437816b0619 0x199c1de849916d2))))) (q (q (q (q (w 0x1fd443e8a230b16 0x1e9c430803301a6 0x6b4167800f0046 0x7c09a40338216) (w 0x18644fe81b50e1e 0x5741de887d0dfa 0xa433386690cd6 0x21341798b2113b2)) (q (w 0xcc3ce88430fce 0xb3c02d810b001e 0x1fa454c8858803f 0x139c013801f1082) (w 0x6408581ad064e 0x10ec0bd401f8036 0x132013c1ad0a8a 0x1f9a014c1ad163e))) (q (q (w 0x21f433380291642 0x2012014c10b036a 0x200c01687df153e 0x26cc01380290ffa) (w 0x105c1db81b50c52 0xf426e8055022a 0x42c00d82cf003e 0x13cc420401f8032)) (q (w 0x25c03f897b009a 0x5344f0887d0d5e 0x139c018806b0dd6 0xb3c00c81ad001e) (w 0x6c00f81ab05a2 0x7e00d801f0176 0xa1c16080c90111 0xb3c2008485125e)))) (q (q (q (w 0x1e8442d804a804f 0xa608585a10fde 0x143f18795010d 0x18c430d8b21036a) (w 0x12f451186b91112 0x2dfa002c34d0216 0x5c00582190566 0x13844cb8029078e)) (q (w 0x3bc00881348017 0x57443e86190246 0x2764333866b0272 0xbcc59083d1145a) (w 0x1e643f188290386 0xef44fe800b104a 0xb3c0078189000a 0x11dc00c810b0036))) (q (q (w 0x1fa2002c0a309c2 0x42c0028823015a 0x28c26d84e10032 0x6c01384db064e) (w 0x174435b4005803e 0x6041b2800d02e6 0x6ac375817f0922 0x6c167801f000a)) (q (w 0x2e0d6806e800b 0xb2a008c0710069 0x125c2004005800a 0x9cc09e83b88033) (w 0x8200dc2370c76 0x123c1fe82811876 0x136c0768ba306de 0x14041891a803f)))))))) (q (q (q (q (q (w 0x14240c680168043 0x25fc3db8029953e 0x13417983090cce 0x1df43bc877f1252) (w 0xf408a87890f1e 0x30cc64e878109ce 0xc61678021000a 0x3b40118097107d)) (q (w 0x24c41880031066 0x23a001c2cf009e 0x82448f80171156 0xc2418682ed04fa) (w 0x125c27986b91112 0x3c0c1840111b2 0xb0c4374033859e 0x167c04786328097))) (q (q (w 0xfdc21d80c1083e 0x5c025849d1702 0xcbc0c6815f06b6 0x84167800f01da) (w 0xc8c4bf80b680b7 0xef425e8a210d5e 0xb3c007852f13fa 0x12c04f894e80bb)) (q (w 0x16c43fa805d10de 0x16c011807f10d2 0x84001800f0066 0x12e01884df064e) (w 0x954185891f002d 0x3b43f480cd0606 0x18446c84970132 0x16e16781830802)))) (q (q (q (w 0x7623e801d0bc1 0xc7c2928c9314f1 0x14e07682c700a6 0xb5406f82990445) (w 0x1534033822b0482 0x25ec029859f0bbe 0x242c37e8975003a 0x199c334866d1132)) (q (w 0x214c17982850612 0x57c1ad87e9002e 0x3b41978409031a 0x2da029c4df10b2) (w 0x25344bf83a90646 0x1761b08b210cce 0x6ac04686c505c9 0x190c1de805d0fd2))) (q (q (w 0x176167852f13fa 0x199c4bf8029154d 0xa63f482f30612 0xb440d580b90dd5) (w 0x214402e88530052 0x12c02d885900a6 0x137c19382cf0042 0xad441440298062)) (q (w 0xbb413e8209123e 0x1ae44448309061a 0x100446c849709e6 0x208c167800f0306) (w 0x1f8c179801c8097 0x1d448586fd06b6 0x1abc35880ed065e 0x69441780a50046))))) (q (q (w 0xc01488230096 0x137c19382cf0042 0x149408640298062 0x3c0708017007e) (w 0xa601482ca807f 0x247c42382c3002d 0xc34176827d0412 0x13cc35c88890612)) (w 0x60c20088d9092e 0x14e42082cf001e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2312459641489936854962546992660494),(1,1008926173499899990),(2,83565031448601),(3,1135031366012608626),(4,15100993671),(5,4612122917624860639263),(7,1245273),(8,123707272871990),(9,986390583445758096),(10,40047293748989299493529522600487837832),(11,1425454),(12,139104931954781),(13,842269348726882418),(14,7708172372203741251956102604079164),(15,9187537015028057358450),(16,83570601492505),(17,70728912640402654904459355),(18,139104596975791),(19,1139531114530144370),(20,8043708241229593706521),(21,704545),(22,12281446446),(23,70730425570698807601209483),(24,8043708244532222230553),(25,5131902761721638506343179007565856),(26,15100772466),(27,12214255649),(28,16644522048),(29,123160000397345),(30,2072801),(31,39049764168440644250829383017383338016),(33,1843409),(34,123155503128600),(35,132502896500875),(36,15033811097),(37,5132004289127904370716010334396448),(38,5829734127279257632800),(39,1491030),(40,623989486398026626667029602400),(41,42041379166246353547754689854964244512),(42,129207717544050),(44,8117522252870723018904),(45,626465367768009096608858652768),(48,139104932872306),(50,119856968712225),(52,86871620321313),(53,842273746169413746),(54,7600878292668978028559),(57,1526541427042749093415236537009780537274243926057846054972),(61,942113),(68,1139547609621004402),(70,1067456478330675314),(73,1523798),(75,139104932552818),(76,139104597008498),(77,824254949747744882),(81,16913227900),(83,12214525985),(84,96218677239943),(85,12215115865),(89,15033884736),(90,1589839395724034140),(95,9298276029017134923869),(97,14026924169),(98,102816283877533),(99,1139547609419554930),(104,123155772538913),(106,113812004331655),(108,1121519462786007127),(110,37783101309056312618377276),(112,15772016799),(113,134154512908402),(114,453123836667975379298577285151),(116,842257801975742578),(117,12215115872),(118,15772442738),(121,1099002566376079474),(125,7859263322892843270280),(130,1069686582993754852333218693134),(138,136905372737650),(141,102816082436235),(144,102811988402209),(153,2312459633631955943477452344778786),(155,932341339932188806),(159,120407060603014),(163,16980222109),(167,37782510941182860168790047),(168,138550948626493),(171,134705409581170),(172,124808731189362),(175,136905372745934),(179,134705409843314),(186,132502896500871),(193,139104933027954),(196,1121525514529857650),(197,927828394858102817),(198,124258639863983),(201,623994323982922532391624507424),(202,343040851153007284769104020429046248898586),(206,136905372426415),(213,102816619585650),(220,10201489432),(221,136905641074802),(224,75264524610579821497811088),(230,777501306705948911337808035866),(231,100617327632498),(241,123155772473377),(245,9298280538107340922913),(247,1490977),(250,29319808824921777947009053),(254,1008919578779279507),(255,1062952328141971601),(257,842273746773524594),(266,8265123216612333330575),(272,279806791223248854758038175773),(275,1121528812863660146),(282,66498926925102680015872140),(291,1116993323036393606),(303,1099002568523849842),(320,124258908258418),(329,15704965226),(343,2312459641490674747247342876098591),(347,1121528810581401714),(354,136905372573872),(358,842266599142613106),(369,120409073991837),(375,132506721837198),(380,10604478497),(384,102816082550923),(386,113811198918791),(402,10604478528),(403,1835072),(404,113261912186958),(407,15772237938),(422,563003285641371677),(441,111225787599529899735916561),(452,85767947010076),(457,74055451198996003905839258),(469,2031731),(472,102816619380850),(475,100610615795727),(480,8855450586803382140958),(482,124255217016946),(490,986391134678147211),(493,6936818041062914310258),(495,13892272158),(499,6040436766),(509,846779546565034098),(510,1121520566325100658),(511,1491059),(512,139104932823154),(516,1017933375104016498),(519,6774948800129883323955737816694798),(526,309519165923789306371334471709),(539,12483739706),(542,129207784415407),(566,136903761952921),(598,1008908581313396769),(602,874060931337305936670510252112),(606,12986944724889504055321),(618,100065759387672),(648,123155906756641),(649,123155906691105),(650,123155504037921),(655,1085496717443973295),(696,139104395591837),(698,927828394523099279),(709,29319845736439718850330655),(738,16644685902),(741,95665095450673),(756,139104395444254),(769,16644177936),(776,16644784218),(791,16644833376),(792,3547423),(801,16712081597),(809,788210208870621318),(811,1414228693312036890),(885,12550815898),(891,111225787599529898595065903),(894,3416445),(990,136904365957321),(1004,1080987069696835665),(1086,3383583),(1092,3547457),(1098,12986944725439260139551),(1100,3383611),(1106,716158662683549838),(1119,16644489303),(1120,2031798),(1132,16980541611),(1134,1008923428546789520),(1145,16912924796),(1150,29319698112943135964528654),(1157,3383643),(1163,14631223386),(1167,100617126535338),(1169,16913465468),(1172,12215107614),(1174,100617260753046),(1176,16644522042),(1177,16644292638),(1186,123157516910679),(1190,3383631),(1210,3481969),(1213,1135030266030686301),(1215,3383659),(1220,132506990485670),(1230,132505379938511),(1233,72846488503903778604712080),(1238,12685009038),(1248,11806758476523107786784),(1249,13577366650333239574576),(1258,136905372631185),(1267,309504657042854804172140847118),(1278,16712081616),(1287,114852565058373786924490781),(1288,62871522110311706454532236),(1304,534854175943384603354314457224),(1327,136905574195416),(1329,102816082436238),(1337,86871888822305),(1345,846779546229530781),(1362,1914073277308387342),(1363,109412398870107956041179215),(1365,792729753094414482),(1378,139103053611165),(1383,14020088509751939129436),(1386,8855364983771751915550),(1393,1441214007528095791),(1394,37783211944482009621430304),(1410,16174940361),(1413,121510733349021),(1414,103366643802266),(1418,96768768483463),(1424,1441220604597854240),(1435,139104060407965),(1459,123709890822301),(1462,10551893412126692392977),(1471,11745411214),(1472,29319845736440270149992480),(1482,8265082710607321956496),(1484,309519165923712737481087778833),(1489,15772434634),(1512,103366643810479),(1513,824256600088977543),(1515,1085463728605094034),(1516,96217938935951),(1523,121510666330258),(1525,139103993348271),(1531,12322906976431257542726),(1547,96768768655499),(1550,15906234534),(1555,136905372827824),(1561,129203220398110),(1567,12987016787981637378080),(1612,8080516174183870578843),(1614,86869069873182),(1642,15906300079),(1665,136905372336299)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2087696 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9f43f3808d184d 0x1ae4444830d1642 0x27f432183bd097a 0xe4208003059e) (w 0xe243f381ab1505 0xc2417682fb05e6 0x211c61f86b91112 0x3c029884d0006)) (q (w 0x245c26f884107ce 0x1401880290ffa 0x340c17140038042 0xc34590827d0eee) (w 0xd3435c83891112 0x3c4fe83bd097a 0x1dfc26d878308ee 0xa6271878f059e))) (q (q (w 0xe243bb8cd503fd 0xbec179870b002e 0x25d418483730dee 0x12f435c86b31112) (w 0x1e3c0148ad50f12 0x136c3c18477004e 0x24a4271877f193a 0x1400184e30ef2)) (q (w 0xcc02540038042 0x1bf400e40298166 0x172c3c4401d9216 0xc3413e85e9123e) (w 0x125c27986b91112 0x1e3c0c1840111b2 0x1e0c167800f0046 0xf7c26e89291866)))) (q (q (q (w 0xc27287790042 0x1603d8003800a 0xb440180010fbd 0xac0e9810b076e) (w 0x16450840218572 0x1e4283846708c2 0x1ac01083c08063 0xc416580550012)) (q (w 0x10c26e818b13fa 0x71c2888a7300d2 0xb3c002800300ca 0x89c21182348043) (w 0xce03c89d50c86 0x76333801d0cd1 0x226423c86570501 0x1cc333801d07ee))) (q (q (w 0x12b400b82f315c6 0xcbc204818d06b6 0x216403c80b301da 0xcc429806500b6) (w 0x71c28a80d109ca 0x31200ec4df059e 0xa14099404b8356 0x12b402882f3002e)) (q (w 0x214c00e88510096 0x1e7c02d88590066 0x71c15c80b303da 0x34428a84e5059e) (w 0x84053800309be 0x16001802b000a 0xc00284db0075 0x38a002c1b90007))))) (q (q (q (q (w 0x6ec113841b0582 0xb2c1da899d0a42 0x139c167852f13fa 0xa43a7401d800a) (w 0x3b416580230043 0x1d0c00e84e502be 0x140018741008a 0x162c39b401d859e)) (q (w 0x60c20084970132 0x1d0402287430e7e 0x8e16780050006 0x1cfc011800b0e9d) (w 0xc3a080450e86 0x1cda005c0030e5e 0xc24204874f05e6 0x1ce401f80ed0052))) (q (q (w 0x222400283c70e82 0x139439e8c3f0d72 0x743a480450016 0x8e00780030e86) (w 0x2e0439a849d0041 0xd845fb843b0b86 0x1abc4a680230e8e 0x139439e83c7187e)) (q (w 0x3c00e87490016 0x1d0402287430e7e 0xfea005c0050006 0x2224590873702ee) (w 0x22541a686b90e5a 0x3c4fe8643077a 0x1cbc02287390e86 0x14005800309c6)))) (q (q (q (w 0x2f4439b401d859e 0xbb4179827d002e 0x25d418489c30dee 0x30fc35c86b31112) (w 0x1d3c00e8749078e 0x3c0c48747004e 0x11439c8743059e 0x2c270873d000a)) (q (w 0xc39f84d50006 0x13407287348017 0x1d3c3a0873f0b86 0x1cf426f872f007a) (w 0x1ce400584db09ba 0x1bec567400f8006 0x2a9c2eb897f0b3e 0x2d9c3a485090a66))) (q (q (w 0x45424b84fb000e 0x3c0e380690062 0x137c02180550e8e 0x1cf401e874f0e82) (w 0xc002803509ba 0xe167800b09b6 0xffc1d580058592 0x1f140fa8756800f)) (q (w 0x24c2e189170fa2 0x212c0fa876e8017 0x24c2dd862f0fe6 0x2e001800b0592) (w 0x2fc007ccd5166d 0x18bc308858b092e 0x24c00180490b76 0x2c00182c91262)))))) (q (q (q (q (q (w 0x7645f80928017 0x643ee40218016 0x31a00cc14f0b16 0x10040a38ac508da) (w 0x62011c0070006 0x251448b80070b86 0x2c01084370126 0x2dfc10c80a68017)) (q (w 0x144c10a80930092 0x24cc005c00b0006 0x2c00289288033 0x26c5eb400b8032) (w 0x2dfa00cc0070432 0x1c10c809b17b2 0x2c54017800c8043 0x124050828f114a))) (q (q (w 0x22fa013c4e50006 0x24c00180490042 0x253420740218016 0x3ac2798ae50d5e) (w 0x167c0f1897b02a2 0x11b446e8a5f002a 0x1f40de80a10ace 0x2ac00680c3058a)) (q (w 0x27f414882ef0b02 0x6428f804702ea 0x139400180490a5e 0x1f5a00ac0210016) (w 0x1f2c3e287570442 0x170c48b8293006e 0x1840768023004a 0x24c00180490306)))) (q (q (q (w 0x1c010800b09ca 0x3743eb4019802a 0x245c14988f30f96 0x38404981510b86) (w 0x8400180490592 0x6400584e5002a 0xa63ec8192804b 0x640f58025004e)) (q (w 0x12416480e1000e 0x139400a80210006 0xc16489450016 0x4da005c0210126) (w 0x3541018b7f023e 0x5600380030432 0x230200cc30507b5 0xc02484e7002a))) (q (q (w 0x5e416640218016 0x1c11b80a9001a 0x2c00180490602 0x1c04b40218042) (w 0x5341768194804b 0x175c0ab86eb05ca 0x9e11b800705f2 0x13cc35c88891381)) (q (w 0x6c28c8027088a 0x8dc182832505f2 0x944bd800709ce 0x2c01080030092) (w 0x28c407d83fc8037 0x9e00380030256 0xbe00383c50599 0x10401385d304bd))))) (q (q (q (q (w 0x1c11b802f0402 0x9e00580030092 0x1ef4013821514c5 0x139c11b83050036) (w 0xc00580490592 0x1bf4507401b8042 0x23cc35887570fae 0x13cc2e183270526)) (q (w 0x940ce897b0242 0x1c00d80ab01c2 0x12401082c9009e 0x139a00dc0030016) (w 0x12417e82370032 0x1c005801b0006 0x6c17e8b0d02da 0x6600580030092))) (q (q (w 0xc02480151289 0x139c00c88330016 0x8416480ea8017 0x2e00c800b0006) (w 0x3412381cf1259 0x8641478c17162a 0x12400e8015800e 0x6600580030026)) (q (w 0xc1648007056d 0x100425f846c8037 0x8600380030112 0x1d5c3ea841d0fad) (w 0x28c2e187cb0f8a 0x7c164801b0042 0x24c27080490032 0x1c17c80030026)))) (q (q (q (w 0x62009c00b09c6 0x24c001801301b2 0x121c1c985b68027 0x10f45f585470926) (w 0x2e8c11d818d01e6 0xc024800701da 0x1ca200cc00b09c2 0x863f9878d13ce)) (q (w 0x56424a814d0b76 0x28c0578bd30532 0x15c460b84c1172a 0xa444d185831312) (w 0x2cc04984e3000e 0x335400584e1031a 0x12410c8b7f00fa 0x130c00740258006))) (q (q (w 0x3e00580030092 0x21b44338b990e51 0x3c05185bb0fe6 0x5428980250fb2) (w 0x138c00180490166 0x6400584e10126 0xef4582400f8026 0x6624b8b0b09ea)) (q (w 0x3e049800f117d 0x125424b80b50031 0x167c0b380af00c6 0x307452f8aab0436) (w 0x70468185750a9a 0x14bc14882ef0b02 0x1384001804902be 0x7ac00580a309c6))))))) (q (q (q (q (q (w 0x7ac0148023000e 0x138c0018049003e 0x4c00380050046 0x66007800b09c2) (w 0x130427a846d0969 0x194a012c003092e 0x69c0d189ad01ee 0x4fc2a783c7004a)) (q (w 0x170c14987cb0fae 0x1e400181f70092 0x2c5400d800b09c2 0x24c0f58019051e) (w 0x138c0018049003e 0x1c00280230146 0x2514005800f0026 0x16049800f000a))) (q (q (w 0x21f431886af0209 0x3e1e48b6d0102 0x2f4c00681fd0761 0x12400381ab07aa) (w 0x3600584e10006 0x13c2e1800f0e21 0x3a2007c005001a 0x298c147809d1932)) (q (w 0x12400382370236 0x3c009c00b0006 0x110447e400f800a 0x1c4403683c90872) (w 0x138400780130232 0x14006804f0016 0x13c00584e10652 0x138c4948005001a)))) (q (q (q (w 0x2514002800d0016 0x2e002800d009e 0x14005800d03dd 0x24c40b08020800b) (w 0x137c26d85bb0c22 0x38c14c8093000a 0x69c07c8be70b6e 0x17c60b82550342)) (q (w 0x1f42ba80af00ae 0x137426f892316fe 0x136c001803503f2 0x140048007007a) (w 0x24cc131802d0432 0x7400a800509be 0x24c415788668017 0x13742dd85c50c22))) (q (q (w 0x1426d80550126 0x2c00b82b9000e 0x22fc00284df1266 0x170c008400b8126) (w 0x24c00582c9001b 0x2e0028003000e 0x1aa007c00d009d 0x2600380050012)) (q (w 0x1401a800b001e 0x54301400b800e 0x2c131802d03ae 0x12008c0030592) (w 0x197a007c007001e 0x40e68441154a 0x219c0b082f306c2 0x16ec30889311246))))) (q (q (w 0x136c005802b000e 0x5c0488005007a 0x136c02a80390572 0x3c0088007000a) (w 0xb2400284dd0b8a 0x32000c003001e 0xac01a80010012 0x600380050016)) (q (w 0x2600284df1266 0x400389fd0781 0x24235850709be 0x71c00280430006) (w 0x16 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h86 h92 h95 h96 h97 h107 h115 h119 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have good : Claims4 f s2087696 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4071 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z827 u96 96),Z2096,Z3328⟩,⟨Z309,Z1189,(R (R Z2300 u47 47) u61 61),Z3649⟩,⟨Z512,Z1536,(R u111 Z2466 111),Z3877⟩,⟨Z664,(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128),Z3971⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),(R u98 Z2152 98),Z3451⟩,⟨Z334,Z1273,Z2335,Z3735⟩,⟨Z543,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3910⟩,⟨Z718,(R u98 Z1949 98),Z2972,Z4009⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4124,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u86 Z1059 86),(R u59 Z2190 59),Z3505⟩,⟨Z383,(R u92 Z1369 92),Z2364,Z3793⟩,⟨Z606,(R u34 Z1812 34),(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨(R u111 Z765 111),Z2014,(R u63 (R u59 Z3031 59) 63),Z4032⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4151,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u86 Z1126 86),Z2261,Z3595⟩,⟨(R u65 Z434 65),Z1490,(R u127 (R u111 Z2422 111) 127),Z3831⟩,⟨Z634,Z1866,(R u86 Z2788 86),(R Z3950 u107 107)⟩,⟨Z790,Z2047,(R (R Z3200 u61 61) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4077 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z2116 u97 97) u107 107),Z3339⟩,⟨Z316,Z1199,(R u111 Z2306 111),Z3670⟩,⟨Z518,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2488,Z3896⟩,⟨Z670,(R u34 Z1917 34),Z2922,Z3977⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z986 18),(R u98 Z2160 98),Z3462⟩,⟨Z343,(R (R Z1282 u81 81) u90 90),Z2342,Z3741⟩,⟨Z555,(R Z1769 u51 51),Z2665,Z3916⟩,⟨Z722,(R (R Z1979 u47 47) u55 55),Z2992,Z4017⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4130,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1069,Z2227,Z3538⟩,⟨Z401,(R u92 Z1430 92),Z2369,Z3801⟩,⟨(R u92 Z611 92),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3936⟩,⟨Z778,Z2020,(R u59 Z3074 59),Z4036⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1151 u31 31) u55 55),Z2267,Z3615⟩,⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),Z2435,Z3849⟩,⟨Z645,Z1875,(R u86 Z2795 86),Z3956⟩,⟨Z794,Z2054,Z3222,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R u18 (R Z900 u2 2) 18) u22 22),(R u34 Z2126 34),Z3385⟩,⟨Z320,(R u86 Z1212 86),(R u111 Z2315 111),Z3686⟩,⟨Z524,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z697,(R u98 Z1932 98),Z2947,Z3981⟩⟩,⟨⟨⟨Z139,(R Z4114 u107 107),Z139,Z139⟩,Z1039,(R u59 Z2173 59),Z3467⟩,⟨Z350,(R u18 Z1297 18),Z2355,Z3759⟩,⟨Z572,(R u115 Z1782 115),(R u115 Z2679 115),Z3920⟩,⟨(R (R Z747 u31 31) u47 47),(R u111 Z1986 111),(R (R Z3013 u90 90) u114 114),Z4022⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4136,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u86 (R u82 Z1108 82) 86),Z2232,Z3553⟩,⟨Z405,Z1447,Z2375,Z3809⟩,⟨Z620,(R u98 Z1838 98),Z2756,Z3940⟩,⟨Z782,Z2028,(R u92 Z3112 92),Z4041⟩⟩,⟨⟨⟨Z275,Z4165,Z275,Z275⟩,Z1167,(R Z2271 u107 107),Z3619⟩,⟨(R u65 Z450 65),Z1503,(R (R Z2456 u47 47) u64 64),Z3857⟩,⟨Z651,Z1888,Z2875,Z3960⟩,⟨Z804,Z2058,(R (R Z3227 u125 125) u128 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z961 115),(R u34 Z2137 34),Z3434⟩,⟨Z330,Z1235,Z2330,Z3716⟩,⟨Z531,(R u34 (R Z1729 u2 2) 34),(R u115 Z2624 115),Z3906⟩,⟨Z706,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨Z172,(R Z4120 u107 107),Z172,Z172⟩,(R u86 Z1052 86),(R u59 Z2180 59),Z3495⟩,⟨Z361,Z1341,Z2359,Z3764⟩,⟨(R u92 Z594 92),(R u34 Z1801 34),Z2700,(R Z3925 u96 96)⟩,⟨Z752,(R u111 Z2002 111),(R u63 (R u59 Z3019 59) 63),Z4026⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u86 (R u82 Z1115 82) 86),Z2240,Z3575⟩,⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),Z2380,Z3826⟩,⟨Z630,Z1850,Z2781,Z3945⟩,⟨Z786,Z2040,Z3177,Z4047⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1180 u95 95) u119 119),Z2283,Z3635⟩,⟨Z498,Z1513,(R Z2461 u64 64),Z3868⟩,⟨Z656,(R Z1899 u97 97),(R (R Z2884 u55 55) u64 64),(R Z3966 u96 96)⟩,⟨Z816,Z2065,Z3321,(R Z4067 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4074 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z828 u96 96),Z2100,Z3333⟩,⟨Z310,Z1190,(R (R Z2302 u47 47) u61 61),Z3651⟩,⟨Z513,(R u86 Z1546 86),(R u111 Z2468 111),Z3879⟩,⟨Z666,(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z3972⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z974 18),(R u98 Z2154 98),Z3452⟩,⟨Z336,Z1274,Z2337,Z3737⟩,⟨Z544,Z1746,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3913⟩,⟨Z719,(R u98 Z1950 98),Z2977,Z4011⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4125,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1063,(R Z2192 u47 47),Z3524⟩,⟨Z386,(R u92 Z1370 92),Z2365,Z3794⟩,⟨(R u92 Z607 92),(R u34 Z1813 34),Z2736,Z3931⟩,⟨(R u111 Z768 111),Z2016,(R u63 (R u59 Z3037 59) 63),Z4033⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,Z2262,Z3596⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),(R u127 (R u111 Z2424 111) 127),Z3832⟩,⟨Z637,Z1867,(R u86 Z2789 86),Z3951⟩,⟨Z791,Z2051,(R (R Z3201 u61 61) u64 64),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4078 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z838 1) 18),Z2117,Z3341⟩,⟨Z317,Z1200,Z2307,Z3680⟩,⟨Z519,(R (R Z1630 u31 31) u64 64),(R Z2512 u51 51),Z3897⟩,⟨Z671,(R u34 Z1918 34),(R u59 Z2927 59),Z3978⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4111,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u98 Z2161 98),Z3463⟩,⟨Z345,(R (R Z1285 u81 81) u90 90),Z2343,Z3745⟩,⟨(R Z564 u107 107),(R Z1770 u51 51),(R Z2670 u51 51),Z3917⟩,⟨Z723,(R (R Z1982 u47 47) u55 55),Z2994,Z4018⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4131,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1075 u81 81),Z2228,Z3540⟩,⟨Z402,(R (R u92 (R (R Z1441 u84 84) u90 90) 92) u96 96),Z2370,Z3803⟩,⟨Z613,(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3937⟩,⟨Z779,Z2021,(R u59 Z3079 59),Z4038⟩⟩,⟨⟨⟨Z244,Z4162,Z244,Z244⟩,(R (R Z1153 u31 31) u55 55),Z2268,Z3616⟩,⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),Z2446,Z3854⟩,⟨Z646,Z1877,(R u86 Z2799 86),Z3957⟩,⟨Z795,Z2055,(R (R Z3224 u125 125) u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4085,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,(R u34 Z2131 34),Z3395⟩,⟨Z322,Z1218,(R u111 Z2317 111),Z3688⟩,⟨Z525,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z701,(R u98 Z1936 98),Z2948,Z3983⟩⟩,⟨⟨⟨Z141,(R Z4115 u107 107),Z141,Z141⟩,(R Z1044 u22 22),Z2174,Z3488⟩,⟨Z351,(R u18 Z1305 18),Z2356,Z3761⟩,⟨(R Z588 u28 28),(R u115 Z1791 115),(R u115 Z2681 115),Z3922⟩,⟨(R (R Z748 u31 31) u47 47),Z1988,(R (R Z3015 u90 90) u114 114),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4137,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u86 (R u82 Z1109 82) 86),Z2233,Z3560⟩,⟨(R u1 Z408 1),Z1455,Z2377,Z3813⟩,⟨Z621,(R u98 Z1839 98),Z2767,Z3941⟩,⟨Z783,Z2029,(R u92 Z3113 92),Z4042⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4166,(R u86 Z276 86),(R u86 Z276 86)⟩,(R (R Z1177 u95 95) u119 119),(R Z2272 u107 107),Z3620⟩,⟨(R u65 Z452 65),Z1504,(R (R Z2458 u47 47) u64 64),Z3860⟩,⟨Z652,Z1892,(R (R Z2880 u55 55) u64 64),Z3963⟩,⟨Z805,Z2059,(R Z3229 u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u115 Z962 115),(R u98 Z2145 98),Z3439⟩,⟨Z331,Z1236,Z2331,Z3719⟩,⟨Z536,(R u98 Z1735 98),(R u115 Z2636 115),(R Z3907 u107 107)⟩,⟨Z713,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z174,(R Z4121 u107 107),Z174,Z174⟩,(R u86 Z1053 86),(R u59 Z2184 59),Z3496⟩,⟨Z362,(R u59 Z1356 59),Z2361,Z3765⟩,⟨Z596,(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3926⟩,⟨(R u111 Z754 111),(R Z2007 u119 119),(R u63 (R u59 Z3024 59) 63),Z4029⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4145,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u86 (R u82 Z1119 82) 86),Z2241,Z3589⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),(R u127 (R u111 Z2411 111) 127),Z3827⟩,⟨Z631,Z1852,Z2782,(R Z3946 u96 96)⟩,⟨Z787,Z2041,Z3197,Z4048⟩⟩,⟨⟨Z288,(R (R Z1181 u95 95) u119 119),Z2294,Z3637⟩,⟨(R (R Z506 u66 66) u90 90),Z1516,(R u111 Z2462 111),Z3873⟩,⟨Z657,(R Z1900 u97 97),Z2897,Z3967⟩,⟨Z818,Z2076,Z3323,(R (R Z4068 u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4075 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z829 u96 96),Z2109,Z3335⟩,⟨Z314,Z1191,(R u111 Z2303 111),Z3661⟩,⟨Z516,Z1620,(R u111 Z2470 111),Z3881⟩,⟨Z667,(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z982 18),(R u98 Z2157 98),Z3456⟩,⟨Z340,Z1277,Z2339,Z3738⟩,⟨Z546,Z1751,Z2647,Z3914⟩,⟨Z720,Z1955,Z2978,Z4013⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4128,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1064,Z2223,Z3525⟩,⟨Z395,(R u92 Z1375 92),Z2367,Z3799⟩,⟨(R u92 Z608 92),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3932⟩,⟨(R Z771 u95 95),Z2017,(R u59 (R Z3042 u51 51) 59),Z4034⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1132,Z2265,Z3613⟩,⟨(R u65 Z440 65),(R (R Z1495 u95 95) u125 125),(R u127 (R u111 Z2428 111) 127),Z3847⟩,⟨Z638,Z1868,Z2793,Z3952⟩,⟨Z792,Z2052,Z3220,(R Z4054 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4079,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3351⟩,⟨Z318,Z1202,Z2309,Z3682⟩,⟨Z521,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u115 Z2525 115),Z3898⟩,⟨Z694,(R u34 Z1922 34),(R u59 Z2928 59),Z3979⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,(R u98 Z2163 98),Z3464⟩,⟨Z346,(R (R Z1286 u81 81) u90 90),Z2344,Z3756⟩,⟨Z565,(R u115 Z1778 115),(R Z2671 u51 51),Z3918⟩,⟨Z724,(R (R Z1983 u47 47) u55 55),Z2997,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u86 (R u82 Z1103 82) 86),Z2229,Z3542⟩,⟨Z403,(R (R u92 (R (R Z1442 u84 84) u90 90) 92) u96 96),Z2371,Z3806⟩,⟨Z618,(R u98 Z1836 98),Z2753,Z3938⟩,⟨Z780,Z2025,(R (R Z3097 u28 28) u64 64),(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z247,Z4163,Z247,Z247⟩,(R (R Z1154 u31 31) u55 55),Z2269,Z3617⟩,⟨(R u65 Z447 65),Z1500,Z2448,Z3855⟩,⟨Z647,Z1881,(R Z2800 u114 114),Z3958⟩,⟨Z796,Z2056,(R (R Z3225 u125 125) u128 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4093,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z941 u51 51),(R u34 Z2132 34),Z3427⟩,⟨Z328,(R u86 Z1224 86),(R Z2327 u125 125),Z3690⟩,⟨Z529,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),(R Z3903 u96 96)⟩,⟨Z702,(R u98 Z1937 98),Z2958,Z3985⟩⟩,⟨⟨⟨Z161,(R Z4116 u107 107),Z161,Z161⟩,(R Z1046 u22 22),(R u59 Z2178 59),Z3489⟩,⟨Z352,(R u18 Z1306 18),Z2357,Z3762⟩,⟨(R Z590 u28 28),(R (R Z1794 u97 97) u107 107),Z2690,Z3923⟩,⟨(R (R Z749 u31 31) u47 47),(R u111 Z1989 111),(R (R Z3016 u90 90) u114 114),Z4024⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u86 (R u82 Z1113 82) 86),Z2235,Z3561⟩,⟨(R u1 Z411 1),(R (R Z1469 u31 31) u61 61),Z2378,Z3816⟩,⟨Z622,(R u98 Z1840 98),(R Z2776 u22 22),Z3943⟩,⟨Z784,Z2031,(R u92 Z3117 92),Z4045⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4167,(R u86 Z281 86),(R u86 Z281 86)⟩,(R Z1178 u119 119),(R Z2274 u107 107),Z3632⟩,⟨Z455,Z1507,(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨Z653,Z1894,(R (R Z2881 u55 55) u64 64),Z3964⟩,⟨Z808,Z2060,Z3317,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 Z963 115),(R u98 Z2148 98),Z3445⟩,⟨Z332,Z1248,Z2332,Z3726⟩,⟨Z539,(R u98 Z1736 98),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3908⟩,⟨Z715,(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z176,(R Z4122 u107 107),Z176,Z176⟩,(R u86 Z1057 86),Z2185,Z3498⟩,⟨Z378,(R u59 Z1361 59),Z2362,Z3773⟩,⟨(R u92 Z603 92),(R u34 Z1803 34),(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u111 Z759 111),Z2011,(R u63 (R u59 Z3025 59) 63),Z4030⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4147,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u86 (R u82 Z1120 82) 86),Z2242,Z3591⟩,⟨(R u1 Z424 1),Z1478,(R u127 (R u111 Z2416 111) 127),Z3829⟩,⟨Z632,Z1854,(R u86 Z2783 86),Z3947⟩,⟨Z788,Z2043,(R (R Z3198 u61 61) u64 64),Z4049⟩⟩,⟨⟨Z300,Z1182,(R (R Z2297 u47 47) u61 61),Z3639⟩,⟨(R (R Z509 u66 66) u90 90),(R u86 Z1534 86),(R u111 Z2463 111),Z3874⟩,⟨Z658,(R Z1903 u97 97),Z2904,Z3969⟩,⟨Z821,Z2077,Z3325,(R Z4069 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4076 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z2112 u97 97) u107 107),Z3337⟩,⟨Z315,Z1192,(R u111 Z2304 111),Z3665⟩,⟨Z517,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2487 u128 128),Z3895⟩,⟨Z668,(R u34 Z1916 34),Z2912,Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),(R u98 Z2158 98),Z3460⟩,⟨Z342,Z1280,Z2341,Z3739⟩,⟨Z550,Z1764,Z2664,Z3915⟩,⟨Z721,Z1958,Z2989,Z4015⟩⟩,⟨⟨⟨Z194,Z4129,Z194,Z194⟩,Z1065,Z2224,Z3536⟩,⟨Z400,(R (R Z1393 u95 95) u123 123),Z2368,Z3800⟩,⟨(R u92 Z610 92),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨Z777,Z2019,Z3071,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1150 u31 31),Z2266,Z3614⟩,⟨(R u65 Z441 65),(R (R Z1496 u95 95) u125 125),(R u111 (R Z2430 u107 107) 111),Z3848⟩,⟨Z643,Z1874,(R u86 Z2794 86),Z3953⟩,⟨Z793,Z2053,Z3221,Z4055⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4081 u107 107),Z88,Z88⟩,(R u18 Z891 18),(R u34 Z2125 34),Z3375⟩,⟨Z319,(R u86 Z1211 86),(R u111 Z2313 111),Z3684⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3900⟩,⟨Z695,(R u34 Z1924 34),Z2946,Z3980⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z2166,Z3465⟩,⟨Z348,(R u18 Z1293 18),Z2345,Z3758⟩,⟨Z569,Z1779,(R u115 Z2678 115),Z3919⟩,⟨Z735,(R (R Z1984 u47 47) u55 55),Z3003,Z4020⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4133,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u86 (R u82 Z1107 82) 86),Z2230,Z3543⟩,⟨Z404,(R (R u92 (R (R Z1446 u84 84) u90 90) 92) u96 96),Z2374,Z3808⟩,⟨Z619,(R u98 Z1837 98),Z2755,Z3939⟩,⟨Z781,Z2026,Z3111,Z4040⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z4164,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,(R (R Z1155 u31 31) u55 55),(R Z2270 u107 107),Z3618⟩,⟨(R u65 Z449 65),Z1501,Z2453,Z3856⟩,⟨Z650,Z1886,Z2859,Z3959⟩,⟨Z797,Z2057,(R (R Z3226 u125 125) u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4095,(R u1 Z101 1),(R u1 Z101 1)⟩,Z960,(R u34 Z2135 34),Z3432⟩,⟨Z329,(R (R Z1233 u84 84) u96 96),Z2329,Z3697⟩,⟨Z530,(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z704,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4119 u107 107),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u86 Z1051 86),Z2179,Z3493⟩,⟨Z353,(R u18 Z1308 18),Z2358,Z3763⟩,⟨(R Z591 u28 28),Z1799,(R (R Z2699 u84 84) u114 114),Z3924⟩,⟨(R (R Z750 u31 31) u47 47),Z1991,(R (R Z3017 u90 90) u114 114),Z4025⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4139,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u86 (R u82 Z1114 82) 86),Z2236,Z3572⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),Z2379,Z3823⟩,⟨Z628,(R u98 Z1841 98),(R Z2778 u22 22),Z3944⟩,⟨Z785,Z2034,(R (R Z3118 u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z1179 u95 95) u119 119),Z2276,Z3633⟩,⟨Z486,Z1510,(R (R Z2460 u47 47) u64 64),Z3866⟩,⟨Z654,Z1898,(R (R Z2883 u55 55) u64 64),Z3965⟩,⟨Z814,Z2064,Z3318,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4103 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z964 u81 81) u84 84),(R u98 Z2151 98),Z3446⟩,⟨Z333,Z1259,Z2333,Z3733⟩,⟨Z541,(R u98 Z1739 98),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3909⟩,⟨Z716,(R u98 Z1948 98),Z2965,Z3999⟩⟩,⟨⟨⟨Z185,(R Z4123 u107 107),Z185,Z185⟩,(R u86 Z1058 86),(R u59 Z2186 59),Z3500⟩,⟨Z382,(R (R Z1362 u28 28) u31 31),Z2363,Z3774⟩,⟨(R u92 Z605 92),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),(R Z3929 u107 107)⟩,⟨(R u111 Z763 111),Z2013,(R u63 (R u59 Z3030 59) 63),Z4031⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4149,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u86 (R u82 Z1121 82) 86),Z2247,Z3594⟩,⟨(R u1 Z426 1),Z1479,(R u127 (R u111 Z2418 111) 127),Z3830⟩,⟨Z633,Z1860,Z2787,Z3949⟩,⟨Z789,Z2044,(R (R Z3199 u61 61) u64 64),(R Z4050 u96 96)⟩⟩,⟨⟨Z308,Z1187,(R (R Z2299 u47 47) u61 61),Z3641⟩,⟨(R (R Z510 u66 66) u90 90),(R u86 Z1535 86),(R u111 Z2465 111),Z3875⟩,⟨Z663,(R Z1904 u97 97),(R (R Z2906 u119 119) u128 128),(R Z3970 u107 107)⟩,⟨(R Z826 u96 96),Z2088,Z3327,(R Z4070 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
