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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 12684992653) (lf 1859683) (lf 10604027934)) (node (lf 114908697059469) (lf 103366643761306) (lf 942135) (lf 119859250413626)) (node (lf 32437673615371) (lf 1679437) (lf 3178821) (lf 16242221170)) (node (lf 88521357631633) (lf 66526963769369) (lf 85771570872336) (lf 88521357631633))) (node (node (lf 11208351879) (lf 62126769446929) (lf 66528037642313) (lf 1335374)) (node (lf 10134659219) (lf 139100905971869) (lf 139104060407996) (lf 917568)) (node (lf 120409073901723) (lf 1712209) (lf 3473755) (lf 120409073901723)) (node (lf 1368227) (lf 120410684874907) (lf 136349106503696) (lf 1368227))) (node (node (lf 10403045515) (lf 7852236853) (lf 1657386792527921232) (lf 12482723886)) (node (lf 30238650343447) (lf 630851) (lf 3473695) (lf 827470)) (node (lf 8117414157133615890572) (lf 1728595) (lf 3211625) (lf 8117414157133615890572)) (node (lf 1026919682631073954) (lf 105180088500219139439820828) (lf 10201415704) (lf 1026919682631073954))) (node (node (lf 43433863553039) (lf 12282405017) (lf 112434528969722038816768052) (lf 12214362166)) (node (lf 84122774184073) (lf 7047094345) (lf 3522863) (lf 123159932829786)) (node (lf 53328528793629) (lf 14832803989) (lf 3309941) (lf 53328528793629)) (node (lf 32438747488267) (lf 139103053652125) (lf 15369207836) (lf 32438747488267)))) (node (node (node (lf 1204359) (lf 1360113478899417126) (lf 827491) (lf 133051511095326)) (node (lf 114910844690577) (lf 35738222026781) (lf 8121032793) (lf 12483117114)) (node (lf 87421711769739) (lf 14027432139) (lf 3342661) (lf 16913309820)) (node (lf 123705863954577) (lf 136904298930377) (lf 100065222246416) (lf 123705863954577))) (node (node (lf 84122371432583) (lf 1466419) (lf 16712016041) (lf 15033172003)) (node (lf 14161207443) (lf 1135011022429913244) (lf 3293443) (lf 639043)) (node (lf 8043618171440365453450) (lf 62127843434569) (lf 3318163) (lf 8043618171440365453450)) (node (lf 368681) (lf 120410617757850) (lf 10939990040) (lf 368681))) (node (node (lf 13624369291) (lf 1548469) (lf 1990771) (lf 704558)) (node (lf 47830836371463) (lf 1679561) (lf 3195173) (lf 16241279054)) (node (lf 1288047087694594062) (lf 119860996235410) (lf 3391851) (lf 1288047087694594062)) (node (lf 12282306727) (lf 123709890977949) (lf 138548666662936) (lf 12282306727))) (node (node (lf 25840603750407) (lf 16711606425) (lf 139104664576213) (lf 123157516910646)) (node (lf 14563877015) (lf 15638077641) (lf 3359035) (lf 133055537627226)) (node (lf 35736342749201) (lf 5839151175) (lf 3309943) (lf 35736342749201)) (node (lf 102815948431499) (lf 1843297) (lf 136349911810076) (lf 102815948431499)))) (node (node (node (lf 1335443) (lf 1450033) (lf 1876195) (lf 1335342)) (node (lf 7674638256168252850316) (lf 68723839311925) (lf 1711436585663037532) (lf 138550948364346)) (node (lf 120407060603027) (lf 15906513101) (lf 3359055) (lf 16912449642)) (node (lf 123705863905425) (lf 1008925627771322520) (lf 9664315408) (lf 123705863905425))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 1630362445917470762) (lf 1335402)) (node (lf 29139004497941) (lf 175926223011872) (lf 3514795) (lf 1876035)) (node (lf 86322065875085) (lf 62128917192781) (lf 3490145) (lf 86322065875085)) (node (lf 1417379) (lf 53332555816989) (lf 10201071640) (lf 1417379))) (node (node (lf 86321394720907) (lf 16443220149) (lf 134156727894226) (lf 1876014)) (node (lf 100615985504407) (lf 1876173) (lf 3162407) (lf 15033172054)) (node (lf 720663361889681550) (lf 7852499029) (lf 3285391) (lf 720663361889681550)) (node (lf 7046766631) (lf 121510733389981) (lf 100066027552796) (lf 7046766631))) (node (node (lf 87420906365067) (lf 136351522816152) (lf 9298276040563618513076) (lf 12214730806)) (node (lf 1269787) (lf 1663051) (lf 3522875) (lf 15033253984)) (node (lf 53328528777241) (lf 1777753) (lf 3219847) (lf 53328528777241)) (node (lf 7315267629) (lf 1585320401323032608) (lf 100066161770526) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 62126769446959) (lf 1908963) (lf 12483584058)) (node (lf 3422740499) (lf 139100906021045) (lf 139104664395965) (lf 14630469696)) (node (lf 102815008776339) (lf 1504246261309063238) (lf 3539279) (lf 136355683172466)) (node (lf 319523) (lf 1558296054712647706) (lf 15369109520) (lf 319523))) (node (node (lf 5033385995) (lf 6863008549520194945170) (lf 68727060930667) (lf 16643981347)) (node (lf 954862087250813074) (lf 614467) (lf 3424537) (lf 16912449603)) (node (lf 6936696433977169445004) (lf 62128917192721) (lf 3195235) (lf 6936696433977169445004)) (node (lf 1876137) (lf 68725987057749) (lf 119856968712216) (lf 1876137))) (node (node (lf 1171471) (lf 3691307031) (lf 2007157) (lf 16643981358)) (node (lf 711652314142883974) (lf 47834058006599) (lf 3359023) (lf 917590)) (node (lf 87421510402190) (lf 14832836821) (lf 3482023) (lf 87421510402190)) (node (lf 1384585) (lf 139103322218701) (lf 10469621788) (lf 1384585))) (node (node (lf 1187857) (lf 1414163272302936090) (lf 991347) (lf 12482773050)) (node (lf 50029859676187) (lf 99740291179273090748661770) (lf 3440961) (lf 138553498501216)) (node (lf 53328528744465) (lf 53332287348761) (lf 3473789) (lf 53328528744465)) (node (lf 11611234445) (lf 123709823844512) (lf 10603839518) (lf 11611234445))))) (node (node (node (node (lf 548871) (lf 15906349229) (lf 13060808269526108487714) (lf 15369224222)) (node (lf 97316511015049) (lf 102816283967642) (lf 712759) (lf 123157785346106)) (node (lf 50029859659787) (lf 6241755211) (lf 3195205) (lf 16643981413)) (node (lf 123705863954589) (lf 136904298930389) (lf 86871082516496) (lf 123705863954589))) (node (node (lf 13355835527) (lf 11879678120) (lf 66528037642281) (lf 704547)) (node (lf 10403094675) (lf 139100905906333) (lf 1139544861982818492) (lf 16241279040)) (node (lf 120409073868947) (lf 53331750412365) (lf 3490139) (lf 120409073868947)) (node (lf 1400995) (lf 120960977617098) (lf 138548129792016) (lf 1400995))) (node (node (lf 11476787339) (lf 1482931) (lf 1657386792527921200) (lf 524334)) (node (lf 47830836387863) (lf 696387) (lf 3490079) (lf 1876046)) (node (lf 1302559) (lf 50033618231379) (lf 3309929) (lf 1302559)) (node (lf 1368103) (lf 123709890978005) (lf 10201464856) (lf 1368103))) (node (node (lf 25840603750411) (lf 16711606453) (lf 139104933028083) (lf 12214452278)) (node (lf 10268893333) (lf 7047159881) (lf 3162419) (lf 14630559834)) (node (lf 18144022437905) (lf 5973401683) (lf 3342709) (lf 18144022437905)) (node (lf 58827831894059) (lf 8265136760400524181660) (lf 10469851164) (lf 58827831894059)))) (node (node (node (lf 1335431) (lf 1360113478899417102) (lf 860261) (lf 136350046027806)) (node (lf 6493974569610265067656) (lf 68723839311931) (lf 16712114393) (lf 12483166266)) (node (lf 102815008792731) (lf 14832738507) (lf 3162443) (lf 917610)) (node (lf 88521223381137) (lf 123709622395033) (lf 102264245534736) (lf 88521223381137))) (node (node (lf 92919001391241) (lf 92487031301390908245950482) (lf 1117020815994978472) (lf 15033720928)) (node (lf 12013756563) (lf 1135011022429847708) (lf 3326211) (lf 704579)) (node (lf 1286173) (lf 62128917192783) (lf 3375457) (lf 1286173)) (node (lf 434217) (lf 1810525) (lf 10200924184) (lf 434217))) (node (node (lf 13624500363) (lf 1482901) (lf 7852679219) (lf 14630469678)) (node (lf 47832447049751) (lf 1745097) (lf 3260709) (lf 16643981390)) (node (lf 1288047087694561294) (lf 133055135768722) (lf 3457387) (lf 1288047087694561294)) (node (lf 12282290311) (lf 139103053766869) (lf 86871887822876) (lf 12282290311))) (node (node (lf 43432789794823) (lf 16711491737) (lf 139104664576181) (lf 12214640694)) (node (lf 119307280490633) (lf 14027399305) (lf 3391803) (lf 136354072559706)) (node (lf 53330676293663) (lf 5839151127) (lf 3342711) (lf 53330676293663)) (node (lf 94569476931722) (lf 53332555800657) (lf 138548935098396) (lf 94569476931722)))) (node (node (node (lf 89070240874630) (lf 35737416622125) (lf 1908965) (lf 12214255651)) (node (lf 7674638256168252850312) (lf 68723839311917) (lf 1711436585663037500) (lf 548928)) (node (lf 102814874558603) (lf 14027432077) (lf 3408207) (lf 16241279088)) (node (lf 725166411895472272) (lf 1117012018828214424) (lf 9664380944) (lf 725166411895472272))) (node (node (lf 1812062219) (lf 133603213631667) (lf 1630362445917274154) (lf 917539)) (node (lf 86321931657363) (lf 1441187618913386528) (lf 3547567) (lf 868419)) (node (lf 121506572230805) (lf 62127843418129) (lf 3514795) (lf 121506572230805)) (node (lf 1482915) (lf 68725718605909) (lf 10201096216) (lf 1482915))) (node (node (lf 95117487743115) (lf 1499191) (lf 134156727894194) (lf 868398)) (node (lf 100615582834823) (lf 1876181) (lf 3211559) (lf 827478)) (node (lf 87971601793174) (lf 14564368595) (lf 3375473) (lf 87971601793174)) (node (lf 7046832169) (lf 139103053766813) (lf 102265050841116) (lf 7046832169))) (node (node (lf 87420906365063) (lf 1531963) (lf 9150688575524852891828) (lf 133053121708086)) (node (lf 17044376608787) (lf 58829979639883) (lf 3350935) (lf 15033303136)) (node (lf 35736342732817) (lf 53332287348821) (lf 3375485) (lf 35736342732817)) (node (lf 7315365933) (lf 1585320401054597152) (lf 102265185058846) (lf 7315365933)))) (node (node (node (lf 9597689991) (lf 62125695688721) (lf 1859751) (lf 1335360)) (node (lf 3422773267) (lf 103916399599773) (lf 139104597410012) (lf 15033172032)) (node (lf 120407194820755) (lf 1504246261309063182) (lf 3424599) (lf 138554706460786)) (node (lf 352291) (lf 1558296054712582170) (lf 9664544784) (lf 352291))) (node (node (lf 9597722763) (lf 8929061900174174208146) (lf 62129722712141) (lf 16912449571)) (node (lf 954862087519248530) (lf 680003) (lf 3359007) (lf 704590)) (node (lf 8117288054694580748428) (lf 123709085556881) (lf 3309923) (lf 8117288054694580748428)) (node (lf 1482925) (lf 68725987057741) (lf 123155503644696) (lf 1482925))) (node (node (lf 43431850270727) (lf 12282388647) (lf 68727329415253) (lf 16912449582)) (node (lf 819738705199775878) (lf 13423403142) (lf 3408175) (lf 16241279062)) (node (lf 1318945) (lf 16443449557) (lf 3506545) (lf 1318945)) (node (lf 1908905) (lf 123709890863261) (lf 10469687324) (lf 1908905))) (node (node (lf 82209907429036952849072140) (lf 1414162721943142426) (lf 991319) (lf 12482797626)) (node (lf 50031738724379) (lf 99740291233316286277107722) (lf 3473729) (lf 1876074)) (node (lf 53330676293657) (lf 66526426882073) (lf 3539325) (lf 53330676293657)) (node (lf 15906218155) (lf 123709823778976) (lf 10603905054) (lf 15906218155))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 133056209641634) (lf 10604068894)) (node (lf 114908697059465) (lf 1548349) (lf 1684412238985347126) (lf 12483076154)) (node (lf 50031738740763) (lf 6241787981) (lf 3227973) (lf 16644874360)) (node (lf 88521357598865) (lf 123709622493337) (lf 10939924496) (lf 88521357598865))) (node (node (lf 7305658333200028598407) (lf 11879678096) (lf 13282196222757233557544) (lf 1335382)) (node (lf 10403111059) (lf 851282596235411612) (lf 3162371) (lf 16643981376)) (node (lf 120409073868939) (lf 62127843434573) (lf 3539291) (lf 120409073868939)) (node (lf 1466531) (lf 120960977617050) (lf 85772107743256) (lf 1466531))) (node (node (lf 13624270987) (lf 12685058227) (lf 1657386792527724592) (lf 548910)) (node (lf 47832447000599) (lf 696393) (lf 3522847) (lf 868430)) (node (lf 17044242358287) (lf 133605361361107) (lf 3342697) (lf 17044242358287)) (node (lf 10846928731713944436742) (lf 123709890977997) (lf 133051108442136) (lf 10846928731713944436742))) (node (node (lf 43432789794827) (lf 12282306713) (lf 136905641320661) (lf 12214517814)) (node (lf 119307280507029) (lf 14027399367) (lf 3309875) (lf 14630600794)) (node (lf 35736342749209) (lf 5973401671) (lf 3211639) (lf 35736342749209)) (node (lf 58827026554891) (lf 9298154428528259072156) (lf 10469900316) (lf 58827026554891)))) (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 893029) (lf 138549069316126)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 136905574121688) (lf 133053390143546)) (node (lf 120407194837147) (lf 15906480331) (lf 3195211) (lf 16241279082)) (node (lf 123705863938201) (lf 136904298930329) (lf 9664200720) (lf 123705863938201))) (node (node (lf 110511187435657) (lf 102816619602099) (lf 59930564976683) (lf 1335397)) (node (lf 14161240211) (lf 1135011022027194524) (lf 3350935) (lf 14630469699)) (node (lf 51131384602653) (lf 53331750412305) (lf 3408225) (lf 51131384602653)) (node (lf 10773348927599370633250) (lf 53332555817037) (lf 100065759117336) (lf 10773348927599370633250))) (node (node (lf 7453250302387237781643) (lf 2007221) (lf 7718330451) (lf 15033172014)) (node (lf 87421443301523) (lf 1876169) (lf 3309861) (lf 16912449614)) (node (lf 88521357615247) (lf 6241853525) (lf 3506539) (lf 88521357615247)) (node (lf 1384489) (lf 121510733455517) (lf 10940022812) (lf 1384489))) (node (node (lf 43433863536647) (lf 100067639099544) (lf 139104933028053) (lf 15369420854)) (node (lf 14563877013) (lf 15638143177) (lf 3473723) (lf 138553095848026)) (node (lf 18143888220177) (lf 5839052823) (lf 3449251) (lf 18143888220177)) (node (lf 1417261) (lf 1585320401323098192) (lf 10940039198) (lf 1417261)))) (node (node (node (lf 2617368583) (lf 35737416622121) (lf 1941733) (lf 12215148598)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 1711436585662906428) (lf 639040)) (node (lf 120407060603019) (lf 15906611405) (lf 3457359) (lf 16643981424)) (node (lf 1008894837821505688) (lf 1794139) (lf 119856431841296) (lf 1008894837821505688))) (node (node (lf 5033287691) (lf 133602945163411) (lf 1630361895557480490) (lf 1335408)) (node (lf 99516339658901) (lf 175926222913568) (lf 3383707) (lf 917571)) (node (lf 103914386186381) (lf 62128917192777) (lf 3539297) (lf 103914386186381)) (node (lf 1417385) (lf 68725718605901) (lf 10201186328) (lf 1417385))) (node (node (lf 95118293082253) (lf 3691405351) (lf 134156727763122) (lf 917550)) (node (lf 100615985488019) (lf 125358554317000) (lf 3309863) (lf 1876054)) (node (lf 87971601793166) (lf 14832804051) (lf 3408241) (lf 87971601793166)) (node (lf 1384615) (lf 139103322218709) (lf 10469507100) (lf 1384615))) (node (node (lf 79174434898054) (lf 1414163272303001642) (lf 9298262528114529304756) (lf 136351656640566)) (node (lf 17044376608779) (lf 58829174300683) (lf 3375425) (lf 133055940280416)) (node (lf 53330676293661) (lf 53332287348809) (lf 3391869) (lf 53330676293661)) (node (lf 11879686315) (lf 123709890896033) (lf 10603724830) (lf 11879686315)))) (node (node (node (lf 10134560903) (lf 62126769446957) (lf 127558517047462) (lf 1335363)) (node (lf 5570256915) (lf 139100906021037) (lf 139104597409980) (lf 1876032)) (node (lf 102815008776331) (lf 1504246261309030414) (lf 3359067) (lf 138555109113976)) (node (lf 417827) (lf 1558295504352788506) (lf 9664593936) (lf 417827))) (node (node (lf 10403029131) (lf 4094074931) (lf 139104127393965) (lf 16912769148)) (node (lf 1237015) (lf 811075) (lf 3408159) (lf 14630469710)) (node (lf 8117414157133615939732) (lf 123709085524113) (lf 3342691) (lf 8117414157133615939732)) (node (lf 1876141) (lf 68725987057693) (lf 10201374744) (lf 1876141))) (node (node (lf 25840603766799) (lf 12282388631) (lf 68727597867093) (lf 102266795671606)) (node (lf 819742003734659206) (lf 1646665) (lf 3457327) (lf 16643981398)) (node (lf 18144022470681) (lf 14564368533) (lf 3539313) (lf 18144022470681)) (node (lf 1400875) (lf 139103322218653) (lf 119857237147676) (lf 1400875))) (node (node (lf 82209907429036952849072136) (lf 103366643826858) (lf 991287) (lf 12482887738)) (node (lf 32437673615379) (lf 120410282221707) (lf 3506497) (lf 917605)) (node (lf 53330676293649) (lf 53332287332377) (lf 3383707) (lf 53330676293649)) (node (lf 12685025453) (lf 123709555343520) (lf 119857371365406) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 8707709976289488486540) (lf 1876069) (lf 10604118046)) (node (lf 114910844559501) (lf 35738222026805) (lf 2039929) (lf 15369453626)) (node (lf 87421711769747) (lf 7315628109) (lf 3293509) (lf 16912449637)) (node (lf 123705863954585) (lf 136903762026649) (lf 9664053264) (lf 123705863954585))) (node (node (lf 13745036271623) (lf 11879645328) (lf 16712016073) (lf 14630469667)) (node (lf 12013723795) (lf 1135011022429913260) (lf 3187075) (lf 16912449600)) (node (lf 8043492070650799079562) (lf 53331750412361) (lf 3244381) (lf 8043492070650799079562)) (node (lf 1859747) (lf 120960977551514) (lf 86871619387416) (lf 1859747))) (node (node (lf 11476885643) (lf 16443154611) (lf 1657386792259289136) (lf 639022)) (node (lf 30238650327047) (lf 11953940565911115726914) (lf 3178789) (lf 917582)) (node (lf 1288047087694594070) (lf 133605361344659) (lf 3359083) (lf 1288047087694594070)) (node (lf 100616656707719) (lf 139103322218715) (lf 136349643374616) (lf 100616656707719))) (node (node (lf 43433863536651) (lf 16711606441) (lf 136905641320629) (lf 119858981978166)) (node (lf 10268893321) (lf 14564335817) (lf 3326259) (lf 14630649946)) (node (lf 53328528793625) (lf 5973401623) (lf 3252619) (lf 53328528793625)) (node (lf 90067113590792198824411146) (lf 9298167940976408625308) (lf 133051376877596) (lf 90067113590792198824411146)))) (node (node (node (lf 1335435) (lf 1360112928808026126) (lf 958565) (lf 376867)) (node (lf 7674638247921714299016) (lf 68723570860061) (lf 2072701) (lf 136351925076026)) (node (lf 102814874558611) (lf 14832771277) (lf 3244363) (lf 16643981418)) (node (lf 123705863938193) (lf 136903761928345) (lf 9664225296) (lf 123705863938193))) (node (node (lf 900812294115631238) (lf 133603213615283) (lf 1630362445917470794) (lf 1876131)) (node (lf 14161436819) (lf 175926223011888) (lf 3482023) (lf 15033172035)) (node (lf 103914654638235) (lf 62127843434513) (lf 3473761) (lf 103914654638235)) (node (lf 1384611) (lf 68725987057755) (lf 102264782405656) (lf 1384611))) (node (node (lf 1155085) (lf 12685058197) (lf 134706483716275) (lf 827438)) (node (lf 87421443301511) (lf 1745101) (lf 3326245) (lf 14630469718)) (node (lf 720663361889681550) (lf 7852466261) (lf 3539307) (lf 720663361889681550)) (node (lf 3288670247) (lf 139103053766861) (lf 10469359644) (lf 3288670247))) (node (node (lf 43433863667727) (lf 136351657132200) (lf 139104933028021) (lf 12214681654)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 3506491) (lf 15369764960)) (node (lf 35736342732825) (lf 12617969311018801217558) (lf 3187075) (lf 35736342732825)) (node (lf 4094042157) (lf 1585320401323098144) (lf 10603577374) (lf 4094042157)))) (node (node (node (lf 4764852231) (lf 35737416622097) (lf 2007269) (lf 12482723875)) (node (lf 1812127763) (lf 103916399665309) (lf 1711436585126035516) (lf 704576)) (node (lf 120409073885339) (lf 44535523139599) (lf 3490127) (lf 16912449648)) (node (lf 1008894837687255184) (lf 1558296054712647754) (lf 123154966773776) (lf 1008894837687255184))) (node (node (lf 2885902347) (lf 133603213598867) (lf 1941613) (lf 16241680498)) (node (lf 117108525703317) (lf 581699) (lf 3457297) (lf 16643981379)) (node (lf 121508719763613) (lf 62127843385361) (lf 3162467) (lf 121508719763613)) (node (lf 1482921) (lf 68725718605853) (lf 10201251864) (lf 1482921))) (node (node (lf 112710479126669) (lf 3691405335) (lf 133605831098546) (lf 16241279022)) (node (lf 100615985488007) (lf 1630279) (lf 3326251) (lf 868438)) (node (lf 87971601760398) (lf 16443416787) (lf 3457393) (lf 87971601760398)) (node (lf 1450153) (lf 123709890928797) (lf 10469531676) (lf 1450153))) (node (node (lf 86871016292486) (lf 1414163272303001626) (lf 9298276040562678857908) (lf 138550679928886)) (node (lf 32437673631771) (lf 99739700883462732043010058) (lf 3408193) (lf 136354475212896)) (node (lf 35736342700049) (lf 66526963769431) (lf 3416479) (lf 35736342700049)) (node (lf 12684992683) (lf 123709823844560) (lf 10603749406) (lf 12684992683)))) (node (node (node (lf 10134610055) (lf 62126769446953) (lf 1908841) (lf 639011)) (node (lf 5570453523) (lf 139100906021021) (lf 139104597278908) (lf 868416)) (node (lf 120407194820747) (lf 1504245711217672206) (lf 3391835) (lf 120407194820747)) (node (lf 811043) (lf 121510733439179) (lf 133050571571216) (lf 811043))) (node (node (lf 11476770955) (lf 7852171315) (lf 130307430383788) (lf 12214255662)) (node (lf 17044108140563) (lf 598083) (lf 3440927) (lf 15033172046)) (node (lf 8117414157133615939724) (lf 114912656949392) (lf 3178857) (lf 8117414157133615939724)) (node (lf 1876149) (lf 68725718556701) (lf 15369175064) (lf 1876149))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 68727597867061) (lf 12214337590)) (node (lf 10330573015638421454868) (lf 5973286983) (lf 3506479) (lf 16912449622)) (node (lf 35736342749213) (lf 16443482325) (lf 3277173) (lf 35736342749213)) (node (lf 58827831877675) (lf 139103053717661) (lf 123155772080156) (lf 58827831877675))) (node (node (lf 79724190736521) (lf 103366643826842) (lf 942167) (lf 12482953274)) (node (lf 50029859659795) (lf 13691871370) (lf 3522881) (lf 1876080)) (node (lf 88521357631641) (lf 53332287234073) (lf 83572547584016) (lf 88521357631641)) (node (lf 15906250925) (lf 1013430876934635680) (lf 123155906297886) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7e10d82210c85 0x1c7c2c382190b19 0x1c8e19583188e43 0x12ea392c2e705a9) (w 0x1c9e27a84bb8afa 0x15f427a4729828e 0x1cb639382b28e57 0x13fa397c105028d)) (q (w 0x1cce15a87318966 0x130c15a84b109f9 0x1cde078827e8e6b 0x136239cc1050d05) (w 0x5ac1f9473b8afa 0x1cfe25d852a8e7b 0x15f427447418296 0x141c29484cc89d3))) (q (q (w 0x13623a1c2c7035a 0xc2439247458e56 0x1d262be85528e8f 0x154a262c4b30989) (w 0x86415a474b8e76 0x1b9c1d885e48e9b 0x13742ac84c08e9f 0x1d4e14485e48ea3)) (q (w 0x1bda3aac47b0e29 0x11ec352475788f6 0x1d6e08281488eb3 0x11ec324475d82d6) (w 0x120c33a475f8cb2 0x11f4332476188f6 0x82a3b0c7610dba 0x17bc2f9876383c6)))) (q (q (q (w 0x1d9e27a82b48ecb 0x1da60d282370025 0x8ac263856f09c5 0xa2c15744c7835a) (w 0x1dae126847689c7 0xa3622f828d0925 0x127222fc7510291 0x13d23b6c1f703f6)) (q (w 0xf1c353476f89d2 0x1d1a3b8c6990d36 0xe941fc83fb06a6 0x159c2824747874e) (w 0xf061e082c70a4e 0x52a293c46308a9 0xff23b9c2b30e4e 0x15dc29647758716))) (q (q (w 0x34433247778aea 0x1894009477982a6 0x1df6241865e8ef7 0x1dfe33b84830dbd) (w 0x13f43c0c5330a61 0x14523c2c3f10f07 0x136410645158ab2 0xacc26cc4f5096a)) (q (w 0x12d4288831c8f0f 0x14cc28b47898a56 0x1cfc1f8451789be 0x15d42bb84f68f17) (w 0x12c427e82b28f1b 0x15f428e478f8a62 0x13ba3c9c52b0f23 0x15dc27544ef8962))))) (q (q (q (q (w 0x148a3cbc4bd0f2b 0x1e442b944ef89de 0x1b3c24186668f33 0x1e7631e80128f37) (w 0x4a30dc61b0025 0x1864009462b8c56 0x1e7e08381090c33 0x1e861ec83d505a9)) (q (w 0x18243d1c47f0bf5 0x137625784dc8f4b 0x18be16a862f0025 0x126a3d3c22904ed) (w 0x146a3d4c415082e 0x11ec38e451b8ada 0x12cc2ae47ab8dbe 0x1a5a27fc4ff088e))) (q (q (w 0x120c2fd477d8efa 0x185400947ad8be2 0x138625984e08c2b 0x15d23d7c3cf05a9) (w 0x12c426145758aee 0x130e3ab86d08963 0x189636a86250381 0x12723abc501058d)) (q (w 0x7023d8c415082e 0x1a3a31ec7090c7a 0x182a3d9c67f08f6 0x1d823dac5fb08f6) (w 0x12b426747b7871a 0x3340a944ad835a 0x114a3dcc119099f 0x1ef620887bb882e)))) (q (q (q (w 0x1efe13f804704f9 0x19a23e0c73b0a55 0x118c22947c38906 0x1f1e2be85108f8b) (w 0x15dc28f47c98a56 0x1f36231848c8f97 0xc743e7c5150981 0x11ec36a47d18296)) (q (w 0xa242f547d38e0a 0xa2434647d58516 0xa5432d47d78bce 0x1cd40a547d98b9e) (w 0x184630880128fb7 0x28c1b081330175 0x188631080128177 0x1f76208841708a1))) (q (q (w 0x1b823efc4af0aad 0x1f862ef86f9076e 0xad22bec57d0a8d 0x1d242a347e3842e) (w 0x151a3f2c4310886 0x6ec13745478e56 0xc2c17f47e7836a 0xac23f4c3a50752)) (q (w 0x15f42b947eb8f1a 0x90c124827e8fdb 0x1fc627a82b08fdf 0x83a3f9c56f0949) (w 0x46c30d47f583c6 0x82c3a282b28fef 0x129c25280048ff3 0x129e2ba8554894b)))))) (q (q (q (q (q (w 0x13ac3fdc57709b5 0x1ff63b782b089d7 0x19623ffc76f04f1 0x13c232cc68f03c6) (w 0xa5434d44b38966 0x2006144869489e3 0x13ea288c7490a21 0xad4257c557095e)) (q (w 0xf2e1e587ae8aaf 0x13b42a5c5590a95 0x1d260f1843289db 0x13b621984ed04f1) (w 0x82a3d7c5770a91 0x1fec2a4474b8e96 0x1fee1af84a08a93 0xbdc280856f0a15))) (q (q (w 0x85c2ce450b858e 0x201610c88038caa 0x125a401c7211005 0x10e422248078872) (w 0x202e1e282d49013 0xb52406c28f0ba9 0x60c1fd435b86b6 0x20461c482d4901f)) (q (w 0x9c2409c22904bd 0x78c33c4815836a 0x12341268474902f 0x202e1e1880a88eb) (w 0x89611381b50449 0x4a113c4590919 0x15cc24b45a98b52 0x1fcc28044b5896a)))) (q (q (q (w 0x11da280c2c7000a 0x4a3f9c49904a2 0x1c40aa41af835e 0x206e119825e9033) (w 0x20761fe830f07f1 0xfe240fc2330505 0x176a410c3fb05ce 0x552411c6cf01f6)) (q (w 0xfba412c0710312 0x14cc2ad478f8f1e 0x20a61af8450904f 0x127a415c1870f71) (w 0x76c246482d878e 0x18fc02e858883b7 0xea418583a4905f 0x20c606181468617))) (q (q (w 0x12f2419c23308ad 0x1e5c0a445778aee 0x20c43cb8278906b 0x80c24d483781ee) (w 0xe8c02482fe9073 0xa541584049874a 0xfe40c7833e9077 0x20f616782cb07ee)) (q (w 0x147241fc12104fd 0x10ba25ac397096a 0x15dc28f48418872 0xe2c1c282d48a3f) (w 0x20461c188108aef 0x210e17980f90735 0x524422c73f07e5 0x212607b8146908f))))) (q (q (q (q (w 0xfba425c3af0735 0xad2426c3990f26 0x209c298484f8e42 0x209e11984528a63) (w 0x53a428c10d02a9 0xc62429c071030a 0x52a42ac3f30f92 0x51a42bc31b0f9e)) (q (w 0xa7c2e74859908a 0x142628482c690b7 0x173a42ec78d092d 0x1cfc0a3485f876e) (w 0x2186398883a8e7f 0xfb2431c28f04ed 0x1d7a432c4410a62 0x21a6228886788ca))) (q (q (w 0x16aa435c32b0889 0xa04320486d84d2 0xde4436863e90df 0x141628282c690db) (w 0x21c622980af0691 0x21ce22084a70921 0x9ea43ac4630935 0x1f643214877820a)) (q (w 0x21ee1fb83db10f3 0xc3c1fc818310f1 0x63c2c3487990f6 0x21ee190832f07f6) (w 0xb1a43ec2690721 0x91c23b45078a0e 0xfc2123c45108ae 0x216c32047c98f92)))) (q (q (q (w 0xfca42dc10501f2 0x14cc29147898f12 0x14ce09283a88a47 0x1476158872b0a39) (w 0x196a395c3d50935 0x21fe1d583af0936 0x55a440c7a10935 0x16aa441c1530082)) (q (w 0x17c0a44885871a 0x8ee0d2823a910f 0x1012239c41708e5 0x68c0f54405834e) (w 0x11c620b847083d7 0x1daa11cc1a50471 0x105c23b476b882e 0x10fe20a843e88ef))) (q (q (w 0x1fca215c4130855 0xae417d47f386be 0xbe615c82f885f7 0x109217bc2b905ed) (w 0x103c23044258816 0x8ae0ce822a88c3 0x7120f3c19b03cd 0x67c20141c58332)) (q (w 0x100e0ce84c6833f 0x12263c3d71079 0x12ac00244a98952 0x12ae26481ac800b) (w 0x6b2264c4cb0359 0x140c16341ad899a 0x132e2b28484858f 0x1212266c5690909))))))) (q (q (q (q (q (q (w 0x15b425c44858ad6 0x12de2ac84b68973 0x1342281c56f0a6d 0x15c429c44d18ade) (w 0x14362b8850c8a6f 0xb1a255c5710955 0x159c28242c78ae2 0x13262a884c88a0b)) (q (w 0x141a254c5290951 0x13cc26b45078a52 0x139e27984e689af 0x4a002c4f30009) (w 0x6cc00941a18342 0x69e0d380128367 0x4a0d1c1a30025 0x6c400941a5834a))) (q (q (w 0x13ce30e80128363 0x4a294c62d0025 0x18dc00945398bda 0x156631a80128aa3) (w 0x4a2b2c5cd0025 0x161400945678c62 0x2e00581c08027 0x702007c00f0381)) (q (w 0xaf40cf40118022 0x1044202419f8812 0x101620b87f28383 0x218a2b4c15d106d) (w 0x2c0d2456b81f6 0xa24158456d801e 0x15c600f80da8adf 0xab22c2c2950c85)))) (q (q (q (w 0x7dc0f545cd83ee 0x187614185ed84fe 0x1112316c00d015a 0xa2c318c2b3095e) (w 0x161c02f86468c6b 0x52c42485cf031e 0x20a231bc15b0186 0xd5c22b47f386aa)) (q (w 0x1f3c0a4482988a6 0x123241ec31f106f 0x1112431c75f0832 0x1fca38fc5530e3e) (w 0x22261ac835f10c6 0x194443188110ebd 0x218e32882d510ce 0x219e32882d510d2))) (q (q (w 0x10fa434c51f0739 0x1cac445c49f0406 0x10e41db84b48e57 0x173c32d86430faa) (w 0x1954263872b0c82 0xbcc241863f0466 0x222432486530c8e 0xd5c32588631052)) (q (w 0x219c1a0834506a6 0x21021abc65105aa 0x1c8422244c78fda 0xa4e14984ac90c7) (w 0xe6a433c7d90565 0xedc07d84970f32 0xec09d4889851e 0x69a01dc10902aa))))) (q (q (q (q (w 0x1d0a446c0d701aa 0x1112210c4230842 0x1c842bc832f0fbe 0x21e40c484970b0e) (w 0x217c211c81d091e 0x125a3a1c81d0306 0x210c3c885730b0a 0xeac21c84230bde)) (q (w 0x108e32a83db0b9e 0x17c18d87c70e3d 0x195421c87430bde 0xfdc190833b0b0e) (w 0x10ba211c2f30846 0x15cc123857d0802 0x1f6425a84970682 0xb3c32883ab07b6))) (q (q (w 0x108c1ab4585891e 0x190a211c6470ca6 0x2e22c2c4390b0a 0x4ec09f80a1049e) (w 0x1429e40a182a6 0x19405f824f833e 0x5240a3884100d6 0x149429084c50a96)) (q (w 0xedc07c884302ba 0x63c1fd406585e6 0x215a38fc3db0676 0x1c7c2c3805f02c6) (w 0x1942e783db10f6 0xe342d586490186 0x112430786450ebe 0x19632982f30caa)))) (q (q (q (w 0x15ea3a1c04303d5 0xa540b7849710c2 0x16141c685ab0c86 0x16163298439076e) (w 0x1c8414a816f0c61 0xfec190833b0c86 0x18c2421c6530872 0x1c8414a8857865e)) (q (w 0x56c0c486430b0e 0x1d7c421888490bf 0x195421183570b0a 0xbcc32a843910be) (w 0x108c03285ef0ca6 0x5dc31a458586ae 0x42c32086430e42 0x19541c685ab0142))) (q (q (w 0xc4c3af85870306 0x21ec0c1871f07f6 0x17bc2c285cf07b6 0x108c1ab82cf00ca) (w 0x19632986550872 0x191a211c28b0e59 0x12ec3f8406580ca 0x18d641a82788b0b)) (q (w 0x3c008800b0c21 0x20d61a084548c23 0x216c421c585028d 0x190c0ad82850186) (w 0x1114197864690b7 0x1c8415984fb0fbe 0x216c2f781890b0e 0xe340ad85ab0c86)))))) (q (q (q (q (q (w 0xa1432a83f707f6 0x21d424f84370622 0xf64324875f08c6 0x1961ab80650cb6) (w 0x17c19788370635 0xa2c08b8640906f 0x216e41d82b10b9e 0x20c43ec810d0bdd)) (q (w 0x218607881770566 0x20740ad818d10cd 0x131443085ab071a 0x10e4222855d0e62) (w 0x161c1d386551006 0x194c190833b0612 0x216a184c65b078a 0x3c441884bb09ea))) (q (q (w 0x173c42f864690c3 0x21841d3485f8306 0x124c22c845090c3 0x63c42087d90802) (w 0x12f42c387af0aea 0xc2c0788831106e 0xc2e32d843902b6 0x17b611985ed103d)) (q (w 0x124c28183510ead 0x67c16c828b092e 0x15d428d884106de 0x18dc25e84bf0f5e) (w 0x10e418086450c9e 0x17b432042d98186 0xc2c1a083a105b2 0x218417882fd0c8e)))) (q (q (q (w 0x120c31f885f0bde 0x194c22486550872 0xdc41fd815b0cb6 0xe342d583c507ee) (w 0xf14321830907ee 0x56c2c2883085b3 0x48413182a48613 0x120c31f83090bde)) (q (w 0x3c41c685ab0c86 0xfec1fb8285025e 0xc4421e849f074e 0xb6443a8463061a) (w 0x192c1e2875f0c92 0xac2032c35700ca 0xbcc25a42d98e62 0x11fc32443098872))) (q (q (w 0x147c1cc430b8cae 0x1104288831886af 0xe86039815686df 0x126a25ac4390881) (w 0x3c41d344bf9116 0x13fc15a450385e2 0x3e41db83988a37 0x4fc05180b88bdb)) (q (w 0x194430845ef8282 0xf7c1f082d48c23 0x20de21c84908c6f 0xcc00b809d049d) (w 0xc6c1cd8397085e 0x1f1c3c8857d0632 0x5e17983ed0a56 0xc7418c803505f5))))) (q (q (q (q (w 0xc1c181842e806b 0x93e16c8534813b 0x7aa181c1cb04bd 0x9fa183c283053a) (w 0x11da42fc4550932 0x1e2c0a3447784a2 0xe9c056834a90c3 0x2be057862c90cf)) (q (w 0xe9a316c7df10c5 0x3405682ff85fe 0xc6a431c0490696 0xd5c0a348798f9e) (w 0xf441e682d486af 0xc6c2888444879b 0xfc43bb849687a3 0x8ea3bbc3bd051e))) (q (q (w 0x35c0e5825f0486 0xe3c1c382d48477 0x11d61af8474870f 0x1c961ac830f0e49) (w 0xac2433c8670745 0x4441d2487b8516 0x221614582b2874b 0x1842445c23104bd)) (q (w 0x213c321488f84ce 0xa841518610909f 0x10f621e84a09123 0xec42e78891093d) (w 0x1fac24a48918756 0x224e213848c8fd7 0x2196195843910c9 0x5a28ec28b0a39)))) (q (q (q (w 0x19541d7832b0872 0x183c224865306e2 0x193432d830b0c8a 0xac43c183f2802f) (w 0x1c8c1b48396912b 0xfb429587c70f22 0x195444888978656 0x225c32a44298852)) (q (w 0x192432982f306e2 0x80c24f48918c9a 0x22441d5887f1133 0x18fc13182670c22) (w 0x5c23186490906 0x5e326875f0616 0x10e444b836506dd 0xbcc20f86550656))) (q (q (w 0x8cc39b436f875e 0xa2c3c886410736 0xfbc3f5852b050a 0x16ac321837902f6) (w 0xc2c246845904d2 0x18fc1b783af0ebe 0xbcc32d86490906 0x21b4214436f8ca6)) (q (w 0x118c24686490906 0xc2c179801706de 0x5e329864d0ebe 0x150423082c50849) (w 0x7bc26484ab0abe 0x124424b81d30482 0x14b43ef8575088a 0x10e443283ed0a5e)))))))) (q (q (q (q (q (q (q (w 0xdc424384490656 0xc2c307864f0caa 0x1d7c32686530cb6 0x6540a6886e858b) (w 0x200c04780950512 0x1c9410282ef0b9e 0x127c24e83cb07a6 0xad41588211050a)) (q (w 0x1db41f785350e62 0x16ac321861102f6 0x118c131826904ce 0x1924241863f058a) (w 0x192c326875f0ca2 0x6561b8830b002e 0x19040bd828b1129 0x9a411985ab0c86))) (q (q (w 0x122c3af830b08aa 0x1924241863f06e2 0xb16326832b0ebe 0x10c414582f503cd) (w 0x1cc42be82b11082 0x14ec29a852b033e 0x142428383f309ae 0x184416e817b03da)) (q (w 0x99c2d583910c86 0x1914327826304d2 0xeec1dc83710892 0x65432484830c7e) (w 0x1934195875f0616 0xb141a986530872 0xb163c0854c83cf 0x195217ac17b07e5)))) (q (q (q (w 0x223a0f3c65b03ce 0x1924241863f04c6 0x118c43a849f0406 0x1d7c0ca83ab03ce) (w 0xde417a41958616 0x79e13485ab0c86 0x190417ac23304fd 0xac442d82850516)) (q (w 0x190c29a817b0e62 0x1d7c13481e70b56 0x120c31f832b0616 0x79e32a865b0c92) (w 0x18441e5889910e9 0x120c31f8263084e 0x118c24681db0c92 0x5c325819503ce))) (q (q (w 0x19343af830b0ca2 0x119c1178454802f 0x79e4388450832b 0xc2c00b842700c9) (w 0x146418e422f8ebe 0x190c3ec87ea86df 0xa440ad87ea8853 0x7b419e84ab07fa)) (q (w 0x99c30886430e42 0x120c212863f0a82 0x1f7c22281d30c92 0x10e443984910af2) (w 0x121c307864f0ca6 0x119c22c865b05ba 0x1941c4822f091a 0x74e00b875f0616))))) (q (q (q (q (w 0xff40ad818f0851 0x74c190832f0b0e 0x8bc24684590cb6 0xc2c00b80650712) (w 0x56c42741d38ebe 0x74e0e9865483db 0xfdc1fc833d03d9 0xcf431684fa83db)) (q (w 0x1f6a0f6c3f703da 0x10e40f6422f8186 0x19541fb83210ca6 0xe2432d81d30756) (w 0x1d7c00b830b00ca 0x74c231889283a7 0xc2c00b80650712 0xf341d340178ebe))) (q (q (w 0x87410f84ac80cb 0x141c2b0846083a7 0x1244120834f03db 0x1ccc29a421d892e) (w 0x8e612282388483 0x10ba185c28b0929 0xd1c1d242f785ee 0xe96167843e869f)) (q (w 0x9e2214c0d502a5 0x5c323449189de 0x13261af82d4802f 0xfec26bc3890f41) (w 0x3440ab44ef87fa 0x158607d83988abf 0x18522bcc4790ce9 0xd941f94587820e)))) (q (q (q (w 0x146429a85ab863a 0x183e19784448b9f 0x18461d787851109 0x197a2c3c1090b0d) (w 0x5cc32f462d82ee 0x12bc40446418ba2 0x7c60f884968c87 0xac2323c7450415)) (q (w 0x1ffc442464b8522 0x40c254464d8516 0xf5c16a40ff81fe 0xa1c158410387b6) (w 0xa0412282828c9f 0x440078614848b 0x197a328c00b0cda 0xd4c1a4465382f6))) (q (q (w 0x19560be865e86a7 0x42c32dc18302a9 0x47408c86148e6f 0x194633686508ebf) (w 0x28e09f80a30281 0x1f660fe81ff0941 0x1fae14080ab04f9 0x1232427c0f90291)) (q (w 0x7c0d2447588ea 0x1384105485b814e 0x20240f1874a90cb 0x21b63ff82b28e97) (w 0x190e11086431109 0x822437c5490865 0x3543bd47458e8a 0xc1c13f487181ae)))))) (q (q (q (q (q (w 0xd2c1aa83a6860f 0x3406d45338a66 0x21c40ac40db800e 0x21fe231882690e7) (w 0x223e030806f0b05 0x223c2fc805d0b21 0x22461978446911f 0x1762449c2190fb5)) (q (w 0x225633e85f901ee 0x1a2c30380f70bc9 0x22661de83ee912f 0xc6a44dc2190aad) (w 0x1bc2fa489d8656 0x2c30c489f8d2a 0xa0a30cc687001e 0x4430c48a18242))) (q (q (w 0x2c00785388c33 0x144418d48a38c06 0x180c00888a28a23 0x3c008861a9147) (w 0x186a452c69d0016 0xe82453c119023a 0xd541a448a9830a 0x1fee3fd84729157)) (q (w 0x1072456c0ab04bd 0x1fec23848af8382 0xcb419c86c688e3 0xebc1d885ea865b) (w 0x22c60c381568ff7 0xc6229ec53d033d 0xc4c0a048b385e6 0xa0245ac3db07f6)))) (q (q (q (w 0x1d40ac48b78242 0x17741de86ec9173 0x10c14047fb8ff6 0xf9245dc11d02aa) (w 0x9fa1f2c3f9103a 0x127242dc15510b6 0x22ec42d48bd88c6 0x22ee18a843e90b7)) (q (w 0x1f8241ac4591069 0x100421847e18ff6 0x22fe21c86048ff7 0x22ee24e88bb093d) (w 0x230619d833d05a9 0xc3c3d083cb07c5 0x17c21afc35f0c6e 0x17ec3da848304d2))) (q (q (w 0x230e19583f087c7 0x1282462c02d01dd 0x17f21afc49d06be 0xbcc1cd48c785e6) (w 0x232e150849e9193 0x8aa176c2ed0855 0x135427281c50356 0x9e400a809b0952)) (q (w 0x13a4104820b04ea 0x78c15784f50e76 0x82c0198278802b 0x13d4019c73b09d2) (w 0x560f182af002a 0x10c2019c1e30065 0xeac25041ab83c6 0xaa40dd82aa89cb))))) (q (q (q (q (w 0xaae174842a8553 0xdee1bb837b0b75 0xdec2e383790ded 0x1b441c085b686f7) (w 0x35445684288703 0xfe417484c88857 0xcfa264c3fd103a 0x1b72165c2cb059e)) (q (w 0x1c421c0c37b0702 0xde435d481d85e6 0xde42e048ad8b6a 0xde437a48cd8de2) (w 0x10fc25148cf8b8a 0x71221fc2cf07aa 0x150426882c70006 0x102c0e884250a7e))) (q (q (w 0x19c419586628007 0x14fe1e4874689a3 0xfca2a0c06f0cc5 0xc441ad47478656) (w 0xb9c392835f093e 0x334067861485cf 0xb24167839086bf 0xd7e068835e8723)) (q (w 0x22a22b6c0110ad9 0x1f7412348a9819e 0x8ee004823a848f 0x13220f6c40f03d9) (w 0x1a1c30c440f8826 0x18663c083ee8993 0x201a3eec2f31111 0x10a2296c52d0aea)))) (q (q (q (w 0x10e421848d1820e 0x23560b885d491a7 0x54a46bc10902a9 0x16c03e48d981a2) (w 0x209401e808c80b7 0xcbc35f407d80e2 0xbcc1ce48db8b2e 0x237e179843491bb)) (q (w 0x125243cc2f310f1 0x9fa470c5ed0f32 0x440d348e3814a 0x2396208800b001e) (w 0x682116c22d0ad9 0x23a600788e78022 0x23ae2cf832f0d91 0x23b62f483b70dd5))) (q (q (w 0x3ce07a80f30009 0xe9a07ac52d1185 0x129c404452d822e 0xa6c11644a7900e) (w 0x9f2477c2830502 0x11c424e48f18466 0x1276197880888e3 0x22ec23883a508e5)) (q (w 0x11c610d8582874b 0x11ce1cc88350929 0x20d6131826711c9 0x1702479c29904fd) (w 0x136415748f58872 0x23e61b6814a91ef 0x127a47dc0af08a9 0x2c2b348399072))))))) (q (q (q (q (q (q (w 0x23f637d8011001e 0x23fe008800b0345 0x44007800b0c41 0x3dc2ee46c38d86) (w 0x78c43787629203 0x13b60f184ec90df 0x1b22480c1051201 0x3042db490380c2)) (q (w 0x78c33740c18196 0x4142e549058cba 0x3e42e9490781f6 0x16b406186649213) (w 0x1d443ad40c18182 0x3c009490b8416 0x82c28b831a921b 0x243e17884328a2f))) (q (q (w 0x1d06461806f0e81 0x54a488c06f063d 0x8641594913803e 0x245e0e88424922b) (w 0x158a48cc06f0d7d 0x8fc115846109ce 0x120424186da8457 0xbac042802e88c3)) (q (w 0x105c209848c805f 0x201439086a08827 0x158e42e84e289cf 0x15da402c1d70445) (w 0x217636a85db07b6 0x238614a83b711c1 0x1dd248dc23308a9 0x6ec40a4775830e)))) (q (q (q (w 0x1246248839a902b 0x97a48ec47b0d9d 0xee4283491f8f4e 0xa4614882929243) (w 0x1422149c85b02a5 0x248242dc3bb0772 0xb8c1f949218776 0x142a220c3350882)) (q (w 0xebc1dd83b90656 0x1e0440388090882 0x13ec27e85750fbe 0x142e21c82b309ee) (w 0x110c0ef845d0841 0x10c404e8493051a 0x13ec2be85750fbe 0x138c2b184f509ee))) (q (q (w 0x1dea04ec4390516 0x14409c41df821e 0x10861d783f0851b 0x2062218c1050bf5) (w 0x140c21a445d8212 0x158e274857d04f2 0x2302080c1010949 0x15dc1fe83f907ae)) (q (w 0x164c2ed84a58e3e 0x5ac0b4815f0da2 0x5942db86d502b6 0x3c432d88229033) (w 0x248e11088909047 0x249622b88290691 0x11ce2ba87cb08e5 0xff2210c3390841))))) (q (q (q (q (w 0xa8c31249279182 0x10dc27249298542 0x1f7c3c0844507e2 0x1582272c4fb09fa) (w 0x13c103492b8762 0x81e1ae8140809f 0xfe41fd83851181 0x24be231849e925b)) (q (w 0x13a4104825504e9 0x13d427142558e76 0x1b62271c28b04aa 0x78c27189318432) (w 0x1924332867f0dae 0x1b5a499c6970dbe 0x3f4080493583c6 0x4061e2881081fb))) (q (q (w 0xfec1fe83db1021 0x95427a82ae926f 0x95636b81e31262 0x95433f49398cca) (w 0x95634b86490cca 0x6ac0bd86190a99 0xdc41c386d70b6e 0x109c0f3848d0802)) (q (w 0xf7c31b83e107a6 0x22f449784370756 0x118436886d508c6 0x1d8414485db050a) (w 0x199433f869704aa 0x12a212ac9330c92 0x1092031c06900c6 0x7cc222844305c2)))) (q (q (q (w 0x3042fd406983de 0x24bc1ee85da83e7 0x24e41efc2850512 0x199433f84610d2e) (w 0x1d8412a89330c92 0x128c23780b884ab 0x22d418983110146 0xfe4408838d0706)) (q (w 0x176c1ee8183126e 0x28e36a82850512 0x82a1f0c7a107f1 0x41423944258ea2) (w 0xbcc2484619875e 0x1b5c49880149267 0xa2c12986230d56 0x192412a84490cfe))) (q (q (w 0x11e436d49398dbe 0x1b7249cc6dd1272 0x186249dc6db08f2 0x16da30cc1050f4e) (w 0x142c21947a784d2 0x15f40f184390066 0xa2c10c82b309ea 0x27e04f822a8067)) (q (w 0x1e9a285c1e304e9 0xcc36b47a782f6 0x1b4c35586490db2 0x1a5c36f86d10cfe) (w 0x1a5c12a89390f4e 0xcac27247a78da2 0x18435d44e5856a 0x24f6399854e9273)))))) (q (q (q (q (q (w 0x24fe10c84790029 0x9ea237c46f1175 0x1dea409c0f11026 0x1de40ab88a90082) (w 0x2506068825311a2 0x1b6435d821909c9 0x10ec1a6850089cb 0x230c1f9809b05c6)) (q (w 0x9d413c8447088a 0x1b427487df0f02 0x13d427d84fd00ce 0x86419582b30ff2) (w 0x1aac14286d90d76 0x19240f186230da6 0x1a5c36886d70cfe 0x1a5c368864909ca))) (q (q (w 0x25042c9434d8f4e 0x5f42fd85db0b6e 0x56c0b5817502f6 0x1a5c12a86d1069a) (w 0x10ee037875a869b 0x219a239c3b708e5 0x12842368437121e 0x1d22272c3c7105a)) (q (w 0x24fc36b450185e6 0x94c31186ab0c92 0x1b6433f828b04aa 0x164a3a4c6dd0d2e) (w 0x16403081550312 0xa2c32687f901e2 0x1d263a486de8f4f 0x10c63d384310c99)))) (q (q (q (w 0xcec326c81107f1 0x1aec49a84308f4f 0x1b3c36c86490432 0x1a5c33f86df069a) (w 0xfec08083fc8863 0x20441e183f88203 0x624080833b1182 0x112c11541018b26)) (q (w 0x3dc42482770132 0xf042c981890bf6 0xc84170832f07f6 0x110c1d58351060a) (w 0x1f7c40384931012 0x13ec25d84e90aea 0x1aac44284f509ee 0xfa412a82530da6))) (q (q (w 0x1aec1ca84870516 0x1d2421886d70872 0x1b7c33f8697069a 0x1e9c1fd40998db2) (w 0x26410c86488457 0x140204cc6d90d2e 0xf742508437127a 0x24fc14282890bb6)) (q (w 0x1b6432486d70d76 0x94c31186ab0dba 0x2641a6869704aa 0x9e2182c67f0d9e) (w 0x1bc27485fb1046 0xacc3fc84f500b2 0x17ec037890a8783 0x78c35d83c10146))))) (q (q (q (q (w 0x19fc18286490dae 0x1b3c04c834d0d2e 0xc1649886488147 0x28e05183c18d2e) (w 0x1d8c21983170889 0x13ec39d857d0fbe 0x128421b82b509ea 0x78c35d893f050a)) (q (w 0x1aac32486d90dae 0x954129867f0c46 0x2641a680a3078e 0x24b2218c6970dba) (w 0xc14218444b8322 0x4042fd44318d2e 0x40636a806f00c2 0xa141ef87af09c9))) (q (q (w 0x4043b187f909b6 0x192436b81e30d76 0x2641a686970cfe 0x1a5c18284310146) (w 0x28e0bb85b68133 0x78c3b184eb04f1 0x24e43a586d68203 0xfec19086df0cfe)) (q (w 0xd3404c864902b6 0xe340518592860b 0x56c1fc86d50456 0x164c46087748147) (w 0xb540b781730b6e 0xf241e183c50bb6 0x8ae40c85fb0daa 0x3b445a89290609)))) (q (q (q (w 0x164c0b985db04ca 0xfe436a844b0aee 0x192436c821902b6 0x95434b834d0132) (w 0x21c41d0877a860b 0x164c2ed803b11a2 0xe4c0bb816f06ba 0xfe405183050b6e)) (q (w 0x56c1a682551042 0x26434b88190bf6 0xb5417580ee8147 0xf5c1ed813307fa) (w 0xc1636a85db10ba 0x70c36c821911ed 0x4ac14481290856 0x22c402c8649060a))) (q (q (w 0x19fc06887791106 0x17ec0ad825504a6 0xd3404c822b1032 0x27436b41298d2e) (w 0x100432486d90432 0x1b7423c86db048e 0x1b7c1a488c1126e 0x176c1ee88d107ae)) (q (w 0x16dc0bb816f0b26 0x1aac051822b0252 0x19fc31186d50da6 0x17ec0ad834d04aa) (w 0x26604c86971032 0x27610b80610415 0x28e23d847f0e31 0x4a614b829b0ca1))))))))) (q (q (q (q (q (q (q (q (w 0xc72115c47b0d95 0x11ec2d0424786ca 0x9fc2e68282860b 0x52c3a8820e869b) (w 0xfbc1b5873e86bb 0xd9c1ab43c3909a 0xc721abc3c306c6 0x13143e383c391f2)) (q (w 0x1f421e2c5350a56 0xf141f9836706ca 0x85c02e8772878b 0x1644195859c87bf) (w 0x120c338432d865a 0x139624185ac8863 0x169a2bbc5410be1 0x52a062c0c1018a))) (q (q (w 0x1b4e06185cd80de 0x79a36ec00f11fd 0x1cc43f1473f88c6 0x1d4625784428e93) (w 0x1efc0f547798e9a 0x1843fc47a784fa 0x11fc36447bf842e 0x208e10c886a8fa3)) (q (w 0x20b634a80610b19 0x213641185311185 0x13d439d82590419 0x179414a871690cf) (w 0x220e3c1874c90d7 0x4141ab48b59186 0x23fe241865c86af 0x242e35e80fb0bb1)))) (q (q (q (w 0x164a487c47b0bd1 0x13d43a64305860a 0x51c496c4bb1253 0x24d644183ee9263) (w 0x249249cc4830cc5 0x44c0ef493d834e 0x28e051893a83bf 0x21aa49dc055027d)) (q (w 0x176a435c2b10e9a 0x8b4479490f921e 0x4448648f3801e 0x15c09d490d8016) (w 0x24ee151893a927f 0x2d605a82a10279 0xbe209ec6590e1d 0x219c3ed40398072))) (q (q (w 0x11e436442f9856a 0x66c0cc820e8cb3 0xadc15c883c90cf 0x23fe47f80989283) (w 0x1b624a1c1cb034d 0x251e33889458906 0xd861ac836101dd 0x25260678073029d)) (q (w 0x252e36284390d8d 0x15924a6c7250275 0x253e007800b0022 0xa8615182a10991) (w 0x1562264c10910a5 0x214e007800b0022 0x25461d584371099 0x1a5a43bc1e310ed))))) (q (q (q (q (w 0x1b724a9c6a508f6 0x44492495583ea 0x78c38749578ada 0x1e2c42749598d1e) (w 0x11c4303478b8762 0x213e2b6892488e3 0x256e33e87630d89 0x257634581e30e15)) (q (w 0x257e33e806f0be5 0x25862e1817b0d41 0x258e0b581670b61 0x25960b5817b0b4d) (w 0x4600888e5109d 0x213e23d80c30b8d 0x2112429c6ff10a5 0x166448649678656))) (q (q (w 0x1a5c13387588b33 0x16d444a8830921b 0x1c5c1de85e4912b 0x17241bc86de92d3) (w 0x8ae11586ba92d7 0x1b3248ec91d0dd5 0x1d5436c496d9296 0x170c0b885e48eab)) (q (w 0x1b344a5849682e3 0x25c6078883092df 0x147e0a4851f1191 0x206a4b9c56d0f89) (w 0x4143764975803e 0x196436549778d22 0x3c00588e68cb3 0x212439785dc801f)))) (q (q (q (w 0x117e22f820a9093 0x1b62473c5e1129d 0x5524a7c5c306f2 0xe824bcc071023e) (w 0x46c21443a181ae 0x240e481859e92f7 0x312017c01b005d 0xa7c15040c584a6)) (q (w 0x11760c0845c8543 0x1caa053c0a711c5 0x8dc47d43d587aa 0x12960c584a4846f) (w 0x1a21efc16907bd 0x11a41ea40698352 0x5860b0878a8353 0xf5606b80d50345))) (q (q (w 0xd2c1aa82cf05fd 0x7d40f542ff8fd2 0xbec28684d283eb 0xd2e1e381e685f7) (w 0x81e1eb820707f1 0xfea1aac32f0e95 0xd2c3d4472b878e 0x1a0a1a5c41705a6)) (q (w 0x13a1bbc67f06ee 0x86c1aa404f886e 0x134c00081c48cff 0x60ce84ab0806) (w 0x4204840d0355 0x83c0f7823d039e 0x78c3b1887704f2 0x13043ca87af09ba)))))) (q (q (q (q (q (w 0x18120cec105097a 0x22542fc41cf8eca 0x230c3c988c883df 0x241c48085fc841f) (w 0x100e0308762847b 0x1026037819d0875 0x12ae4b189650be9 0x16ba0bcc1790b19)) (q (w 0x10a2269c67902f6 0x6143dc47658302 0x1e4e19588b28f17 0x21de140829d11e5) (w 0x23ca146c18b0519 0xa4a0f4c87703d2 0x225614f88778216 0xa0413f82310345))) (q (q (w 0x464085856484ff 0x1d163a282b28acb 0x111a441c88307e5 0x122610c84891136) (w 0x4e20bcc1790b61 0x237434a489b8316 0x9e246ec69f0d32 0x5fc46c48e3827a)) (q (w 0x12c006853291e7 0x9e213fc8b704fe 0x2b422b45338512 0x5ec2bf44578156) (w 0x5ac34e48fb82fa 0x13f415849018c06 0xc1e1188306920f 0x9c21d1c2fd0745)))) (q (q (q (w 0x6840d2825f01a2 0xe9a0d7c1b3035e 0x13624bec2fd024a 0x12226cc74d0432) (w 0x86422143a38746 0x26060e1841c92ff 0x19fa062c0c503e5 0x5cc2bf41f380c2)) (q (w 0xb3c1a280488cff 0x5bc0bb85808093 0x19fe33f85a48b03 0x260e2ce81770b85) (w 0x201a4c2c0db02b1 0x6e41364987852a 0x10e4219426d837e 0x1b644c386de8867))) (q (q (w 0xfe24c4c5db0dae 0x33c458498b830e 0x1624321865c931b 0x264608e8824931f) (w 0x174a2c0c5810cfd 0x9e233fc5af02de 0x78c28b47fd8ffa 0x10e43ee499385e6)) (q (w 0x1a6434f86950d4e 0x1c123eec6a10baa 0x1444404499588fa 0x138e0f184e28a23) (w 0x265e378816b0d3d 0x18124ccc17d0b35 0x5bc2f14997932e 0x5bc2ee499b8b82))))) (q (q (q (q (w 0x5742fa499d8b72 0x16920aec5d50b62 0xa3c248499f82ca 0x17024d0c2f301f6) (w 0x1bc24d1c69f02f6 0x5dc2cb49999332 0x18aa47dc8fb0b76 0x4f449949a582f6)) (q (w 0x12ec21d49338e1e 0x21ea4d3c01709ea 0x5a3b7c2770ede 0x1e6446449a980de) (w 0x1e5430c4799900e 0x181a4d5c4bd0c33 0x57c4cf48bf917e 0x26b60308012933f))) (q (q (w 0x1b9a4d7c4390a01 0x21024d8c6bd0656 0xa243df49b385e6 0xcf40c883fc936b) (w 0x268e4d186f08323 0x26de07d82890921 0x181a244c4891105 0xaba441c5f90656)) (q (w 0x109c3d049b98432 0x23ec0bc869a9377 0x1d4e3a986a082f3 0x172a4b0c32b12c1) (w 0x5744cf85a702de 0x1e363c6891482bb 0x68a3b4c7690c39 0x23c417a8047021e)))) (q (q (q (w 0x26f608781a6933f 0x201a4dfc45d0b51 0x44c4de47ed8fda 0x1e363c68806937b) (w 0x4e24e0c88f0415 0x6241fe413981c6 0x12e427c49c3867a 0x1bdc0b5860a8973)) (q (w 0x19a40b585f089f3 0x231e4638604938b 0x23c24b9c8e512e5 0x2452023c2f5008e) (w 0x120438c49c78e4e 0x15e4339447d88fa 0x3142f8447d88fa 0x119c4ab40c58182))) (q (q (w 0x3ec248446783ce 0x51c39789088903 0x15e602f814a8923 0x1a8a38cc42d0e19) (w 0x8843b949098432 0x13fc157495780be 0xabe10c848d083e 0xdf61be837f0a11)) (q (w 0x146a1bfc72710f5 0x171227fc48d083e 0x1bc117472784d2 0x19cc39389c98432) (w 0x1824364871308c2 0x59439349cb8db6 0x182423086731396 0x195a393c6a3002e))))))) (q (q (q (q (q (q (w 0x13d43e3831d1206 0x1e41978221056a 0x1e635186c90e26 0x6244e183a105b5) (w 0x167c0bb807885b7 0x1a8c39382d705b6 0x118433982690b8a 0x7044c0820c80f3)) (q (w 0x1f8c03084f50e76 0x1e8423a41c182ee 0x167c0c489c307f2 0x1e432b82190382) (w 0x1c0435182690b8a 0x1c9c23086730e26 0xa5415740798d92 0x40c38d85e70d46))) (q (q (w 0x103c32b83210f42 0x1c040c483fd07f2 0x70621387270e26 0x9a428d81770b89) (w 0x167c11084610ce6 0x107c0e086a311d6 0xc6a03cc71300f2 0x1b24481820b0e32)) (q (w 0x1f7c22280170383 0x13d427d873b0f8e 0x23ac1108177056a 0xe342e287130b3e) (w 0x1e1a157c6a300f2 0x154414a842b0386 0x1c410c871b02de 0x195c27785e700b2)))) (q (q (q (w 0xe8419d871f02ae 0x171435182af0312 0x1c0403c838d1022 0x1c9c38984610ce6) (w 0x9e40f1870c80f3 0x195c48a84f509d2 0x4740b7868d0fae 0x117441285e701e2)) (q (w 0x35c06a85510e26 0x118433980d10b8a 0x70422242af8e4e 0x13ec39d87c70fbe) (w 0x167c11088eb09ea 0xb6e18884a08383 0x1c4c11081c10569 0x1714157859f02ee))) (q (q (w 0x1184339807901a2 0x28c35180170e4e 0x28c13488ce80f3 0x70603c84610ce6) (w 0x1b6a157c2850501 0x1f3c44e433b8382 0x11d607b8148881f 0x52a346c11711dd)) (q (w 0x1c3602e8425884a 0x1c66003800d01b1 0x5ec30480d10b89 0x1bd4230867302d6) (w 0x1b2238dc6a300f2 0x1e437a83f30656 0x195c35189090482 0x1b6c467871b0483))))) (q (q (q (q (w 0x19cc30480d100f2 0x1732393c71308c2 0x2f436487cf92ce 0x1c6c39381c10cae) (w 0x1b6c38980790dea 0x1d3425c80de8383 0x42c0c0815281bf 0xcec12087128973)) (q (w 0x41c45485508483 0x179c2cf84c911e6 0x5d40be86090b8a 0x704120816b02f6) (w 0x19cc03c86f50d46 0x21c0a0407988c2 0xfe405d80ee810f 0x4ec07580948177))) (q (q (w 0xfe44e181028383 0x144084813a8483 0x132614a89148677 0xe5a2a8c121074d) (w 0x294141459f875e 0x217c1a642318462 0x80404a4195832a 0x83400b45c583fa)) (q (w 0x18261e388628bcf 0x195e0c488c107f5 0xfe2339c1650da5 0xf82364c3dd031e) (w 0xfe21f0c1891386 0x1d6a36dc3dd0306 0xc6a37ac10510d2 0xeac28a83f70642)))) (q (q (q (w 0xbcc0a4851f0982 0x7a608e81e88a3f 0x124642484910d01 0x111228dc2190a35) (w 0x1f4435d47138442 0x1c9e0b288308e37 0x176221ec29d0879 0xa1414d82b102be)) (q (w 0x1f5e1b581468fa3 0x1ba6374847f0d9d 0x1dea288c2f30a21 0x1f8e454845d0f16) (w 0x20ac45489910ef5 0x5d40af86d10bf6 0x5bc2db86970132 0x20443b048498d2e))) (q (q (w 0x1c7c120887110bf 0x56c36a88250972 0x90642485db0132 0x17ea431c3db127d) (w 0x1a5c12088199032 0x90408588188483 0x21242ed86970132 0x16dc3f185fa8483)) (q (w 0x904368817b02d6 0x26434b88490bb6 0x1b440be86968483 0x2623f1c2410b26) (w 0x56c06781530216 0x17ec0b486969033 0x206612085931032 0x20642ed81730d2d)))))) (q (q (q (q (q (w 0x1a5a40cc2410b26 0x164c40c85b702ee 0x39401d48198482 0xa1425340e590ba) (w 0x1b6c43b86d70dbe 0xcbc07283f90756 0x192435d82170db2 0x77c3dc81530ef6)) (q (w 0x5a42db85db0bf6 0x26434b817702e6 0x9042c987e31032 0xebc1f740e582b6) (w 0x122c126826e83bf 0xe3e1c787608483 0x15c245c3870ec1 0x206639a81488fc7))) (q (q (w 0x4ea424c0811299 0x120c337485d8166 0xa7445e48698dae 0x21c621b84390dbe) (w 0x107c43887510569 0x3940ed848d0c4a 0xbe603782f890ef 0x88e0db81bb0445)) (q (w 0x199407282f90d75 0x7ac3a1898485f3 0x164c438860e919f 0x61c36c8869119e) (w 0x1d8435d82930312 0x95433284610502 0x10dc43a86de8527 0x230c41188090756)))) (q (q (q (w 0x1b6443486bb0656 0x1994230876101ca 0x1574149860f8da2 0x17ec07287330a6a) (w 0x1f7c307429385f2 0xacc27e878109f6 0x2622307c0e5050a 0x24dc1fd84ef0756)) (q (w 0xc8419785930312 0x1f32438c6d90daa 0x107c36f887509ae 0x11142238809086e) (w 0x1aec36c886910e2 0x13ec2ba87df0c1e 0x39414282b309ee 0x199423087610daa))) (q (q (w 0x21da223c2f90bf6 0xf6445d88110376 0x1b6436a892f08c6 0xa541db878c89af) (w 0x21a426b877f0c1f 0x11843b080e50db2 0x1e6c08585db0cca 0x95422382930242)) (q (w 0x1aea230c2f90bf6 0x39436c8869041e 0x1e6c23086d10762 0x3c408581210bb6) (w 0xbe42fd84470526 0xf0434b801704aa 0x1d340378646841f 0xe2c0c842558432))))) (q (q (q (q (w 0xa4e22587a10323 0x11ba17cc3b10735 0x11fc10743c18376 0x1186241820e888f) (w 0x11be1b983750a11 0x197a26bc37907e5 0x3ec17c46438c86 0x191e06287da85f3)) (q (w 0x214a2b7c15f0add 0x1b62332c299053a 0xedc2f147db88fe 0x57c2f448718e22) (w 0x21de072847b0d4a 0x177a45dc9630d35 0x86410444f189e2 0xaf421786b28413))) (q (q (w 0x12bc41148cf8572 0x48c05787e8895f 0x12bc48a40af801a 0x23160c588c4895f) (w 0x141a475c1831041 0x6341fd48ef864a 0x224043490387ba 0x8843968886810f)) (q (w 0x221e0b489568113 0x22ea484c4e71381 0x12ac2dd85ff02ca 0x22ee23f80788957) (w 0x1a5a49fc2191011 0x11fc35d494d88fe 0x1c7c0c7864c92af 0x7e40f5464d8206)))) (q (q (q (w 0xf6421e4963811e 0x253e4a786f2887b 0x1a9a4b3c2950f19 0x1bba4c0c7170432) (w 0x236c37949019202 0x22d436c48db865a 0x249e2098926930b 0x104436a81e71175)) (q (w 0x3e43eb85ec9313 0x22fc07cc7910976 0x13d427b8575092e 0x123c43545ed876e) (w 0xbd4124834c8faf 0x20c424880f10466 0x30c3eb84f50976 0x17442d285d50b96))) (q (q (w 0xe5445d848302ba 0xa542f64491891e 0x17b627a80f90bea 0x1f5e34f84390d41) (w 0x1a824c8c3b7092e 0x115422c869f106e 0xbd40238127015a 0xa1414786790466)) (q (w 0x17d407c85731322 0xedc2f6883b0cbe 0xe5445d84830256 0x5c204869481f3) (w 0x4140ce8148851f 0x11fc241828e833b 0x1fec492428f8d3e 0xbd4478810f03ba)))))))) (q (q (q (q (q (q (q (w 0x22922f6c8bb0466 0x16c23fdc7a7052e 0x153c13484c512e2 0x1fec14d82f50bda) (w 0xa3c33c823304ce 0x197c2fa87d70d3e 0x22ec24186a50baa 0xa3e07c839508f6)) (q (w 0x13143a681470c0d 0x237c36345ed8e62 0x100447881dd11a6 0x43c1ca8233124a) (w 0x18123ebc8bb05ea 0x153c3eb870b1262 0x72c40d80bd0bda 0x43c4928017034e))) (q (q (w 0xa6c17a804701e2 0x69e45d8233072a 0x69c00b82690921 0x206a0d3c28f01f2) (w 0x267c0e5827101a6 0x11ec0d385e90536 0x6d40dd88bb01f2 0x10e42878038834f)) (q (w 0x87428283970732 0xcc419a837306c6 0x15ec1f883ef1186 0x11ec23f85250a6a) (w 0xebc241866b0cc2 0x8763a680168073 0x150400b42718e62 0x120c13886708663)))) (q (q (q (w 0xcd6197831c84e3 0xc7a1b1c2f310d1 0x198c1b1839d028a 0xdac13885190a4a) (w 0x51624185f106da 0x5141988893002d 0x120c0d385f10ce2 0x6340604145851e)) (q (w 0x19a419089371126 0x1ccc2ae8039127e 0x17c433786710432 0x120c336847b0cea) (w 0x120c1984039802e 0x120c2f885d10072 0x1dac13384668073 0x8cc4138829082e))) (q (q (w 0x72412486dc8183 0x1c641328010834f 0x207c0d3881b0492 0x22ec11987a70c3a) (w 0xac4394860a834f 0x9c640d8835017a 0x9c40e482490021 0x1e9c14281a701e2)) (q (w 0x104445d823308f6 0x11c0f588f0834f 0x7543f786dc84e3 0xe40d380c08663) (w 0x123c1ca88bb028a 0x16ba01cc28f01f2 0x197433e89c904d2 0x1a2c00b868f0be6))))) (q (q (q (q (w 0xa3c01c848308f6 0x30601089748073 0x3e611881f7014d 0x7dc19888e50f75) (w 0x9240ea8233103e 0x23c405381a2828b 0x8c407c81ea814f 0x51417a40f9801a)) (q (w 0x115a0a2c23304be 0x3e412f81450836 0x106c12f40f98466 0x8cc18141a78466) (w 0x176447085f883d7 0xa7435e86950d9a 0x11c089811d024a 0x3e40f581a111d2))) (q (q (w 0xd0412f81d5028a 0x93420b84591066 0x68611981a708a6 0x51c25d84f50fa1) (w 0x1a542ec85f902be 0x8cc14d834d01e2 0x69e05e81bb053a 0x47409080d71279)) (q (w 0xa7414d834d034e 0x69e07c82330376 0x69c36182670455 0x1c9a0d3c1a10492) (w 0x1aec10c81650e6a 0x1b1c34a85f90b6a 0x29c06980d7002e 0x69c17a804701e2)))) (q (q (q (w 0x48c18341a18342 0x4742b241a7801a 0x7ae231845083ab 0x1d920d4c2cf0351) (w 0x60419d4231820e 0xc0e0c78862851f 0xd2a053c047014d 0xedc4d043078822)) (q (w 0x9fe08e827e8663 0x17410b872d0291 0xa7414c88e480bb 0x127c18a88bc8677) (w 0xd8e207814a8697 0x17ca19dc33b093d 0x30c2dc436b90de 0xede030859c8733))) (q (q (w 0x2152207c4390eed 0x134c341445186f2 0xa2c4d5875c88a7 0x1bb4204869088af) (w 0x1026366860d0e22 0x16342d186110b29 0xbcc37a44678b16 0x183437686910e22)) (q (w 0x2074376448f8d9a 0x21d4101856c8923 0x1a92269c7c5125e 0x139c22f44f989f2) (w 0x80c43a4525911e 0xcb42334203925e 0x24642ff432d8b2e 0x181c03786c688cf)))))) (q (q (q (q (q (w 0x174c14a86908a83 0x11ac46545658faa 0x16560c083a088d7 0x5a2cbc11f0fed) (w 0x25841f645b98432 0xcac34a43ed87de 0x159433c45ed8d42 0x1c9e195868a8deb)) (q (w 0x1ca6014818501dd 0xfbc1f9832710b5 0x1cd608b853e8e5b 0xcf649b833d0c99) (w 0xd6a326c1dd11bd 0xd6e1ee86c91042 0x17d42e5815d1075 0x14ec47788b28d93))) (q (q (w 0xe5c0cf83690686 0xf242fe82f31366 0x1f1c3c8857d0d92 0x20dc2bd85730e62) (w 0x1f34246860d08b2 0x17dc16e8269084e 0x18141d584490c02 0x3c411981948ae7)) (q (w 0xc243cc85f30682 0xbcc21c82951112 0x40c2fe860d0b96 0xeac301880b0f42) (w 0xe242b941958bea 0x1ed42fc8605032a 0x65630385fb0f5a 0x180c2f0815f0d39)))) (q (q (q (w 0x92e12580ee8613 0x1d622b9c2690ba1 0x1b52301c6a3117a 0xc1c380869d88fe) (w 0x17843d043078f42 0x26ec3e646a387ba 0x76e23181da8d93 0x25ca380c47f0131)) (q (w 0x20042ec47658492 0x1e660f186c48eef 0x1622044c1690111 0x1c4a3d0c65f02d2) (w 0x26a428f4713865e 0x1b3c07286d71022 0x147e38d87a51176 0xbac0d8825b0049))) (q (q (w 0x6240a6833f05ca 0x7a440883f707f2 0x10f40de81b50a3e 0x97414080f10fd6) (w 0xa7425081fb04fa 0x20e421e846d0c12 0x53610c8444804b 0xf42012c0250145)) (q (w 0x193414041b585e6 0x23241cb80f1089a 0xbcc27a87910afa 0x1b6436b86490e9a) (w 0xa7445d80e50d2e 0x1e4012871b0756 0x9601283c70dd2 0x205409380d31161))))) (q (q (q (q (w 0x22f406083dd078e 0x3e40fd81a30942 0x94478804705ea 0xaac1fe4025853a) (w 0x139c24e412785da 0x23c20d1c6a10b1a 0x16120fcc20103f2 0xa4c37b41fb8512)) (q (w 0x5cc0ba85c70b42 0x1682100c70502de 0x168212dc6f702fa 0x1d92155c5e90302) (w 0x76e49781db0826 0xb9614487ff0add 0x16942dd81750b61 0xbb60b785de85d7))) (q (q (w 0x1a921e8c103101d 0x644405443d88f2 0x76e10181da8323 0x1a7a222c7a10be1) (w 0x21420cec699033a 0xe72226c10d1226 0x7d44b1446d820a 0x171c0b2860a83eb)) (q (w 0x1b5441388ba893b 0xd2a28fc411082e 0x1714153434b88c6 0xdae1b586048adf) (w 0x161624f88390549 0x249405680a90289 0x1592054c2331066 0x1d1a2d0c285008e)))) (q (q (q (w 0x11522e2c74d0f06 0x1182304c239080a 0x1c40a8464984a6 0x24cc347464d8212) (w 0x1cbc12b876e8dab 0x186a12bc28b06fe 0x14a427985670066 0x2342294c79d0ab2)) (q (w 0x61c46c46e98306 0x9e013805a8def 0xd6c1038055087d 0xf741fd871f1182) (w 0x16e0c581c080ab 0xe9a0e0c1630af1 0x3ec2ea4207878e 0x20b4273876286b7))) (q (q (w 0x15e636481da887f 0x16da364c3dd07f1 0x23444df45b789ca 0x16de0ad85b70742) (w 0x25921a5c34b00f1 0x23ec2dd82eb0b6e 0x1e22dbc5b105d7 0x149c03c46198c32)) (q (w 0x127624e86a48a4f 0x243c07284830ae5 0xf8e0ae83e302be 0x1df22b9c8770f69) (w 0x5741f1857304d2 0x15ce3ee867887c7 0x17e0e0805f10f1 0x7062c181650afd))))))) (q (q (q (q (q (q (w 0x7040bb81690b4d 0x18864d686208383 0x1e21dbc3b70d8d 0x113c03c445588aa) (w 0x118e2318078889f 0x1e2234c46900f1 0xd1c03c4345868a 0x8ce1198078868f)) (q (w 0x1e2232c46500f1 0x21d403c4235846a 0x1d9640d80788e37 0x1e20d4c1a900f1) (w 0x112411d476f8fe6 0x79e0f380788477 0x1e21a7c34f00f1 0x1f1403c478390fe))) (q (q (w 0x1e9641380788f43 0x1e23ddc8f100f1 0x11241d247c5917a 0x1f4648d8078874b) (w 0x1e211bc23700f1 0x249403c47d5925e 0x28e22480a28faf 0x9fa32cc4490cb1)) (q (w 0x112423e427f8892 0x126024807888fb 0x1e2023c04700f1 0x1da403c47dd933e) (w 0x1fae22488ae8ed3 0xbfa3f9c81f00f1 0x4403c42ff8892 0x112639f80788023)))) (q (q (q (w 0x1e20f5c1eb00f1 0xbd403c473f8f9a 0x6860d0807885eb 0x1e2239c47300f1) (w 0x29c03c4145828a 0x3e607c8078814f 0x1e2060c0c100f1 0x65403c47bd8f7a)) (q (w 0x80e1018078832b 0x1e23e6c97300f1 0x134c03c446b88d6 0x9c6138807889a7) (w 0x1e20fcc1f900f1 0x168403c445788ae 0x182630480788b43 0x1e20edc1db00f1))) (q (q (w 0x15e403c40a98152 0x15e639085e680f3 0x1a2a0c8c1910895 0xcc42ea45e78ea6) (w 0xbaa390c69f0d2a 0x1e4c33142eb82f6 0x197a3c9c66f0ce2 0xa4c2c447f782de)) (q (w 0xb5418980a08ff7 0x60c086853e8fff 0x1b4c1bc88449003 0xf743fb85d0901f) (w 0x1fde2d686530cd2 0x5d40b987fb0cd1 0x1fdc3fdc65f0cda 0xf7432a86689037))))) (q (q (q (q (w 0x185232ac81b0ba2 0x193632688c50166 0x19d424684990271 0x14404682e908f6) (w 0x161c326835f00e2 0x19b431b820f005a 0x33c09988c48273 0x19b431b81391292)) (q (w 0x234028835e8267 0xe3c099413982a2 0x197a099c66d0c6e 0x1624099838f938a) (w 0x206c2e883dd0caa 0xe3a099c15b0fee 0x185224cc66d0526 0x1c4039858710ba))) (q (q (w 0x1f6440240818102 0x1ca231bc0810116 0x161c098813505ce 0x18dc028835f02a2) (w 0x902040c66d0102 0xd7c394849f03ae 0x1442c38131026a 0x204049808d0272)) (q (w 0xd7c2c381528103 0x206040807100e6 0x161c49d80b50ca1 0x126404080290056) (w 0x1742040c13302b6 0x6a2040c0810ff6 0x5ec3348657088e 0x16b4099866d0cbe)))) (q (q (q (w 0x59432f40938102 0x2042d680930be2 0x1b6a049c4450103 0x5dc33485ad0f6e) (w 0x1624049865f02fa 0x2042c486410102 0x844253866e8103 0x19c422583210756)) (q (w 0x19dc14a87b707fa 0x56c040816f0b5a 0x5d433481730b12 0x24e33685d10cbe) (w 0x1c4045803d1049 0xf94225836106be 0x16b433681910f6e 0x57c2f8808102de))) (q (q (w 0x19a40b9858902b6 0x24c2e8865f02ea 0xbc07388b0807b 0x1edc1fe803d0056) (w 0x57c2f8816f0b5a 0x19a40b9858902b6 0xbe2e8865f02ea 0xf603880730c29)) (q (w 0x372049c01f0c29 0x22a06ec00d00e2 0x9242b740e7900a 0x41c0a8889b1092) (w 0x3a607680e90972 0x2ae05680ab08a9 0xcf418184470ed6 0x56c33680e9138a)))))) (q (q (q (q (q (w 0x197c076802f0102 0x92432840e9859e 0x2540a0813383ae 0xcf446083db0fce) (w 0xb3c017815b0cda 0x1c940fe80868273 0xf4045808d01ce 0x19b40748139138a)) (q (w 0x197c076802f02b6 0x19b43f1866d0916 0x252430a4087805e 0xd7c07780b30262) (w 0xbc028808702b6 0x3a425289c481d3 0x3a6017866d0cbe 0x75c08980930115))) (q (q (w 0x2941248651054e 0xf5c3f3813b0282 0x2040ad866d067a 0x11741af4093805e) (w 0x3a40178093138a 0x4cc04a409381c6 0xcf4460889b0fce 0xd7c30a89c5014a)) (q (w 0x38c017815b0cda 0x374074865f0126 0x7f407340a5803e 0x271406785871136) (w 0x294045808d1182 0x19b4071865f0126 0x24e074802f02b6 0x23446081571389)))) (q (q (q (w 0x3bc05b80e90cda 0xbc043815b0126 0x9bc0eb8094811b 0xf44e2833d1182) (w 0x92c074866d011a 0x24c07780b3016e 0x197c017808702b6 0xf42c384ce810f)) (q (w 0xbc0ad865f138a 0x1852046c0870052 0x50402084770156 0x3ac23e805b070a) (w 0x23419e810307fe 0x19b4042808300fe 0xb4017808102b6 0xba02dc0870052))) (q (q (w 0x24203fc66d094a 0x194416a81fd061e 0x1154304825108ca 0x22ac23f82390cda) (w 0x83c1478051079a 0x544070835f019a 0x4a432f89c50b0e 0xb4017815b0cda)) (q (w 0x16c043802b0052 0xa341af402b80fe 0x56c2c3815101c2 0x16c0438029005e) (w 0xae03f838f0056 0x5f433487b71315 0xac2c4865f088a 0x184288866e805b))))) (q (q (q (q (w 0x88419086630c7e 0xf2433887750cce 0x11140be86690206 0x20433b866d0cbe) (w 0xb40158589005e 0xb619e87608057 0xbe017866d02b6 0x16b4017862d0b11)) (q (w 0xba4113402f8056 0xeac0818575106e 0xc8440483f90aaa 0xbc329866880b7) (w 0xb2015c02b0b5a 0x19ba016c66d031e 0xac085865d0c86 0x19c438d86770142))) (q (q (w 0xe0c39283110626 0xb42c4838d1022 0x60c3b089370642 0x86c31f402f8cda) (w 0xb42c4866f00b6 0x24dc33886db0cee 0x1d84017866d0306 0x314443402f888e)) (q (w 0xf743ea8903050a 0x1fe17883a680b7 0x1f1c333831b0792 0x22427a80f1020a) (w 0x17c4015828b110a 0x206110832f005e 0x1c6c02d83111021 0x20433b83dd03b6)))) (q (q (q (w 0x111c01785f10cda 0x20bc32f802d0b12 0x198c01785f1005a 0x16e3b0865d0ce2) (w 0x20614f82db1205 0x83a041c7b707f1 0x9cc017802b0072 0x20c1ee867700b6)) (q (w 0x16c33687350cce 0xcbc02f866e8107 0x17c433880c50cc6 0x199c0168589005e) (w 0x16b402d866d0e6a 0xac323405b8106 0x16c32f8221031a 0x19c401785f1105e))) (q (q (w 0x17a2016c02d0b12 0x1a92017c6a50402 0x1a8c251405b84b6 0x174c0ba868280bf) (w 0xd6c34c40838cf2 0x17a407d86ea810b 0x22623f80e4810f 0x1a6a046c17b05d9)) (q (w 0x2362db808d11aa 0x24e2df816f0bc1 0x22942cc817311cd 0x844a687648143) (w 0x1fca00fc77d003e 0x10c3be88a7129a 0x1d4200fc01f0c36 0x1afa010c9150432)))))))))) (q (q (q (w 0xbcc37540a5915a 0x159440686a68157 0x2de1e387a88167 0x18ba067c45d0c5d) (w 0x11fc31240dd92f2 0x38e23c87a481c3 0x5dc46880cf0b31 0xb340df815b0126)) (q (w 0xb4c16881bd0372 0x17c38440938b7e 0xb34142828b0512 0x262202fc415082e) (w 0x1bfa073c2d3082e 0xe3420940e98432 0x3ae336899504da 0x6fc0de84830c49))) (q (q (w 0x147c33640ed8372 0x142c37d40ef81da 0x13d42748229002e 0x2294343805f0566) (w 0x6fc0de869d0f7a 0x5a02fc1b901de 0x6e4452805f01d2 0x228a02fc1bd037e)) (q (w 0x6fc2df809302ca 0x372049c1bd0372 0xc24050897b0742 0x6f40dc82cd037e) (w 0x56c07382d305a2 0xa180be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282280554095039643588122443815),(1,36271648783038509220282407),(2,15089733908562725388294),(5,1026919682631073927),(7,1026919682631073959),(8,8412697181297912905842),(9,657604719695413264),(10,18943669321190374361728577888852500514),(11,46),(15,842260551291756608),(16,34156139369243294849949728),(18,1139534413333717165),(19,673463562802440916150704545799),(21,12214255649),(22,123707273224246),(23,1139547055636545569),(25,20771479611373918284407259527203119136),(26,827043686533867342118183862342),(28,5829734127279257632800),(29,8117288055794293702795),(30,6715330995445109481526),(35,846779546564911218),(36,120960977641586),(39,6936768500368373817357),(42,76472970819336187845779601),(45,1117015862554853409),(46,19647258389713345988214801),(47,15369773088),(49,122406174417886809864421391),(50,8412701696994047139994),(52,13578425000094364835885),(60,9335174022963675201650),(62,68009751919520915536306312),(63,120960977158219),(64,76472860116363095112392857),(65,1008908581581832225),(66,981870484969185307),(67,9150566931048664883227),(68,942113),(70,123155772538913),(73,8449433028062660272161),(76,1523798),(78,11142189240628413808657),(79,36272091640008665855344691),(80,125909182374044),(81,2031731),(82,123155503587406),(83,6936818045460558168178),(84,1017933375104016498),(85,9150566911256583331915),(87,14698373267),(89,1135009371148230715),(90,76472675473257231524511897),(91,139103590686939),(93,557138306314228841378277933192),(96,842273745229897842),(98,100066162573335),(103,524948239253215370791173103750),(109,100065759912075),(111,279801047644815880327637680148),(112,98967590600819),(113,1099002566443196537),(114,704545),(115,1876186),(117,15369773238),(118,1876023),(121,123615100178952994481725446),(122,309519165923789313519502458912),(124,102816619323506),(126,117570471193471488694116358),(127,122407096840658888262115334),(128,32340979549718945017839630),(129,1026944424931295389),(147,1117020815793389728),(158,136351925076011),(162,842273745968218226),(166,13577312604387119996975),(174,86871888822305),(176,3579078221848289452046),(184,702645112270495777),(188,123155504037921),(200,1026944424796692625),(202,1013431422797365278),(206,4421847563270011291978162852061198),(207,23757471843),(208,102816619053134),(209,111226488629847895019356207),(210,98416089710726),(211,1139531114798833811),(212,139103322153074),(213,13355929156955920621615),(214,14905419600110310195234),(215,9150409306712719835270),(216,95117554827398),(217,99515601338502),(218,279807093823638640440621006862),(224,711652313672458273),(226,1324087979945549830),(231,11142671176915900153870),(233,123616834470152191827386402),(234,842260551895662620),(237,1139547609688113266),(239,12987070831177367224352),(243,1099002568523808882),(244,76472970648196653763518603),(245,1139547610090717298),(246,297140974714950986839901093940),(247,708157923351723369901733822496),(248,14020088496554242351149),(249,37783101309046414865981457),(250,7674615729923577430152),(252,842273747243212914),(253,1292568831142920221),(257,1139547609687761010),(259,1139534415481356442),(260,11142342363015744405542),(263,1491030),(270,175929444278304),(273,1482929),(274,1450128),(277,2031694),(278,8412557571359201657000),(279,26296534869538143171977230),(280,824246153520504977),(281,102816619585650),(282,100617327632498),(283,134152969150578),(285,837770146676269171),(286,981871590654828571),(290,102816485294234),(291,12322825909438941618190),(295,194068164870176),(298,34155069282436737415774239),(299,309512515282083773737479692314),(312,846779546565181554),(319,542274563620424977696712343667),(328,123617277192009961460531234),(329,1139536065151049873),(336,1139514620849135674),(340,138551150198940),(341,9150310227519171952656),(343,102815746965565),(354,2974049),(355,14499591248083033849922),(357,14295900304),(364,238048629981216),(370,2398342465052081365018),(373,1008889885924794401),(378,846779546565034098),(379,7343049349592778218679346689310730),(380,12765583798203610259485),(381,10884056434532260864010),(383,986372990588502131),(386,16644177936),(387,139103322218696),(389,14020088509750529499195),(406,623989487689348242619056259088),(408,37782879876059936313393181),(410,12322933991431280402446),(413,9335151504415446753448),(414,9187505493128194007185),(418,120410819158130),(419,120410684416114),(421,1139547608681250930),(422,9298001285247925452954),(423,990912325082046578),(425,119861331779730),(426,2535581007247017824929279593553934),(427,29319845736439718850330655),(430,14206428078128464511811598),(433,279803768244540444497489870862),(437,460561451168866252799997100046),(439,1945599024791339022),(443,1008908579233275962),(445,1117015863091470423),(446,123314123386405014953541657),(447,1292601816894627872),(448,136354475475033),(451,1121521666105114777),(456,123159866613912),(460,8043465012764586795031),(464,824246703410520199),(465,120960977617035),(466,9335169497370795016307),(475,79172353777679),(480,139104932561077),(481,827030387648830269847115128846),(482,29319661219454985995280398),(485,1139536064883155144),(486,1026942225773822109),(488,8412728721890346262685),(490,824252750724522122),(495,2398346971400487747601),(496,9335079445721628532881),(497,10604478497),(498,76170628652458287555674268),(502,12987192428367373336655),(513,91277847339953085911261201),(514,136355885326525),(516,5111707018198229714351141765373984),(519,309519165923789306921090285597),(528,106390084321065885076029457),(529,10588994084000791658528),(530,14508844018487257410486286),(532,824246703410593939),(533,824250002012627091),(536,12214730839),(537,13356005721448724906026),(541,86441553765684210439553055),(542,16643940416),(543,11142481997695078064175),(544,111234162421339913628229664),(547,1491059),(548,9335174021863693779058),(550,986376289995956359),(551,134705409581170),(552,240186664709775268365698596889),(553,1008908581313396769),(554,134154512908402),(555,309519467786282299260091490318),(558,87421711687819),(559,14508844018487257410519054),(560,1490999),(561,139104933027954),(562,136905641074802),(563,1008893184392421391),(564,139104664330354),(565,1139531664151781490),(566,12765556771658043711519),(567,123314123386405015691821122),(568,711647909250457630),(569,1032495794575179479080858001434),(570,10551803340134145040398),(576,27808651491857247890653213),(578,1837534626315943990),(580,36574175444396339576037408),(583,623987673119901088175481946126),(584,1135026961186938955),(590,1116979579208007713),(594,1026944420635943057),(596,14942159955973048975366),(597,123155906756641),(598,15089887040847405711394),(599,279807093454649707523289243680),(600,3514655),(601,3547451),(602,13577366650333239771216),(603,3481873),(605,3383583),(607,139104597278924),(609,16644833376),(610,3547423),(611,14056981996249688064074),(612,96718677764131256539545629),(613,1765477032278016054),(614,1819520227806462006),(616,100062068351030),(617,626472923923406661850783613042),(619,12986944724889504055321),(620,4169256920475211399182),(622,3481903),(624,3547439),(625,37782879758955350617096239),(626,100065759387672),(627,9664077871),(628,3383611),(629,2580783),(630,32644945066126123295170586),(631,9335174022963675136160),(632,1008892086827352125),(633,80273610948675),(636,1117015863494377505),(639,616567892008618259864667684896),(640,109411771653779054783848495),(641,120960976511003),(642,14647165200672710262850),(643,14942313105852063088706),(644,15052993570294320398402),(645,11585037196439035723823),(646,3219787),(648,309519165923762285324668370958),(650,3481935),(651,24181431311148993462222862),(653,4169432579004432769056),(654,1562817794536857632),(655,15369461943),(657,3514715),(658,47757882748763355130093594),(659,1139547609016713330),(660,623965910684152492538213031968),(662,990912328102273181),(664,3023201),(665,11584848044703789326362),(667,3219811),(668,711649014735487006),(670,27381350499),(671,8412728727934975844506),(672,86868935172111),(675,2974017),(676,2973999),(677,3481963),(680,990912328102273183),(683,202864257794080),(684,80273610948720),(687,824246703410585742),(688,12765561280206010277917),(689,1022604971449958754996294475818),(691,80273610948714),(692,26296350451642499535708185),(693,11585118278274758623261),(694,1026919683100868776),(696,819738705199775887),(697,1135026965348319296),(698,3416445),(699,819741997224288271),(700,1360166259886702606),(702,3383659),(704,702645114417717281),(706,9335151500564874297500),(714,824246153520488583),(715,986375739971518528),(716,810742502202146832),(719,12765709902292852555850),(720,76169078846690581281251389),(724,684627416971264024),(725,871610736541905742518072639502),(731,123155503128600),(732,7583834161),(738,34155733468823776118824992),(742,10551893420373096783894),(743,130567567578587403869487118),(755,102265051283517),(758,6510223424),(759,544757697290793403921059741836),(769,9335115454170836688960),(775,309519165923762277076183547933),(776,309514329630138468605683433504),(780,1032479775902164654429017956383),(781,80273610948672),(782,102816283836554),(784,5387097863744825712655),(789,1008886590141939808),(791,7822338331537795268742),(792,34156139261156903793066016),(794,18136064199188913963876366),(798,1135006073687965820),(804,55),(805,1441220604597805088),(807,1441187618846318624),(811,8412728728488221335697),(812,16643940430),(813,1013397337870123150),(818,1139514622124294256),(825,86441406191734919298015257),(831,6862891440529069260833),(838,68916852234211894783967389),(846,1876083),(865,98967590600782),(868,1139534415279685789),(873,86441406191725022686732313),(874,614074478963793655495681081370),(878,1026919682631098536),(884,1013410532143898771),(890,1135009371148230714),(891,1013410532143874201),(896,1523827),(902,14508844018487257410486289),(905,13577312604387052888081),(908,86871620378763),(909,1139547610761887858),(911,123708816728209),(912,5755947150982875930666),(913,12322934001327489499206),(914,125359158403281),(915,837722862441324602),(917,1139534415481405600),(918,8276094665860160089353458796740640),(919,10551947470165694996502),(920,3547457),(921,238048629882912),(923,1013412731167154318),(924,8264979067335235330075),(925,3383599),(926,12986944725439260139551),(927,1139547610493419634),(928,279803768724178316658479456278),(929,11544125583),(930,19647258394225192691089440),(931,12987016787981637378080),(932,1950094375933706257),(933,309519165923712734181814820878),(934,1441214007527989280),(935,981870488190722141),(937,85769423659067),(938,2031728),(939,14315123807345938333762),(940,16643711040),(941,10551947470165694996494),(942,86441775180659589822799886),(943,6899902026121131114550),(944,2031798),(945,11142315338119512449038),(946,842273746773524594),(947,226503757791264),(948,842257801975742578),(950,139104596893867),(951,124259646742642),(952,995363693812990016),(953,19647258394216945615552526),(955,85767141957691),(956,34156139369243294044643360),(957,80273610948694),(958,1491008),(959,16912924796),(960,3514721),(961,9335174021861613166706),(962,1445708812874547232),(963,19647258394225192422604814),(964,29319698112943135964528654),(965,842260551761551505),(966,309519165923766780676683456544),(967,29319845722916825407553568),(968,3383643),(969,12323244749702583337014),(970,3416379),(971,2580767),(972,42884913291307),(973,14631223386),(974,1134987379708313724),(975,6862904954082770862138),(976,1139547610090455154),(977,10604142622),(979,103366643826860),(981,16913465468),(982,12215107614),(983,3416427),(984,16980418748),(985,16644522042),(986,16644292638),(988,842261101920067731),(989,846779546565165170),(991,23878683284360327426474001),(992,2892079),(993,123157516910679),(994,1139547610761625714),(995,3383631),(996,1508759207657734176),(997,3416411),(998,76473745596093685287944306),(999,279803768576604364068803043350),(1000,1098993770350174322),(1001,2031845),(1002,1139547609687883890),(1003,1017933374499733618),(1005,942192),(1006,6936818045460960821362),(1007,3481969),(1008,1135030266030686301),(1010,34156139382775536758947882),(1012,120410617364618),(1013,127556637737075),(1014,13392899209596144156732),(1015,12550840474),(1016,226503757889568),(1017,842273747041992818),(1018,11142315338119445266446),(1020,19647258394225192691040270),(1022,2398346977998295793690),(1023,37887460534932656155746163390791499928),(1024,1026944424796741789),(1025,9664208945),(1027,14020088508102268911676),(1028,13577366650333239574576),(1029,1026944424931451080),(1031,240186664709775253519741476889),(1032,1121521666642092236),(1033,94907429095762128271794218),(1034,16644415640),(1035,837728358858350635),(1036,2398292919958622126094),(1040,123709823721632),(1041,111225344855148633803726895),(1042,1013397337668722827),(1045,1013412731167121555),(1046,79169132552207),(1048,10551929440923711389721),(1050,136904432869548),(1052,139104597278893),(1053,1441220604597633053),(1054,23879015370781403396653070),(1055,986391685037965471),(1056,13356005721448725102666),(1057,2398346963154150572054),(1059,29319698112917294823981070),(1061,12765709902292852490266),(1062,279807093454708262015361998880),(1063,1116976276310319127),(1064,986376289995956366),(1065,98967590600816),(1067,279807092790503867725377699857),(1068,29319698112917294823981078),(1071,1026944424662892726),(1072,29319845686869884500394006),(1074,1950085030084952078),(1075,166029410197518),(1076,1491050),(1077,11807051200046479826976),(1078,19647258443765338347929626),(1079,32644945066125572801159182),(1080,1134992875118633051),(1081,6752224487990373728342),(1085,1441220604597854240),(1086,9187487474335128027319),(1088,9335151509363786260680),(1089,86867928817694),(1090,11806479192865622065184),(1093,842273746773524627),(1094,1022417731398590602),(1095,86871082655759),(1096,13577312602188029493265),(1098,1139513520800653469),(1099,837756402579406875),(1100,12987070831177165439005),(1102,12322934001327489499150),(1103,86865713946639),(1104,986391134678106271),(1105,810742502202261534),(1106,98967590600768),(1107,842260551895662656),(1108,87421443252359),(1109,121510666330258),(1112,1013397337601654926),(1114,34155733486838174628306976),(1115,986391685037899935),(1116,5866758252255289360518),(1119,86869808095262),(1120,1026944424327389329),(1121,12987016787981905813536),(1123,981871585487577118),(1126,1008889886528970839),(1127,24294293571),(1128,824246703410618515),(1131,720663362090942603),(1132,824246703410593945),(1133,15033565265),(1134,1558365323341070362),(1137,94909827262544455567630362),(1141,1013430875927601309),(1142,9150566931049000927325),(1145,824246153520562329),(1146,684615870421245976),(1147,2398346971951317434382),(1148,10551929462364255281166),(1150,98967590600810),(1151,12483739706),(1152,125909115060257),(1154,837769589873303595),(1155,235299850911776),(1156,1360173958548545578),(1157,981870485908709403),(1158,12282306624),(1159,16644276252),(1160,12322780866295170981919),(1162,11806425149670160719904),(1163,1621361843598065703),(1166,16644784218),(1167,94907429095759373452927002),(1168,122408351372412926619615298),(1169,13577312602188029632529),(1171,9187491977384999256209),(1172,1855545173246074912),(1173,12765583798204147130397),(1174,1292595219824762912),(1178,34155733486843122430631968),(1179,9187505493131415257245),(1180,12214526030),(1183,111225787599529898595065903),(1184,2914887322415409610766),(1185,1022417731935420554),(1186,917559),(1187,1491056),(1189,8389501006),(1190,942144),(1191,123155503775833),(1192,586850375942205011821372760096),(1193,2031680),(1194,1026919682966642856),(1195,942158),(1196,1116994970222714923),(1197,11142671132935435182094),(1198,102262097961003),(1199,837756396002205711),(1203,309519165923766780675810918429),(1204,1134992875521319005),(1205,1134990677303369817),(1206,16912326734),(1207,1711506403040542780),(1211,9298140900131283918875),(1212,986376289995858059),(1213,986388934446801043),(1214,990912328303599755),(1215,13577312604388730609711),(1216,138546787000367),(1217,684626315714240545),(1218,29319845713917323069743136),(1219,114852565058373786924490781),(1222,1013397337601589383),(1223,30908242657111673064529238687224348704),(1225,264946674421302480245042307086),(1227,123155906379809),(1228,1008885488482263073),(1229,702645111867580449),(1230,8043483061248158343201),(1233,123155503726625),(1234,67705232969259177191153689),(1235,11843219566322291834911),(1236,5301854223),(1239,896306371543924372040243961903),(1240,119853277724753),(1241,109412398870107956041179215),(1242,195614173428586314130256011281),(1243,27808651491859996669722653),(1244,1441214007528095791),(1246,1022419930287661190),(1249,1013428676904345745),(1251,10588940040805330313248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb344bd844d0c5d 0x1f4a06ec2d305a2 0x228c0b285bf04d2 0x229402f815b01ba) (w 0x2840de81bf0372 0xa9a06ec0e701d6 0x1664028813f01c6 0x236438288a302d2)) (q (w 0x1c08a809304d2 0x56c45284170822 0x6f40dc80b700be 0x39c05083c9037e) (w 0x79a028c0eb01ba 0x126c3d882a507a6 0x6f420b8411037e 0x230a02fc41505a6))) (q (q (w 0x1a7402f40938756 0x286076866c80bf 0x166446883a1019d 0x5f4480866d0bc2) (w 0xcc271815b02ea 0x18f437d80170432 0xb44166868700be 0x2294358840705a6)) (q (w 0x1bbc0de81bf0372 0x28428f86ff00a2 0x1eca02fc29300a3 0x9a427c40a191c6) (w 0x2ce05986f4816f 0x1a9a067c1690c35 0x1a7c3508679081e 0x19d206ec5d50d36)))) (q (q (q (w 0x14c421040e38912 0x120c07240e79012 0xce407340e98056 0x3ae02882d481cf) (w 0x2042076c0510795 0x14400540ef80a2 0x44e02888808017 0xf32094c0510e49)) (q (w 0x144277413180a2 0x4e602883868267 0x230209dc0510ad9 0x144116413f80a2) (w 0x54602889368283 0x1b720afc0510949 0x144032417380a2 0x5f6028880a80cb))) (q (q (w 0x42081c0510205 0x1441f0401180a2 0x6f602886568373 0x7a20dfc0510d19) (w 0x1444aa41e780a2 0x3e028800e83d3 0x1f32100c0510a7d 0x144269422180a2)) (q (w 0x8b6028833c844f 0x15211cc05107a1 0x14403c405580a2 0x646028819080f3) (w 0x2002120c0510ffd 0x14442f424b80a2 0x56c048817880a3 0x13843b182b500b2))))) (q (q (q (q (w 0x1bcc2a782190e62 0x5c0ff82050356 0x120c33488350d36 0x4e436884490802) (w 0x118c24683590252 0x1f1418a84370de2 0x10643b741298faa 0x1a0c094842701d6)) (q (w 0x4a63ea87c5062a 0x24520d5c2910561 0x78c33d8693055e 0x524078843503ba) (w 0x1cec3d784b109ea 0xaf415c84db09be 0x11e413386b683ff 0xa0c122829d0276))) (q (q (w 0x96433081450502 0xabc3b9413b817a 0x1aaa09dc6930276 0x250435442058906) (w 0x19ec106813b01e2 0x7fc10581dd0ec6 0x198423c81448277 0x2f412c80f10006)) (q (w 0x154c0a581490886 0x21042a7857d098a 0x19ec09d86b90872 0xae40ff8763041a) (w 0xb0c15f82c1057a 0xaec15c846c8277 0xaec15c859e83ff 0xcac0ba87c8848b)))) (q (q (q (w 0xf4c35785d70e46 0xae415b83ab078e 0x96632d85d684a3 0x168435a87ed1081) (w 0xeac1e383c90d72 0x198434982bd0572 0x21b212dc6b3040a 0x19ec2eb81e30512)) (q (w 0x47c092811507c6 0x9b6359869301e2 0x163c28c806110c9 0x1aa4190813f0632) (w 0x86415c82b707ee 0x19ec0f186930d6a 0x9b41d3804b0fe6 0xe8c1a286b50432))) (q (q (w 0x814330869304b6 0x221212dc6b30c8a 0x1e41fc86b902b6 0x11ec2a786b70e62) (w 0xaf415c81e3086a 0x4ea136c6450d26 0x45c2fb83e300de 0x8cc09dc61d0242)) (q (w 0x864136867b0342 0x1aac10286610d26 0x1ad412d86b30c8a 0x1ad4263898684b7) (w 0xf1c1e486b90bae 0x1a4c15e82b90756 0x25f409d426d8d66 0x86435981a10466)))))) (q (q (q (q (q (w 0x191410286610d26 0x10e438d86b88277 0x82400187e5086e 0x78c21a854f09c2) (w 0xae410c813b0cf6 0xb0c15f82c1057a 0x1acc32282050d26 0x1adc07786b50d6e)) (q (w 0x1aac136825b08f6 0x10dc128871a8277 0xaf4420842f0d72 0x1c8c28987af0d26) (w 0xadc15c813b0d5e 0x11ec35b86a90d66 0x51209dc6b50d56 0x11ec35542518242))) (q (q (w 0xbac228425b8d6e 0xae415b86af0656 0x9b62d986b50d26 0xe7414280f105e9) (w 0x153439885231372 0x9435c88410a9e 0x1914134883504da 0xae435986ab0152)) (q (w 0x1ab434982bb057a 0x19840d086b50276 0x1ae212dc25b040a 0x233c42084370f8a) (w 0x1ad415e82b90d66 0x1454488864484df 0x4ec35681ff0a42 0xadc354825b0cf6)))) (q (q (q (w 0x3440a742818572 0x175c355826d02fe 0x1f2c1ce892b01e2 0xadc35787230a26) (w 0x96c33d82bb0572 0x1ad4354813b0d5a 0x81433082810bee 0x3c407d8258829f)) (q (w 0x96c33d813b0d5a 0x9660a782810bee 0x4cc11682a904dd 0xcbc35b858f0312) (w 0x152c18c847b0642 0x9641ce85210a2a 0xa042fb814f0d56 0x96c15d82b9056e))) (q (q (w 0x1ad4354813b0d5a 0x200c0018890829f 0x209423d85790b1e 0x234406b84f30d56) (w 0xafc160818302a6 0x146427086930586 0x175c07887c70aa6 0x17dc15d839d01f6)) (q (w 0xc7c28987cb03fe 0x1ad4354814f00b2 0x4ec35682b9056e 0x814330825b0cf6) (w 0x994101801084b3 0x11ec0bf80b50d6e 0x81433086ab04da 0x17dc07883970756))))) (q (q (q (q (w 0xe7407d85d703fe 0x1abc12286b90576 0x1ab412d867b04b2 0xc7c28987cb0276) (w 0xadc354814f00b2 0x11fc35540118572 0x8bc2dd40118022 0x2d62ff82690956)) (q (w 0x17c040833f07f5 0x186a040c3dd1042 0x3ee118859508ba 0x1a9409dc47b0131) (w 0x1a9c139871b029f 0x180a0ffc1e30e42 0xeac2408697050a 0x1a9c2ea82f303fe))) (q (q (w 0x10fa0ffc1e30e42 0x10ec23485f5037a 0xd041d5812d08aa 0x23741cd82290d36) (w 0x12cc291827b05f2 0x153c2a684e1098a 0x7fc21b850109da 0xe5404285d505e6)) (q (w 0x2160f187210d4e 0x1f5a096c2670015 0x8cc08b810f137a 0x1ed41ef830483ff) (w 0x1d9404580bd121a 0x71c0eb81d9002e 0x7fc060812d0016 0x4bc09a82970536)))) (q (q (q (w 0x4be08587bb050a 0x17d209ac07302b1 0x7042d8858d02c6 0x706241802c82c7) (w 0x3400482311171 0x250a0e3c0d5020e 0xbd40548765021e 0x4b2069c0d3008e)) (q (w 0x14642d5410f84c6 0x3c44ae82e4825b 0x48c2f2868b0c0e 0x5c088811b0d42) (w 0x341a387e88223 0xfb2088c7db0222 0x1d5208dc6f3129e 0xfba091c94704d2))) (q (q (w 0x21ea0b8c74f02e2 0x5c20ebc3af0f0a 0xad20b8c6f3129e 0x135c29a87311006) (w 0x60c37988db0db2 0x48c2e1815b0302 0x251433888d10d42 0x7fe4ae87be83b3)) (q (w 0x179c363859d002e 0x1794350816f04e6 0x81609181d90b86 0x13d439d87f50e15) (w 0x5c02c81c30562 0x8140c481570856 0x5bc483878102e2 0x170c06a86a10bce))))))) (q (q (q (q (q (q (w 0x7642f282730246 0x512088c9470222 0x1a2c08c80d508fe 0x1b6421886d90222) (w 0x48e00884a88223 0x1412002c0110009 0x4428341d98022 0x8be0088756840b)) (q (w 0xb1a122c0110a11 0x440f642598022 0x3fe00880fe83db 0x3ca00ac0110029) (w 0x4449040f38022 0xce008803284b7 0x3f2031c01100c5 0x441be40fd8022))) (q (q (w 0x9be008846e84db 0x1fca008c0110e59 0x9fc023412f825e 0x59e0b3880e808f) (w 0x1a2213fc1430a49 0x19e434586910f1a 0x1dfc4c786708503 0x83c241877d10d2)) (q (w 0x183426485ca851b 0x25dc41e428f8bea 0x99c31e42938922 0x1f7408b80d2853f) (w 0x99431e81f705ea 0xf8c2e4812f04c2 0x34e353814302ca 0x2fc40c80630999)))) (q (q (q (w 0x17244c084bb1062 0x210c243826909ea 0x94c31d87ab0562 0xa6c1a680f10d4e) (w 0xa1400b82330376 0x1eac124829e80c7 0x95438b406380c6 0x77400b86a70d9a)) (q (w 0x2a2031c0630f76 0x51408e81191286 0x2fe031860d0eca 0x1e7414d811d0699) (w 0x8cc06a80d7014e 0x59412880be82cb 0x1eac13182670c7a 0x1be2031c0630c1a))) (q (q (w 0xd342e4873702f6 0x1fbc1ea804301a2 0x1a9c1198283028a 0x10e03180d30c1a) (w 0x35c2e488b10df1 0x1e740b781750182 0x42c08e81190bd6 0x18c069860d0086)) (q (w 0x2f43b940438d4e 0x17cc33985ae80c7 0x22fc1b540bf8cfa 0xdc13b40d3918e) (w 0x205c34f403784ea 0x6b40f8877282cb 0x12ec27a864b0522 0x6ee0a584bd0aea))))) (q (q (q (q (w 0x7c6126824308a9 0x264a032c2fd00c9 0x5b42ea4243865e 0x1a7a0b6c5810b1a) (w 0x5dc33c424d810a 0x33c00942518b16 0x11742b340138a72 0x159a066c153019a)) (q (w 0x22a40668109020e 0x268c4cc81750bc6 0x56c1f4869f132e 0x1cfc21380ec819b) (w 0x12b400840cf83b6 0x85427a852b0c9e 0x1b4c3b984bb0426 0x41e14580c300de))) (q (q (w 0xa4a0bac3d30bbd 0x9d60a1848f06d2 0x1a2c31986fd020d 0x5a083c0c30f9e) (w 0x86400a42778b8a 0x48e09184d48527 0x162214fc7390dc1 0xdb43c442a581ce)) (q (w 0x32c04c42af86ce 0x74c13784848197 0x13d415882870ece 0x218442c84bb075a) (w 0xcac08282530e5e 0x12ec27a821c83a7 0x5a15bc755050f 0x8ac3d982b70876)))) (q (q (q (w 0x103422142b7923a 0xadc0a742b98816 0xc140af849c856f 0xf8c072847b0986) (w 0xadc0b4816b0286 0x57e15b80e50eb2 0x5a619183bb07e1 0x952008c26d0021)) (q (w 0x5c3658715027a 0x11d43cb80a082d7 0x28634780f70512 0xfac13782050375) (w 0x5aa07bc36706e6 0x4ee09d814309f2 0x18ca063c0c70295 0x53a0b5c1990412))) (q (q (w 0x634100413b8276 0x117c2f4884f01e2 0x86409e80a1084a 0x8ac3aa847b00de) (w 0x57c09d80170132 0x99400540a1829e 0xc4400984a10546 0x4fc0758393022a)) (q (w 0x2084364846b0402 0xf241a7815b0e56 0x140c080401387c6 0x5c037821910de) (w 0x1d54387828b0872 0x11ec3d5822b0f66 0x12400980e50792 0x28405183e30792)))))) (q (q (q (q (q (w 0x1d640a1815f0276 0x4e3b080a101ca 0x152050c3b1136d 0xf1c0ba4055831e) (w 0x4ee18684be8203 0xac209ec1fb0291 0x1b8437c828b134e 0xad20afc6830d7e)) (q (w 0x1c9c33e4175843e 0x11ac1338220831b 0xeac3a781bb8406 0x8820fdc09906ae) (w 0xec410185d908d6 0x264100c3570756 0x26c40c681fb0656 0x24b421d420584ce))) (q (q (w 0x1a0c35f86e10de6 0xfc41d587d48413 0x1ccc2e985350542 0x1a2c4af821902c2) (w 0x1b9a0b0c1430d02 0x145412341fb83f6 0x1bc26088470132 0x80408280170876)) (q (w 0xabc2e6420184ce 0x1af43b3806f0976 0x7ec10c80990402 0x5c104820502c2) (w 0x120c04c416184ce 0x19a2100c4d103f7 0x1f1c3c941fb83f6 0x2164241852b06da)))) (q (q (q (w 0xeac0ed83710e7a 0x23fc082809906ae 0x5840fd82010f36 0x5c2a0845682c3) (w 0x13da0fdc1430e2e 0x1b3414582b10c32 0x26c40c681fb0656 0x15f44d986888403)) (q (w 0xfc429b852b033e 0x1a2c1d780390996 0x121c0a186910cfa 0x1842102c2530026) (w 0x26a415742098b72 0x1c1c31d81d30132 0x8140fd82090d9a 0xd20e9c013090e))) (q (q (w 0x96416f82e3096a 0x3f40a340358a1a 0xdd41b3806b045e 0xee401a84cb025a) (w 0x1e0439e83f102d2 0x1cc425d87c70fbe 0xac427a84fb09fa 0x1af437686e70516)) (q (w 0x74c34086270dc6 0x121c129815f0402 0xd6009870102c2 0x1d7418b851d1095) (w 0x414195871706fe 0xdfc065872e81fb 0x26c40c680fd0d9a 0x1a415840fd89a2))))) (q (q (q (q (w 0x192c07f8543035a 0x1ae03580c680d3 0x1ac03480cb10c1 0x1cc426287df02ea) (w 0xebc1f885350a5e 0x1a4433e868b0cba 0x1dfa034c6850c2e 0x3f4243806903ae)) (q (w 0x4c380879b02c2 0x95c3344069806a 0x1a0c370829f0df2 0x1c040b0803500d2) (w 0x155c49f40358026 0xdc413b40698432 0x5a035c67d019e 0x1a24035869100d2))) (q (q (w 0x4c345818d0e02 0x4f42f24069806a 0x50c1e9806b912e 0x230c059824e818f) (w 0x1aa065c3ab0262 0x1aa07ec1430262 0x12443e406b8286 0x3b600980cf01da)) (q (w 0x12fc1d588b5018d 0x5c03780ed0592 0x3f2063c01308c6 0x45403240cb8196) (w 0x254048802900ee 0x3dc08385c30316 0x14d40968321064e 0x84410a805705b2)))) (q (q (q (w 0xa2c3df87f90b3a 0x1bf438b895d00d6 0x5c03781430c66 0x1ccc2e740298602) (w 0x196195821900af 0x32c02480eb0052 0x31c04c801700de 0xa601a80690e02)) (q (w 0x4b40b480f707dd 0x1fe410a82d90a6a 0x1bf438b895d0516 0x1d02035c06f0c66) (w 0x1bc035832b055e 0x67c2b187f080d7 0x2574145825b0a76 0xeac37e870b0e2e))) (q (q (w 0x5c037806500d6 0x264063802905ba 0xa601a80690e02 0xeac1e987770f1d) (w 0x80c13186c280cb 0xdc400b821900ca 0xbda032c0cf04ce 0x143c11f819f006e)) (q (w 0x96c0ec81ed0a76 0x124c22083bb0772 0x15d43ef878112de 0x13ec27e84e90afa) (w 0x252c15884f509ee 0x1b1c03286cd0516 0x1c0401486c50d82 0xe54009848700d2)))))))) (q (q (q (q (q (q (q (w 0x86405a4029806a 0x1bcc04c801708ce 0xa600980290286 0x2641e28577002d) (w 0x120c0a1866309a2 0x26c201ac0290132 0x14f201bc3f303be 0xb5c3f54005800a)) (q (w 0xfec410833e80d3 0x1de06686f080d7 0x1b92048c21b01cd 0x25638885e30ad6) (w 0x5c238888f039d 0x54c2b88154816b 0x1b241f140c782b6 0x1c7c0ae40cb82b6))) (q (q (w 0x32c1c680ef02c6 0x3360c7822c8197 0x19f206dc18501b5 0x1a2073c68b0b8a) (w 0x66c0b540698386 0x1e04049871a81d7 0x245425784fd086e 0x1f544a887c48127)) (q (w 0x542049c093050a 0x10b418d40ed8306 0x2743898061065e 0x3f610d840281ef) (w 0x17fc30380930bf1 0x3dc2d140ff8bea 0x5dc2e441058e22 0x5bc2f241078b46)))) (q (q (q (w 0x9442d741158b86 0x166c0bb85c0825b 0x4e00987b48263 0x4f60a5875b0731) (w 0x177a0a1c4750b49 0x51e0bc862b08ba 0x114c041879f11e5 0x76a041c6490056)) (q (w 0x149a0afc3531156 0xa0b0c235068e 0xed41d9874505c2 0x201c49f81e30042) (w 0x17ac2ee85e30872 0xd0c04f416b8432 0x2544388561092a 0xd433440958dca))) (q (q (w 0xd6324865f0be2 0x1a610680690639 0x17b444f83c50131 0xd401486950d36) (w 0x3fc3054029802e 0xcac01984890c1a 0x17e430385ff0c0a 0xa42f986010bea)) (q (w 0x1632014c701002e 0xd606e81f301f6 0x21b204fc7990cf9 0x19f4485809f0eee) (w 0x62e399836e82eb 0x38e32484d101c5 0x3ec273882d1325 0x6ec3664085810a))))) (q (q (q (q (w 0x1b0436281750066 0x5620c6c2190cfa 0x186c2cb818f80e2 0x72c40981348337) (w 0x12cc07e858d0336 0xdc43a3853509c2 0x58634f8161019e 0x5940b080350d4d)) (q (w 0x5c38080290d3e 0x192432f86950cf2 0x19e201ac14f0bda 0x192432f8695010a) (w 0x5c380869f010b 0x1320b0c0290bda 0x149c3b68053073e 0x12fc131825d0442))) (q (q (w 0x118c06782670722 0x163407d807101ba 0x135c29a84e101fa 0x34430d85970b62) (w 0xd434f80d701aa 0x17b40a781610d32 0x192433c86950cbe 0x26400b87010052)) (q (w 0x13600b80e3006b 0xd4347837701cd 0x3c42994053802e 0x1640ab81590556) (w 0x1cec2748763013a 0x11ec4ac870f0ece 0xa404c80530432 0x14e00b80350456)))) (q (q (q (w 0x14c068837b0b89 0x264014804d0456 0x19ba026c017006a 0x198c04986770066) (w 0x1c04324865d0cd6 0x14e0268017006a 0x9a41d580a51269 0xcc3668065031a)) (q (w 0x1c0433e86c10d8a 0x14c0268017006a 0x43447985ae80cb 0xebc05984d70d02) (w 0x156c42684af0f02 0x1a44344893f0872 0x1d9a052c0930656 0x172206ec2190f8e))) (q (q (w 0x2cc13484af11ea 0x62c02c8159021a 0xcac10c837906ca 0x14c03280290126) (w 0x5c04c8035009a 0xd403285c50e02 0x16f401940e3802e 0xce1bc896b119a)) (q (w 0x2214082845d0165 0x1cc427087df122a 0xcc3a385350a5e 0x35c06a80d10a52) (w 0x29406e80930432 0x13402980650052 0x1c0400b8099006a 0x55c0c2832c81bb)))))) (q (q (q (q (q (w 0xcc0c5805900c2 0x24c195821906ca 0x14c0328029014a 0x5c04c8035009a) (w 0x171406e80e30e02 0xce00b803500ca 0x47c0c740358eaa 0x139c1db8056809b)) (q (w 0x26436386a111b6 0x1ff2029c033002e 0x4d42ca80f10ea6 0x1a844ae804d0ab2) (w 0xcc33881110d16 0x14c00b80290c92 0x165422e8558809b 0x257417980a10bca))) (q (q (w 0x14c02686e70e16 0x1b1c088868b0d42 0xa432480330ce2 0x93c08d404d802e) (w 0x33c1c884bf0756 0x34436386a108c6 0x19c40268701006a 0xd601980290c92)) (q (w 0xd438b824f1131 0x1a2c35087530bca 0xa402680d1129e 0xd601986490ce2) (w 0x167426b87c10139 0x282029c6c711b6 0x179401a86e705e6 0x1c2c4ae805308ba)))) (q (q (q (w 0x35c06885590b86 0x1b1c00b8099009a 0x19c4350868b0222 0xa601486490066) (w 0x4043ea40338986 0xa1414582890df2 0x22142a389ae806b 0x4a437c404d8432)) (q (w 0xa4c142828b006a 0x1bcc00b80330de2 0xa434186290d36 0x902014c6490e02) (w 0x23ac1fd86f7059e 0x60c1e4810d00d6 0x25e41d081ae8067 0x1d201ac18912f6))) (q (q (w 0x214422683a7008a 0x1160c183c9021a 0x3ec01a824d0d31 0x162c07b868880a7) (w 0xa2402a890e80af 0x13414987ab050a 0x247423d86390e1e 0x192401a80990456)) (q (w 0x53c05187b30ec2 0x13601480170026 0x86414981990e89 0xcc487405583c6) (w 0x264c14986eb0512 0xcbc03086390e1e 0x264115830508f6 0x86405187b3009a))))) (q (q (q (q (w 0xa43248761029e 0x1363aa8013002e 0x174414489c708e9 0x197401685f10aee) (w 0x1b92032c6490cbe 0x78c25d86050876 0x86448a886d09ea 0x5942b485d480d7)) (q (w 0x24e33c85f50b62 0x276369806f0285 0x1834404832107ed 0x2fc04e8605032a) (w 0x13ec25d87df03de 0x24c10c891509ea 0x1c0404c80790166 0x286014804d002e))) (q (q (w 0x29614287d50165 0x21b42b1809b0009 0x19c03681e30a16 0x3ac04e81cf0c0a) (w 0x1cec27481ef017e 0x86448a84f50976 0xe240be80a50126 0x26406681910142)) (q (w 0x1c04014804d002e 0x3c43b8807e800b 0xcbc13f81f30a2e 0x1a542c681650d3e) (w 0xa41f486790bea 0x19e44784e7072a 0x1f1c05a83c312b5 0x26449484bb0e76)))) (q (q (q (w 0x14033888f09ce 0x9a40c9406d802e 0xc841fe83f70792 0x5c032804d00da) (w 0x1c32036c0050052 0x27c2da85910186 0x157426e80f680ff 0x1a2439984c10a32)) (q (w 0x24e03f80bf0b16 0x15fc39985190669 0x41204dc8f90da6 0xac444282850faa) (w 0x1f7c26e851509ea 0x24c04d84c10976 0x24a204dc88f00fe 0x5f404d81cf0e76))) (q (q (w 0x19c0368389071a 0x26400284e7111e 0xa402680170e02 0x17d444f819c800b) (w 0x292033c6490cf2 0x1aa036c0b3060e 0x13d425d80bf047a 0xe240ba806d122a)) (q (w 0x26406682690142 0x19400280670432 0x5c3808029009a 0x24c211813c80d7) (w 0x17e2049c88f0432 0x1024134809301a6 0x86404c864900f2 0x134032800500ce))))))) (q (q (q (q (q (q (w 0x1ac44787010052 0x90c3024065802e 0x17cc2fc85fd0b06 0xc1c13a409d911e) (w 0x27403f809b0126 0x223c0328389071a 0x14033821900d6 0xa400b87010132)) (q (w 0x33444b4005809a 0xa2c3df86350b3a 0x1c0403c895d0e2e 0x1a2c350804d0052) (w 0x5c2a086070d8e 0x179c2854065800a 0x84c10a80cd0002 0x10941ae89090c9e))) (q (q (w 0x1c2c3ca84dd09ea 0x12f426084bb12ba 0x170c23f80c30ce6 0x134014838d0132) (w 0x1a2c35086fd0c92 0x5c2a086070d8e 0xfe2000c065000a 0x160c489c302fa)) (q (w 0xe0c1c4817d0379 0x86427f4005800a 0xff42b984650642 0x5c0c48079124e) (w 0x1340008005019a 0x1c42032c0290e02 0x3ac0b58293012a 0x13a43c885750fbe)))) (q (q (q (w 0x13d427b84fb0e76 0xc1c1408573122a 0x2640de806d0756 0x1403283830712) (w 0x121c32480cd002e 0x1c040008029009a 0x1624197828c80cb 0x19e03286490cc6)) (q (w 0x163434f81f30d4d 0x19f2035c6790d2a 0x774027405780ae 0x1843df871300f6) (w 0x166c36288fd065e 0x1f7c25b805700aa 0x13d427d873b0f8e 0x99c131806b122a))) (q (q (w 0x1e405982a900ce 0x894273824b0c92 0x4014804d002e 0x1efa027c0650e02) (w 0x197c3318589120a 0x1b400b80650c92 0x4125804f0712 0x19e014804d0e02)) (q (w 0x1ee23182630b09 0x7840e882fb0389 0x248c01387870636 0x170419780610f7e) (w 0x15c02a859b0d8a 0x1cec3e387df096e 0x1ac48a84f509f6 0x1b4180806700f6))))) (q (q (q (q (w 0xe241c680ef02fa 0x92c00b84e7009e 0xa40268649072a 0x9e03287010002) (w 0x16242e889051369 0x197c32e802d0cc6 0xc2c082404f8c92 0x1f7c02b814d12da)) (q (w 0x1d3427b84fb0aea 0x1cec3e3848d08b2 0xeac0818929084e 0x60c0a883f90642) (w 0x1c0400b807900d6 0x194014804d0002 0x5ac04a809880ab 0x3ac02b81050526))) (q (q (w 0x1f1c3c885750fbe 0x13dc27d873b09d2 0x2cc0ba891509ea 0x192403c806b00aa) (w 0x13400b84e7090e 0xa40328701004e 0x1a7c197808480ab 0x19e34a858d0d32)) (q (w 0x1f5413382490441 0xa4a035c3070406 0x187c36286cd0516 0x15a036c6490cfa) (w 0x1f7c06b81cb123e 0x6c439d84e90f8e 0xa1415384f509f6 0x42413185ef0e9a)))) (q (q (q (w 0x8e4189824101e2 0x13c0e381830206 0xa4c04a816a80f7 0x1f7c0758057020a) (w 0x13a43e387910aea 0x13d427b84fb0e76 0x1b403d80b3122a 0x3bc04c806700d6)) (q (w 0x1541c18389071a 0x1940138017009e 0x121c01486490e02 0x1aa013c001009a) (w 0x120438b83ab1042 0x5c0f182f30662 0x1b9c04c847f0e16 0x33400285e70bca))) (q (q (w 0xa4345804d0312 0x192401386710d8e 0x179c0ff404f8002 0x1b1c35080290066) (w 0x167400086490ce2 0x15600b8027009e 0x1efc19080ed0bcd 0x1b9c385895d1326)) (q (w 0x5c27383b700aa 0x1a2c363804f0b3a 0x13400080270d42 0x11740d740018052) (w 0xbc05940278462 0x136c3ca827908f6 0x70c03b81e30fea 0x16402081af0856)))))) (q (q (q (q (q (w 0x23446c855f01e2 0x9c0728083002e 0xac009815b0742 0x10aa014c6490002) (w 0x6bc10c88f70386 0x16402085730166 0x9c37b855f00be 0x5c01a815b0742)) (q (w 0x401580130052 0x14c34a402f8c92 0x3a026c0170cf2 0x2b440a81f10392) (w 0x1f40d7842b0852 0x6a409f839305de 0x1b52027c3a10372 0x8ac3d5808711da))) (q (q (w 0x267402780b308f6 0x1c04017804d0cfe 0xe840138029006a 0xac00980e502b6) (w 0x16a014c6490002 0xa400080e508f6 0xc1c2278838805f 0x2ec093838b083a)) (q (w 0x1eac1aa870e806b 0x11ec182822b0f66 0x6c005825f006a 0x98411d81cb0046) (w 0x164020807504ca 0x56c06886f70abe 0xbc00b84e701ca 0x4324802b0026)))) (q (q (q (w 0xcc033400b8052 0x401585b102da 0x5dc2e3401b8c92 0x1c0400d847b060a) (w 0xa401780170016 0x1d5400080e50026 0x8b4134815c8017 0x2c13481628027)) (q (w 0x8e32480010056 0x401582690955 0x8c009800b0c92 0x4015800b02b6) (w 0x5ec0a340138c92 0x234095823101f6 0x56c1d082690b6e 0x8c13481788047))) (q (q (w 0x1a82011c6490056 0xe0c09f4029822a 0x266a017c1b90266 0x13d439d80eb002a) (w 0x15cc33f82191372 0x5c01780b30112 0x1411682690052 0x8c324802b02b6)) (q (w 0x56000800b0026 0x18f2014c9830d41 0x6c431085270e96 0x1d2c083402f834a) (w 0x235c01d805907ba 0x13ac13d403582b6 0x3c402c82290ec6 0x72c0a9815704be))))) (q (q (q (q (w 0x78c01a802f01ae 0x5c273801b0262 0x99c13180b90e02 0xcc19082cb0692) (w 0x4b401486e902a2 0x2c009802304d2 0x540ad86490056 0x5b42d840138002)) (q (w 0x9a4009801b8b02 0x4015800b002a 0x5a400840018c92 0xe8422e89a48017) (w 0x460ad81790b6e 0x7aa009c595004d 0x9cc000401582be 0x9e14c80008047))) (q (q (w 0x2014c2970001 0x45c000402f824a 0xd609080008067 0x201dc11d0001) (w 0x46400040418216 0x13e13e8000809b 0x2029c2830001 0xa7400040558466)) (q (w 0x16e14d800080af 0x202fc7b90001 0x1d9400040659056 0x1ae3af800080cf) (w 0x2036c7370001 0x22dc00040758f06 0x1ee453800080ef 0x203ec88b0001)))) (q (q (q (w 0x1eec000407f8282 0x2163e880008107 0x2043c2370001 0x75400040938f16) (w 0x2661a68000812b 0x204dc61d0001 0x14b4000409d8ed2 0x2863f98000813f)) (q (w 0x2052c1bf0001 0x79c00040ad8aa2 0x2d63d380008167 0x205cc2f50001) (w 0x8c01c40af815e 0xe60d080008047 0x205dc1450001 0x20fc00040a7814e))) (q (q (w 0x30e07c8000817f 0x2060c0c10001 0x9400040d3834e 0x3761388000804b) (w 0x2071c33b0001 0x2a400040e783f2 0x3ae44a80008153 0x2076c8a10001)) (q (w 0x7c0004047808e 0x2060408000803f 0x207bc12f0001 0x10c00040f98cca) (w 0xbc41d5809e8003 0x1c3c219871c8087 0x1b2c055870e81f7 0x4404640ab81f6))))))))) (q (q (q (q (q (q (q (w 0xa402d81728023 0x3340b14029814a 0x8c3cd40a582ba 0x1a2066c20f0efe) (w 0x13d420f873b0f8e 0x1a610c874d0a36 0xbc41d5809f0ba1 0x146444e88c3077a)) (q (w 0x25c091409f8a6a 0x86414a8630812f 0x1a6195806881f7 0x255c037847f0da2) (w 0x3f63ed8017129a 0x864037806304bd 0x9c45286c3001e 0x9403f80b5050a))) (q (q (w 0x116c1488492801f 0x245c0e880030a8a 0x13644bf8329064a 0x188c001c439127e) (w 0x15ec15c86d70dbe 0x86423f87330aba 0x121c129806f129a 0x111c07e8267001e)) (q (w 0x10f4031c957002e 0x71404b814880ff 0x13d40f280190976 0xacc3fc87870ee6) (w 0x6dc0e683a5050a 0x1bc1298025001e 0x86423c86390e1e 0x64001871c8033)))) (q (q (q (w 0x15ec38786390e06 0x1bc39984790aba 0x1fc32c821904a6 0x18c07e8017088e) (w 0x3e41e088528007 0xc3ed4019804a 0x9c1e040038f46 0x18e01288a3004f)) (q (w 0x109414281dd009d 0x13e05e825d0ee6 0x14ac00582150355 0x12c029400b89ea) (w 0xa029c7e90752 0x34c17f40038112 0x22d203fc003006a 0x1b3c36885db0762))) (q (q (w 0x1fc35d86d90d2e 0xc00b82670166 0x604075407f841e 0x1a203fc00300fe) (w 0x1a5c368859300c2 0x5c034c6bb0db2 0x259a03fc47f00fe 0x36c0aa4097877a)) (q (w 0x1b3a038c07102b2 0x18c41d78285008e 0x86436b8439109a 0x1aec36c877b0656) (w 0x11fc4a686d10dbe 0x16426c894c808f 0x35403e88730386 0x11fc023800d0222))))) (q (q (q (q (w 0x35c09a8068808f 0x1fc0018017008e 0x1aea023c47f088e 0x5c4a686d1130a) (w 0xd402087e108fe 0x11e001807f008e 0x11a034c47f0ef5 0x1da023c0a30112)) (q (w 0x2454105828503ba 0x7a03bc73109c2 0x55421488d90022 0x1cc0aa401182b6) (w 0x1f60c488b880e7 0xc05982670145 0x157403b86ce80ff 0x18419787130a22))) (q (q (w 0x1b5c36f85930872 0x253423f86bb0db2 0x5c00180b389ce 0x1a4412807f016b) (w 0x1fe0018047088e 0x3421480d500f9 0x11c001844700fe 0x1ce0c48072801b)) (q (w 0x1cc08780250165 0x11c00684470146 0x3604480170006 0x25403d816f0b51) (w 0x1a2039c04d0076 0x11c0c484470742 0xc006804d0076 0x43c0d980e080d3)))) (q (q (q (w 0xec0238267004a 0x111c001800d009a 0x104034801b016a 0xe0518003001a) (w 0x28c0018269088d 0x2f407880ba8007 0xe400b85cd0292 0xe400b806f0006)) (q (w 0x17b40b3400d8006 0x6e34d86950b62 0x19dc016883b0ba1 0x1a60718226808f) (w 0xf1203ec3ab01c5 0x15dc331866909a2 0x12ac00b820f0906 0xa1448a407f8f5a))) (q (q (w 0x1441ec87d50ce2 0x11c001801700f2 0x15dc0a584bb09ea 0x3143be87610906) (w 0x3a403f8017041e 0x6c34b40478f5a 0x1f408d401b802e 0xe403a846304ce)) (q (w 0x14ac00d821d0eaa 0x11c00684bb09ea 0x1ed2028c4ab0006 0xc00b805101fe) (w 0xcc05d40518956 0xdc0058969009e 0x253c37986fd0236 0x14ac02880010b86)))))) (q (q (q (q (q (w 0x13d400d821d10ce 0x3426084dd0976 0x12ac001803900de 0x1d1a005c017008e) (w 0x22fc30388230a62 0x17d42ff85fb06f2 0x144000800b0b4e 0x11c01c80170956)) (q (w 0xa1c006400b8006 0x3e065800e8037 0x36430d802f0175 0x126024813e806f) (w 0x7f424b808f0756 0x122027c003050a 0x7a40fa808b07ea 0x39c00e804f0106))) (q (q (w 0x72c087826300ce 0x68c01b80070182 0x8c2ba87df0d32 0xe400684bd0982) (w 0x421c80c30d2e 0x2c2fa8267001e 0x1a840018047002e 0x3e00580a50d3e)) (q (w 0x15405d87190135 0x3c3ac401d8006 0xcc435400f8d2e 0x6400080230dce) (w 0xc00b86d904ce 0x3400d84bb09ea 0x3c00e800b014a 0x6c3aa400d808e)))) (q (q (q (w 0x39423d849c8033 0x3c023800d0032 0xdc405880de801b 0xfdc24980bd03da) (w 0xc942ba8067077e 0x1e34010832105c2 0xa5407d84f70396 0xbc2e5828f0a72)) (q (w 0x65401185fd0066 0x99c0318001117e 0x181401c80170c0e 0x29400180c3090e) (w 0x3c023801d0016 0x1ed400685fb0b4e 0x2404e400b801a 0x5e40208071018e))) (q (q (w 0x1a62004c003011a 0x20b4056832f036a 0x10dc18684e70b1a 0x3bc1838113037a) (w 0x118c0d480790712 0xc350869f0d2a 0x1ec0aa400d802e 0xf5405d400f803e)) (q (w 0xc02a803501da 0x57c3b680ec8037 0x118c2938087106a 0x76001805500ea) (w 0x12c07a83ab0159 0x2fc00d8011050a 0xc02a803501da 0x26cc16283ec8043))))) (q (q (q (q (w 0x2a434c8401075e 0x1a7c00e80010042 0x1a5400580030d42 0x1a6c34b83790efa) (w 0x262010c9530b62 0x15401a80bf0492 0x98c03d80988047 0x2a420d806701ae)) (q (w 0x3400f806d0046 0x254c00180c300aa 0x36005877d0042 0x24e427283790b89) (w 0x83c00484310f86 0x2600b800d0016 0xf1c103813b0935 0x19da010c00308c6))) (q (q (w 0xcbc010855d127e 0x19bc01a867100ee 0x142c48061042e 0x1184002c0170cc6) (w 0x2bc0638009001a 0x863b0800b006a 0x10dc14288570b11 0xc1c08987d5037a)) (q (w 0x118c0d480790712 0x19c410c802b0006 0x183c33b4023802e 0x174433886670046) (w 0xac331866f005a 0x8400b800d08c2 0x263b0800b0012 0xe0426185c50ea9)))) (q (q (q (w 0xc01c801d803a 0xc40474021802e 0xb2418781b70446 0x65c01083e7055a) (w 0x2b40aa8345026e 0x12c3a1803f00a6 0x2fc008800703ee 0x2c01a801b01da)) (q (w 0xc0048055001a 0x2c00e8016800f 0xc0048039001a 0x1b842788472803b) (w 0x1e040b888c30bbe 0x1f8443584f709fa 0x5c05d80f10082 0xc000803900aa))) (q (q (w 0x340048007003a 0x20d405440018016 0x26400983048043 0x7dc3df80210492) (w 0xa1401d80a103ba 0x406b80a7111a 0x34005801d0152 0xc004803900aa)) (q (w 0x42000c007002e 0x2c000808d0082 0x1efc18240018012 0x15441a87a0800f) (w 0x3b402582068023 0xc02a80350036 0xc140ee87be8027 0x22340de803b0142))))))) (q (q (q (q (q (w 0x106c0428067080a 0x4400980a90692 0x30c0d480dd050a 0xe4006800b004a) (w 0x400b80030012 0x11412482ac8023 0x3b405f882503ee 0xc02a80350036)) (q (w 0xec02d80988027 0x29c4468249106a 0x15420d806701ae 0xa1441280068037) (w 0x28405c809b03ba 0x5c001803900aa 0x22344a18066800f 0x6c003803b009a))) (q (q (w 0xc00880130152 0x4004800d0016 0x5540fb87428003 0x1e00180a10172) (w 0x10403983a10b01 0x24000815b000e 0x1cf2000c00b001a 0x1a2003c93f0a62)) (q (w 0x118c09c826b079e 0x40018027019e 0x1d0402183628013 0x25c2e8866300de) (w 0x1344003400b802e 0x2433b800b06ce 0x83c00b866f0ce2 0x1e23086690cbe)))) (q (q (q (w 0x4e439f841f0ef1 0x15c3e2834b086e 0x4013826b0442 0x5c33882190006) (w 0x1c230865f019a 0x2003c7610f5a 0x644a9400b84d2 0x340058006801b)) (q (w 0x220c2444011800e 0x2c00b860b0c0e 0x1c00885f50bfe 0x2008c0e9000f) (w 0x11ec05b401384ca 0x4400380e50002 0xc1c68078800f 0x1c008c7610002))) (q (q (w 0xccc1a882448033 0x261c0798493066e 0x19c40648439127e 0x15742bd83df00ba) (w 0x174433b8749052a 0x19ac016866f0b12 0x83c3be84830c26 0x400c80170322)) (q (w 0x1eb400c80cd000e 0x2c006401981d2 0xa405c400d8032 0x1524105401b8066) (w 0x1d5423d82190156 0x4c0ee801b12a6 0x3941f1808101ee 0x2c000800d02b6))))) (q (q (q (q (w 0xe400b806f000e 0x1ed2003c0030032 0x1e00380190016 0x106418a81390e7d) (w 0x80c02b80150f8a 0x9c13580870442 0xc000800908c6 0x1dfc04f86628013)) (q (w 0x55402c80770906 0x5c10c820f006a 0x1dfc04b85d08017 0x5fc006c48310d2) (w 0x83c00087c30016 0x83c3be8431002e 0x3a005c0070012 0x16340c288a90126))) (q (q (w 0x1a8435386990122 0x400b869b0d3e 0xf40aa4013800e 0x17c454848300d6) (w 0xa943cd40158002 0x5424188690efe 0x4c10c820f0f86 0x5c00380090016)) (q (w 0x83c00687c28033 0x640bf8013002e 0x2c00380090002 0x260748761128e) (w 0x194007801f1319 0x44004400b830e 0x2c2418004801b 0x240038001041e)))) (q (q (w 0xb2c0e083e4800b 0xff41078005002a 0x1c0048187071a 0x3a43b0800d0002) (w 0x1340e581ae800b 0x19c05d82690076 0xc003800501a2 0x2)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h92 h95 h96 h97 h107 h115 h119 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1119 82),Z2488,Z3973⟩,⟨Z383,(R (R Z1497 u95 95) u125 125),(R u63 (R u59 Z3031 59) 63),Z4055⟩,⟨Z632,Z1905,Z3632,Z4148⟩,⟨Z805,Z2242,Z3896,Z805⟩⟩,⟨⟨(R u65 Z126 65),Z1202,Z2664,(R Z3994 u103 103)⟩,⟨(R u65 Z434 65),Z1545,(R (R Z3227 u125 125) u128 128),(R (R Z4075 u96 96) u120 120)⟩,⟨Z660,Z2011,Z3738,Z660⟩,⟨(R u82 (R u65 Z859 65) 82),Z2320,Z3916,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),(R (R Z2880 u55 55) u64 64),(R Z4018 u87 87)⟩,⟨Z518,(R u34 Z1715 34),Z3464,(R Z4106 u103 103)⟩,⟨Z723,Z2064,Z3794,Z723⟩,⟨(R u82 (R Z916 u66 66) 82),Z2351,(R Z3935 u117 117),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z310,(R u92 Z1423 92),Z2989,Z4036⟩,⟨Z593,(R u34 Z1811 34),Z3543,Z4124⟩,⟨Z781,(R u98 Z2161 98),Z3848,Z781⟩,⟨Z1037,Z2375,Z3954,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2551 18) 34),Z3978⟩,⟨Z399,Z1503,(R u59 Z3079 59),(R Z4060 u117 117)⟩,⟨Z646,(R u98 Z1932 98),Z3641,Z4152⟩,⟨Z812,Z2266,Z3901,Z812⟩⟩,⟨⟨Z172,Z1235,(R u115 Z2682 115),Z3999⟩,⟨(R u65 Z447 65),(R Z1549 u96 96),Z3325,(R Z4079 u103 103)⟩,⟨Z669,Z2017,Z3756,Z669⟩,⟨(R u18 Z890 18),(R (R Z2328 u111 111) u125 125),Z3921,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R u82 Z1325 82) 92),Z2912,(R (R Z4023 u87 87) u107 107)⟩,⟨Z530,(R u98 Z1735 98),Z3489,(R Z4111 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2112 u97 97) u107 107),Z3803,(R (R Z748 u31 31) u47 47)⟩,⟨(R u115 Z952 115),Z2359,Z3939,(R u115 Z952 115)⟩⟩,⟨⟨Z317,(R u92 Z1430 92),Z2997,Z4041⟩,⟨(R u92 Z601 92),(R u98 Z1837 98),Z3589,Z4130⟩,⟨Z785,(R u59 Z2184 59),Z3856,Z785⟩,⟨Z1057,Z2435,Z3959,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,(R u98 (R u82 Z2577 82) 98),(R Z3982 u87 87)⟩,⟨Z403,Z1513,(R (R Z3198 u61 61) u64 64),Z4064⟩,⟨Z651,(R u98 Z1943 98),Z3680,(R Z4161 u117 117)⟩,⟨Z821,(R Z2271 u107 107),(R Z3906 u103 103),Z821⟩⟩,⟨⟨(R Z191 u66 66),Z1273,(R (R Z2722 u55 55) u61 61),(R Z4008 u117 117)⟩,⟨Z471,(R (R (R Z1629 u28 28) u31 31) u64 64),Z3337,Z4088⟩,⟨Z702,Z2025,Z3762,Z702⟩,⟨(R u82 Z902 82),Z2333,(R Z3925 u96 96),(R u82 Z902 82)⟩⟩,⟨⟨Z275,(R u82 Z1332 82),(R (R Z2959 u123 123) u125 125),(R Z4027 u87 87)⟩,⟨Z544,(R u98 Z1740 98),Z3498,(R Z4115 u107 107)⟩,⟨(R Z772 u111 111),(R u34 Z2134 34),Z3823,(R Z772 u111 111)⟩,⟨(R u18 Z974 18),Z2364,Z3944,(R u18 Z974 18)⟩⟩,⟨⟨Z328,(R (R u92 Z1446 92) u96 96),Z3013,(R Z4046 u120 120)⟩,⟨Z618,Z1852,Z3596,(R Z4136 u117 117)⟩,⟨Z790,Z2223,Z3868,Z790⟩,⟨(R u18 Z1089 18),(R (R Z2459 u47 47) u64 64),Z3964,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1191,(R u119 (R u115 Z2621 115) 119),Z3986⟩,⟨(R u1 Z420 1),Z1533,Z3222,(R Z4069 u96 96)⟩,⟨Z656,(R (R Z1979 u47 47) u55 55),Z3688,Z4165⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2299 u47 47) u61 61),Z3911,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1282,Z2755,Z4013⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1666 1) 34),Z3434,Z4101⟩,⟨Z718,Z2031,Z3767,Z718⟩,⟨(R u82 Z909 82),Z2341,Z3930,(R u82 Z909 82)⟩⟩,⟨⟨Z300,(R u59 Z1361 59),Z2965,(R Z4032 u87 87)⟩,⟨(R Z560 u107 107),Z1751,Z3536,(R (R Z4120 u107 107) u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2154 98),Z3830,(R (R Z776 u95 95) u111 111)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2369,(R Z3949 u103 103),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z353,(R (R Z1471 u31 31) u61 61),(R u63 (R u59 Z3019 59) 63),(R Z4050 u96 96)⟩,⟨Z622,Z1875,Z3616,Z4140⟩,⟨Z795,Z2230,Z3877,Z795⟩,⟨(R u82 Z1108 82),(R (R Z2484 u111 111) u128 128),(R Z3969 u103 103),(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1120 82),(R Z2512 u51 51),Z3974⟩,⟨Z385,(R (R Z1499 u95 95) u125 125),(R u63 (R u59 Z3037 59) 63),Z4056⟩,⟨Z633,(R u34 Z1910 34),Z3633,Z4149⟩,⟨Z807,Z2261,Z3897,Z807⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1230 u87 87) u96 96) u120 120),Z2665,(R Z3995 u107 107)⟩,⟨(R u65 Z437 65),Z1546,(R Z3229 u128 128),(R Z4076 u96 96)⟩,⟨Z663,Z2013,Z3739,Z663⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2323 u111 111) u125 125),Z3917,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1316 82) 92),(R (R Z2881 u55 55) u64 64),(R (R Z4019 u87 87) u96 96)⟩,⟨Z519,(R u34 Z1716 34),Z3465,(R Z4107 u103 103)⟩,⟨Z724,Z2065,Z3799,Z724⟩,⟨Z917,Z2356,(R Z3936 u120 120),Z917⟩⟩,⟨⟨Z314,(R u92 Z1424 92),Z2992,(R Z4038 u103 103)⟩,⟨(R u92 Z594 92),(R u34 Z1813 34),Z3553,Z4125⟩,⟨Z782,(R u59 Z2173 59),Z3849,Z782⟩,⟨Z1038,Z2377,(R Z3956 u117 117),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),Z3979⟩,⟨Z400,Z1504,(R u92 Z3113 92),(R Z4061 u120 120)⟩,⟨Z647,(R u98 Z1936 98),Z3661,(R (R Z4158 u117 117) u120 120)⟩,⟨Z814,Z2267,Z3902,Z814⟩⟩,⟨⟨Z184,Z1259,(R Z2699 u120 120),Z4000⟩,⟨(R u65 Z449 65),(R Z1550 u96 96),Z3327,(R Z4081 u107 107)⟩,⟨Z671,Z2019,Z3758,Z671⟩,⟨(R u18 Z891 18),Z2329,(R Z3922 u87 87),(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u82 Z1328 82) 92),(R u59 Z2916 59),(R Z4024 u87 87)⟩,⟨Z531,(R u98 Z1736 98),Z3493,(R Z4112 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2114 u97 97) u107 107),Z3806,(R (R Z749 u31 31) u47 47)⟩,⟨(R u115 Z963 115),Z2361,Z3940,(R u115 Z963 115)⟩⟩,⟨⟨Z318,(R u92 Z1440 92),Z2998,Z4042⟩,⟨Z606,(R u98 Z1838 98),Z3591,Z4131⟩,⟨Z787,(R u59 Z2186 59),Z3857,Z787⟩,⟨(R (R Z1072 u87 87) u117 117),Z2446,Z3960,(R (R Z1072 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1184,(R u98 (R u82 Z2583 82) 98),Z3983⟩,⟨Z404,Z1515,(R (R Z3199 u61 61) u64 64),(R Z4065 u96 96)⟩,⟨Z652,(R u98 Z1944 98),Z3682,(R Z4162 u120 120)⟩,⟨(R Z824 u96 96),(R Z2273 u107 107),(R Z3907 u107 107),(R Z824 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R (R Z2724 u55 55) u61 61),(R Z4009 u120 120)⟩,⟨Z486,(R (R Z1630 u31 31) u64 64),Z3339,(R Z4093 u117 117)⟩,⟨Z704,Z2027,Z3763,Z704⟩,⟨(R u82 Z903 82),Z2335,Z3926,(R u82 Z903 82)⟩⟩,⟨⟨Z276,Z1341,(R (R Z2960 u123 123) u125 125),(R (R Z4029 u87 87) u117 117)⟩,⟨Z546,(R u98 Z1742 98),Z3500,(R Z4116 u107 107)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2145 98),Z3826,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z983 18),Z2365,Z3945,(R u18 Z983 18)⟩⟩,⟨⟨Z331,Z1447,Z3015,Z4047⟩,⟨Z619,Z1866,Z3613,(R Z4137 u120 120)⟩,⟨Z791,Z2224,Z3873,Z791⟩,⟨(R u18 Z1094 18),(R (R Z2460 u47 47) u64 64),Z3965,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1192,(R u119 (R u115 Z2633 115) 119),(R Z3988 u96 96)⟩,⟨(R u1 Z423 1),Z1534,(R (R Z3224 u125 125) u128 128),(R Z4070 u96 96)⟩,⟨Z657,(R (R Z1982 u47 47) u55 55),Z3719,Z4166⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2300 u47 47) u61 61),(R Z3913 u117 117),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1286,Z2756,Z4015⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1668 1) 34),Z3460,(R (R Z4103 u103 103) u107 107)⟩,⟨Z719,Z2052,Z3773,Z719⟩,⟨(R u82 Z910 82),Z2343,Z3931,(R u82 Z910 82)⟩⟩,⟨⟨Z307,(R u92 Z1369 92),Z2971,(R Z4033 u87 87)⟩,⟨(R Z562 u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3538,(R Z4121 u107 107)⟩,⟨Z777,(R u98 Z2157 98),Z3831,Z777⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2370,(R Z3950 u107 107),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z377,(R (R Z1473 u31 31) u61 61),(R u63 (R u59 Z3024 59) 63),Z4051⟩,⟨Z628,Z1877,Z3617,(R Z4144 u117 117)⟩,⟨Z796,Z2233,Z3879,Z796⟩,⟨(R u82 Z1109 82),(R (R Z2485 u111 111) u128 128),(R Z3970 u107 107),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),(R (R Z2539 u97 97) u117 117),(R Z3976 u117 117)⟩,⟨Z386,Z1500,(R u59 (R Z3042 u51 51) 59),Z4057⟩,⟨Z634,(R u34 Z1916 34),Z3635,Z4150⟩,⟨Z808,Z2262,Z3899,Z808⟩⟩,⟨⟨Z139,(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z2671 u51 51),(R Z3996 u107 107)⟩,⟨(R u65 Z443 65),(R Z1547 u96 96),Z3317,(R Z4077 u96 96)⟩,⟨Z664,Z2014,Z3741,Z664⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2325 u111 111) u125 125),Z3918,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),(R (R Z2883 u55 55) u64 64),(R Z4020 u87 87)⟩,⟨Z522,(R u34 Z1720 34),Z3467,(R (R Z4109 u103 103) u117 117)⟩,⟨Z735,Z2096,Z3800,Z735⟩,⟨(R Z941 u51 51),Z2357,Z3937,(R Z941 u51 51)⟩⟩,⟨⟨Z315,(R u92 Z1428 92),Z2994,(R Z4039 u107 107)⟩,⟨Z595,(R u98 Z1826 98),Z3560,(R Z4128 u117 117)⟩,⟨Z783,(R u59 Z2178 59),Z3852,Z783⟩,⟨Z1039,Z2380,(R Z3957 u120 120),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),Z3980⟩,⟨Z401,Z1507,(R (R Z3118 u123 123) u128 128),Z4062⟩,⟨Z648,(R u98 Z1937 98),Z3663,(R Z4159 u117 117)⟩,⟨Z816,Z2268,(R Z3903 u96 96),Z816⟩⟩,⟨⟨Z185,Z1262,Z2710,Z4003⟩,⟨(R u65 Z450 65),(R Z1552 u96 96),Z3328,Z4083⟩,⟨Z687,Z2020,Z3759,Z687⟩,⟨(R u18 (R Z900 u2 2) 18),Z2331,Z3923,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z244,(R u92 (R u82 Z1329 82) 92),(R u59 Z2926 59),(R Z4025 u87 87)⟩,⟨Z539,(R u98 Z1737 98),Z3495,(R Z4113 u103 103)⟩,⟨Z752,(R u34 Z2128 34),Z3808,Z752⟩,⟨Z970,Z2362,Z3942,Z970⟩⟩,⟨⟨Z319,(R (R u92 Z1441 92) u96 96),Z3003,Z4043⟩,⟨(R u92 Z607 92),(R u98 Z1839 98),Z3594,Z4132⟩,⟨Z788,(R u59 Z2190 59),Z3861,Z788⟩,⟨Z1076,(R (R Z2456 u47 47) u64 64),Z3962,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1187,(R u98 (R u82 Z2586 82) 98),Z3984⟩,⟨Z405,Z1516,(R (R Z3200 u61 61) u64 64),(R (R Z4067 u96 96) u103 103)⟩,⟨Z653,(R u98 Z1948 98),Z3684,(R Z4163 u120 120)⟩,⟨(R Z826 u96 96),Z2276,Z3908,(R Z826 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1277,(R (R Z2726 u55 55) u61 61),(R Z4010 u120 120)⟩,⟨Z497,(R (R (R Z1631 u28 28) u31 31) u64 64),Z3341,(R Z4095 u120 120)⟩,⟨Z705,Z2028,Z3764,Z705⟩,⟨(R u82 Z906 82),Z2337,(R Z3928 u103 103),(R u82 Z906 82)⟩⟩,⟨⟨Z287,(R u59 Z1356 59),(R (R Z2961 u123 123) u125 125),(R (R Z4030 u87 87) u120 120)⟩,⟨Z550,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3505,(R Z4117 u107 107)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2148 98),Z3827,(R (R Z774 u95 95) u111 111)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2367,(R Z3946 u96 96),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z1469 u31 31) u61 61),Z3016,Z4048⟩,⟨Z620,Z1868,Z3614,Z4138⟩,⟨Z793,Z2228,Z3874,Z793⟩,⟨(R u82 Z1103 82),Z2476,(R Z3966 u96 96),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1197,(R (R u115 Z2644 115) u123 123),Z3991⟩,⟨(R u1 Z424 1),Z1535,(R (R Z3225 u125 125) u128 128),(R Z4072 u96 96)⟩,⟨Z658,(R (R Z1983 u47 47) u55 55),Z3733,Z4167⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2302 u47 47) u61 61),(R Z3914 u120 120),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),Z2799,Z4016⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),Z3462,(R Z4104 u103 103)⟩,⟨Z720,Z2055,Z3774,Z720⟩,⟨(R u82 Z912 82),Z2345,Z3932,(R u82 Z912 82)⟩⟩,⟨⟨Z308,(R u92 Z1370 92),Z2977,Z4034⟩,⟨(R Z564 u107 107),Z1799,Z3540,(R Z4122 u107 107)⟩,⟨Z778,(R u98 Z2158 98),Z3832,Z778⟩,⟨Z1023,Z2371,Z3951,Z1023⟩⟩,⟨⟨Z378,(R (R Z1495 u95 95) u125 125),(R u63 (R u59 Z3025 59) 63),(R Z4053 u103 103)⟩,⟨Z630,Z1887,Z3618,(R Z4145 u120 120)⟩,⟨Z797,Z2236,Z3881,Z797⟩,⟨(R u82 Z1113 82),(R (R Z2486 u111 111) u128 128),Z3971,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1126,Z2541,(R Z3977 u120 120)⟩,⟨Z395,Z1501,Z3071,Z4058⟩,⟨Z645,(R u34 Z1922 34),Z3639,Z4151⟩,⟨Z810,Z2265,(R Z3900 u87 87),Z810⟩⟩,⟨⟨Z146,(R (R (R Z1233 u87 87) u96 96) u120 120),(R u115 Z2681 115),Z3997⟩,⟨(R u65 Z446 65),(R Z1548 u96 96),Z3318,(R Z4078 u96 96)⟩,⟨Z666,Z2016,Z3745,Z666⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2326 u111 111) u125 125),Z3919,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),(R (R Z2884 u55 55) u64 64),(R (R Z4022 u87 87) u103 103)⟩,⟨Z529,(R u34 (R Z1729 u2 2) 34),Z3488,(R (R Z4110 u103 103) u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),Z2109,Z3801,(R (R Z747 u31 31) u47 47)⟩,⟨Z951,Z2358,Z3938,Z951⟩⟩,⟨⟨Z316,(R u92 Z1429 92),Z2995,Z4040⟩,⟨(R u92 Z599 92),(R u98 Z1836 98),Z3561,(R Z4129 u120 120)⟩,⟨Z784,(R u59 Z2180 59),Z3854,Z784⟩,⟨Z1044,Z2381,Z3958,Z1044⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1155 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),(R Z3981 u87 87)⟩,⟨Z402,Z1510,Z3177,Z4063⟩,⟨Z650,(R u98 Z1942 98),Z3665,(R Z4160 u117 117)⟩,⟨Z818,Z2269,Z3904,Z818⟩⟩,⟨⟨(R Z190 u66 66),Z1268,(R (R Z2721 u55 55) u61 61),Z4004⟩,⟨(R u65 Z452 65),(R (R (R Z1628 u28 28) u31 31) u64 64),Z3335,Z4085⟩,⟨Z700,Z2021,Z3761,Z700⟩,⟨(R u82 Z901 82),Z2332,Z3924,(R u82 Z901 82)⟩⟩,⟨⟨Z247,(R u82 Z1331 82),Z2947,(R Z4026 u87 87)⟩,⟨Z543,(R u98 Z1739 98),Z3496,(R Z4114 u107 107)⟩,⟨(R Z771 u95 95),(R u34 Z2131 34),Z3809,(R Z771 u95 95)⟩,⟨(R u18 Z971 18),Z2363,(R Z3943 u87 87),(R u18 Z971 18)⟩⟩,⟨⟨Z320,(R (R u92 Z1442 92) u96 96),Z3004,(R Z4045 u117 117)⟩,⟨Z613,(R u98 Z1840 98),Z3595,Z4134⟩,⟨Z789,(R Z2192 u47 47),Z3866,Z789⟩,⟨(R u18 Z1087 18),(R (R Z2458 u47 47) u64 64),(R Z3963 u87 87),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1190,(R u98 (R u82 Z2587 82) 98),Z3985⟩,⟨(R u1 Z417 1),Z1532,(R (R Z3201 u61 61) u64 64),(R (R Z4068 u96 96) u107 107)⟩,⟨Z654,Z1962,Z3686,(R Z4164 u120 120)⟩,⟨(R Z829 u96 96),(R (R Z2297 u47 47) u61 61),Z3909,(R Z829 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1280,Z2753,Z4012⟩,⟨Z498,(R u34 (R u1 Z1663 1) 34),Z3395,Z4099⟩,⟨Z713,Z2030,Z3765,Z713⟩,⟨(R u82 Z907 82),Z2339,(R Z3929 u107 107),(R u82 Z907 82)⟩⟩,⟨⟨Z288,(R u59 Z1357 59),(R (R Z2964 u123 123) u125 125),(R Z4031 u87 87)⟩,⟨Z555,Z1746,Z3525,(R (R Z4119 u107 107) u117 117)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2151 98),Z3829,(R (R Z775 u95 95) u111 111)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2368,Z3947,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z1470 u31 31) u61 61),Z3017,Z4049⟩,⟨Z621,Z1874,Z3615,Z4139⟩,⟨Z794,Z2229,Z3875,Z794⟩,⟨(R u82 Z1107 82),(R (R Z2482 u111 111) u128 128),Z3967,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1200,Z2647,(R Z3993 u103 103)⟩,⟨(R u1 Z426 1),Z1536,(R (R Z3226 u125 125) u128 128),(R (R Z4074 u96 96) u117 117)⟩,⟨Z659,(R (R Z1984 u47 47) u55 55),Z3735,Z659⟩,⟨(R u18 (R u1 Z840 1) 18),Z2307,Z3915,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),(R (R Z2802 u117 117) u120 120),(R Z4017 u87 87)⟩,⟨Z513,(R u34 Z1714 34),Z3463,(R Z4105 u103 103)⟩,⟨Z721,(R (R Z2060 u103 103) u120 120),Z3793,Z721⟩,⟨(R u82 Z914 82),Z2348,Z3933,(R u82 Z914 82)⟩⟩,⟨⟨Z309,(R (R Z1393 u95 95) u123 123),Z2978,(R Z4035 u96 96)⟩,⟨(R Z588 u28 28),(R u34 Z1801 34),Z3542,(R Z4123 u107 107)⟩,⟨Z780,(R u98 Z2160 98),Z3847,Z780⟩,⟨Z1032,Z2374,Z3952,Z1032⟩⟩,⟨⟨Z380,(R (R Z1496 u95 95) u125 125),(R u63 (R u59 Z3030 59) 63),(R Z4054 u107 107)⟩,⟨Z631,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3619,(R Z4146 u120 120)⟩,⟨Z804,Z2241,Z3895,Z804⟩,⟨(R u82 Z1115 82),(R Z2487 u128 128),Z3972,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
