import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2506467 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123159932829786) (lf 90119) (lf 90119)) (lf 1417261) (lf 123709085524113) (lf 3309863)) (node (lf 927828394321723526) (lf 12416622741) (lf 123709622395033) (lf 3309933)) (node (lf 87421711769739) (lf 68723570860061) (lf 860261) (lf 102265050841116)) (node (lf 106113677861009) (lf 7047159881) (lf 7852417075) (lf 126455514972206))) (node (node (node (lf 11208417415) (lf 15704342629) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488486540) (lf 6241853525) (lf 3440955)) (node (lf 30238650343447) (lf 101167352037526) (lf 53332555817045) (lf 3539321)) (node (lf 103914386186389) (lf 139101174472861) (lf 127558852591782) (lf 105563719991326)) (node (lf 1417379) (lf 129207314784459) (lf 1693419988130136120) (lf 12214730806))) (node (node (node (lf 11476770955) (lf 16912449648) (lf 11476770955) (lf 11476770955)) (lf 35737416572945) (lf 119311441748167) (lf 3293509)) (node (lf 118209782145159) (lf 136901614297269) (lf 121510733455517) (lf 105562780467216)) (node (lf 87971601793174) (lf 869298094524989600) (lf 129758144512202) (lf 12483584058)) (node (lf 127005875364007) (lf 14027432139) (lf 2072801) (lf 117660629778496))) (node (node (lf 11745239179) (lf 1466419) (lf 66526426882073) (lf 3440987)) (node (lf 119309428007049) (lf 1414163272303001626) (lf 1585320401323098192) (lf 102264782405656)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 925743) (lf 917539)) (node (lf 11879653513) (lf 114363102478534) (lf 3547567) (lf 13825253454)))) (node (node (node (node (lf 1335435) (lf 128657491050586) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 1008921229187940496) (lf 3211569)) (node (lf 11879456909) (lf 1499191) (lf 1794139) (lf 3359091)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 1908965) (lf 123155772080156)) (node (lf 1335331) (lf 13490512009) (lf 203416228479026) (lf 138550143057966))) (node (node (node (lf 92919001325703) (lf 16643981413) (lf 92919001325703) (lf 92919001325703)) (lf 3154468903) (lf 16443416787) (lf 3350935)) (node (lf 47830836371475) (lf 66524279136309) (lf 68725718605909) (lf 3391869)) (node (lf 8117288054694580748428) (lf 1581121) (lf 66528037642313) (lf 123155906297886)) (node (lf 1876137) (lf 129206509461643) (lf 16711884985) (lf 113262180548666))) (node (node (lf 1663115) (lf 106114751783085) (lf 118761685926086) (lf 3342663)) (node (lf 963870386419851398) (lf 101717107875993) (lf 139103322218709) (lf 123154966773776)) (node (lf 35736342749213) (lf 630857) (lf 129207784521898) (lf 13825064995)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 1843393) (lf 15369502784))) (node (node (lf 13892722823) (lf 102816619602099) (lf 66526963769369) (lf 3318163)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 15101305049) (lf 119856968712216)) (node (lf 53330676293657) (lf 118210990497927) (lf 843855) (lf 16912449571)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 3359007) (lf 13825343566)))) (node (node (node (node (lf 4764917767) (lf 15369764960) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 120410953392339) (lf 3408183)) (node (lf 1812127763) (lf 1396146124410372118) (lf 1558295504352788506) (lf 3539315)) (node (lf 120409073901723) (lf 139101174472891) (lf 7047274595) (lf 10469900316)) (node (lf 811043) (lf 15638143177) (lf 112434676557187076642734132) (lf 113261912113206))) (node (node (node (lf 900812294115631238) (lf 128658296356966) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 14832803989) (lf 3473729)) (node (lf 100615985504407) (lf 66524279136297) (lf 68725987057741) (lf 3383707)) (node (lf 8117414157133615890572) (lf 1441187618913386528) (lf 1117020816129425608) (lf 10604118046)) (node (lf 1026919682631073954) (lf 1053962173263995018) (lf 1711436585663037532) (lf 12483076154))) (node (node (lf 86321394720907) (lf 106114751783057) (lf 118211594469526) (lf 3359063)) (node (lf 88520954929289) (lf 136901614280857) (lf 139103322218653) (lf 9664593936)) (node (lf 53328528793625) (lf 1876169) (lf 68726792233005) (lf 14630469667)) (node (lf 3825541159) (lf 15906480269) (lf 3195139) (lf 136352327729216))) (node (node (lf 11745353867) (lf 1482805) (lf 119311441764505) (lf 3490145)) (node (lf 32437673631771) (lf 102816283967642) (lf 15101272225) (lf 128653061865496)) (node (lf 106113677910169) (lf 127008023044231) (lf 7584194665) (lf 105564793733166)) (node (lf 129204361732267) (lf 62128917192777) (lf 3522847) (lf 123159664394326)))) (node (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 14631485651) (lf 3211577)) (node (lf 116560313385109) (lf 100617327796375) (lf 120960977617050) (lf 3408249)) (node (lf 981886983818403978) (lf 139100906021037) (lf 128108608643239) (lf 10940039198)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 2039929) (lf 12214640694))) (node (node (node (lf 5033385995) (lf 15704391786) (lf 5033385995) (lf 5033385995)) (lf 35737416622097) (lf 1540279456911474758) (lf 3178821)) (node (lf 118209782161559) (lf 94298575369917379513745432) (lf 123709890977997) (lf 10939924496)) (node (lf 157232310509594) (lf 12953559201) (lf 7181459531) (lf 11678277678)) (node (lf 96218610196615) (lf 6241787981) (lf 16980484317) (lf 12483166266))) (node (node (lf 112710479126669) (lf 797232803100295312) (lf 53332287348809) (lf 3539287)) (node (lf 119307817394325) (lf 9150449853405433594024) (lf 9298154428528259072156) (lf 86871619387416)) (node (lf 18143888220177) (lf 125358554317000) (lf 1135037413527748780) (lf 15435874339)) (node (lf 12416524455) (lf 5302214727) (lf 3416479) (lf 917571))) (node (node (lf 13892837511) (lf 12685058227) (lf 136903762043081) (lf 3260771)) (node (lf 50029859659795) (lf 35738222026781) (lf 106993846205060452603936802) (lf 86871887822876)) (node (lf 123705863938201) (lf 1646665) (lf 7584161841) (lf 119858445107246)) (node (lf 129205167055019) (lf 123709085573321) (lf 3309861) (lf 128657222615126))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630559834) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 941365585509941392) (lf 3244331)) (node (lf 927837191354269830) (lf 12685058197) (lf 136903761928345) (lf 3244399)) (node (lf 102815008792731) (lf 68723839311925) (lf 893029) (lf 105563585773596)) (node (lf 123705863905425) (lf 14027399367) (lf 203417436569682) (lf 128654538260526))) (node (node (node (lf 13355901063) (lf 15705350250) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 7852466261) (lf 3506491)) (node (lf 47830836387863) (lf 100617260679318) (lf 53332555817037) (lf 3187075)) (node (lf 121506572230797) (lf 139100905906333) (lf 127008761233574) (lf 113260301500446)) (node (lf 1482915) (lf 120410282221707) (lf 1693419987324829752) (lf 136351656640566))) (node (node (node (lf 13624254603) (lf 138555109113976) (lf 13624254603) (lf 13624254603)) (lf 62126769446953) (lf 119311441748119) (lf 3342661)) (node (lf 819742003801809030) (lf 106115288719529) (lf 139103053766861) (lf 113259361976336)) (node (lf 1318945) (lf 581699) (lf 129758144512170) (lf 12885426211)) (node (lf 127005338427527) (lf 14832738507) (lf 2072769) (lf 119859653066816))) (node (node (lf 13892722827) (lf 32439284441139) (lf 66526963769429) (lf 3490139)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 1585320401323098144) (lf 105563317338136)) (node (lf 53330676293661) (lf 118211393167559) (lf 876647) (lf 1335408)) (node (lf 15637815465) (lf 1712209) (lf 3383707) (lf 15369617486)))) (node (node (node (node (lf 10872766598) (lf 14630649946) (lf 10872766598) (lf 10872766598)) (lf 4094009357) (lf 1728595) (lf 3277107)) (node (lf 11879456905) (lf 1396146674501828646) (lf 1558296054712647754) (lf 3391859)) (node (lf 120409073885339) (lf 106115557187765) (lf 1941733) (lf 15369207836)) (node (lf 319523) (lf 14564335817) (lf 2007157) (lf 102266795671606))) (node (node (node (lf 110511187370119) (lf 16644874360) (lf 110511187370119) (lf 110511187370119)) (lf 97318524510375) (lf 14295916693) (lf 3375425)) (node (lf 30238650327047) (lf 35737953558569) (lf 68725718605901) (lf 3416479)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 66528037642281) (lf 15369224222)) (node (lf 1482925) (lf 129207314768011) (lf 136904835801273) (lf 117660227125306))) (node (node (lf 11476885643) (lf 97318524526737) (lf 972895731106496662) (lf 3162443)) (node (lf 1253401) (lf 136901614297257) (lf 123709890928797) (lf 15369109520)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 1941613) (lf 13825761358)) (node (lf 8486322021408760414342) (lf 14027432077) (lf 138555109933248) (lf 126456722931776))) (node (node (lf 11745353873) (lf 100067639189666) (lf 103972048106303450790821912) (lf 3375457)) (node (lf 7969822190145161576584) (lf 103366643826858) (lf 15101305041) (lf 123155503644696)) (node (lf 53330676293649) (lf 127008023109831) (lf 843823) (lf 16912769148)) (node (lf 1400875) (lf 53331750412305) (lf 3408159) (lf 136353267253326)))) (node (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 119861130461395) (lf 3424567)) (node (lf 3422773267) (lf 101717107957927) (lf 121510733439131) (lf 3342709)) (node (lf 120409073868939) (lf 103916399665309) (lf 6913024071) (lf 136349911810076)) (node (lf 1368227) (lf 14564270217) (lf 1135043461982748884) (lf 117659958689846))) (node (node (node (lf 900812294652502150) (lf 15435956326) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 16443416725) (lf 3506497)) (node (lf 118208171548823) (lf 66524279136281) (lf 68725987057693) (lf 83572547584016)) (node (lf 1302559) (lf 1441187618644951072) (lf 1117020815994978472) (lf 136350046027806)) (node (lf 1368103) (lf 1679437) (lf 1711436585663037500) (lf 15369453626))) (node (node (lf 95118293049483) (lf 106114751766673) (lf 1777753) (lf 3408215)) (node (lf 101715094462601) (lf 106115288604825) (lf 139103053717661) (lf 136349106503696)) (node (lf 35736342749201) (lf 1745101) (lf 110016382146554406048989228) (lf 14631067738)) (node (lf 3825606697) (lf 1695823) (lf 3293443) (lf 138551351017536))) (node (node (lf 13892837515) (lf 4094107701) (lf 123709622509769) (lf 3514795)) (node (lf 50029859676187) (lf 1548349) (lf 15101206689) (lf 10201464856)) (node (lf 123705863954577) (lf 963883583378350214) (lf 7584194641) (lf 11677491246)) (node (lf 102815948431499) (lf 62128917192721) (lf 3178789) (lf 14362124374)))) (node (node (node (node (lf 1237127) (lf 138553498501216) (lf 1237127) (lf 1237127)) (lf 12684992653) (lf 1744981) (lf 3277113)) (node (lf 116560313417877) (lf 828762948696850582) (lf 120960977551514) (lf 3424633)) (node (lf 981886983952621706) (lf 139100906021021) (lf 127008828350631) (lf 95668115193886)) (node (lf 368681) (lf 120410416455883) (lf 66528305946681) (lf 15369420854))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 62126769446959) (lf 1540279456911474710) (lf 3195205)) (node (lf 100615985488007) (lf 94300641436780481642561560) (lf 139103322218715) (lf 95667175669776)) (node (lf 157232310509590) (lf 12953526449) (lf 7181459499) (lf 12214255651)) (node (lf 127005338443943) (lf 7315529805) (lf 16980484285) (lf 136351925076026))) (node (node (lf 112711552966797) (lf 864788446912544912) (lf 66526963769431) (lf 3211609)) (node (lf 101715094446217) (lf 9150449853405299277976) (lf 9298167940976408625308) (lf 10939990040)) (node (lf 35736342732825) (lf 1630279) (lf 925803) (lf 15436374118)) (node (lf 11342766217) (lf 1504246261309063238) (lf 3449251) (lf 117661569302606))) (node (node (lf 13892968583) (lf 12148170901) (lf 119311441666201) (lf 3309923)) (node (lf 32437673615371) (lf 68723839311931) (lf 126459139874978) (lf 10940022812)) (node (lf 106113677893777) (lf 5436416071) (lf 7583965233) (lf 123156980039726)) (node (lf 129204361715851) (lf 114912858284177) (lf 3326245) (lf 14362214486))))) (node (node (node (node (node (lf 1138823) (lf 15369715802) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 1008921229322190992) (lf 3309867)) (node (lf 10035389090458612408332) (lf 16443154581) (lf 9150593986187843240136) (lf 3285391)) (node (lf 120407194837147) (lf 68723839311917) (lf 958565) (lf 113260167282716)) (node (lf 8264866511433774596240) (lf 14564270279) (lf 203417436569650) (lf 11677859886))) (node (node (node (lf 13356032135) (lf 917605) (lf 13356032135) (lf 13356032135)) (lf 3288719403) (lf 14564368595) (lf 3522875)) (node (lf 47832447000599) (lf 1515577) (lf 68725987057755) (lf 3219847)) (node (lf 103914386137229) (lf 9298023808194401697964) (lf 1908841) (lf 117658348077086)) (node (lf 1417385) (lf 129207314800843) (lf 16712016089) (lf 138550679928886))) (node (node (lf 1269899) (lf 62126769446929) (lf 119311441649815) (lf 3162439)) (node (lf 963857191877664902) (lf 106115288719513) (lf 121510733389981) (lf 117657408552976)) (node (lf 18144022470681) (lf 614467) (lf 1062978719843958954) (lf 12886237248)) (node (lf 127005875298439) (lf 15906480331) (lf 2040033) (lf 123158187999296))) (node (node (lf 10671497351) (lf 3959873587) (lf 53332287332377) (lf 3539291)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 1585320401323032608) (lf 113259898847256)) (node (lf 35736342700049) (lf 127007486189767) (lf 876623) (lf 16643981347)) (node (lf 15637881001) (lf 53331750412365) (lf 3522833) (lf 126457662455886)))) (node (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 5839167571) (lf 3326259)) (node (lf 14026940553) (lf 1396146674501828630) (lf 1558296054712647706) (lf 3424627)) (node (lf 102815008776331) (lf 106115557187757) (lf 2007269) (lf 126454307012636)) (node (lf 352291) (lf 15638077641) (lf 8389599349) (lf 105565330604086))) (node (node (node (lf 92919001391241) (lf 16912449637) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 14832836821) (lf 3408193)) (node (lf 47830836371463) (lf 35737953558553) (lf 68725718605853) (lf 3441021)) (node (lf 8117414157133615939724) (lf 1441187618913452080) (lf 136904835915977) (lf 126454441230366)) (node (lf 1876141) (lf 981897982156300426) (lf 1121530463204868280) (lf 119859250413626))) (node (node (lf 13624369291) (lf 106114751783081) (lf 118761685926038) (lf 3342667)) (node (lf 101715094462613) (lf 136901614297241) (lf 139103322218701) (lf 126453501706256)) (node (lf 18144022437905) (lf 1679561) (lf 68727060930637) (lf 14362001443)) (node (lf 1384489) (lf 15906611405) (lf 3162371) (lf 128655746220096))) (node (node (lf 13892837521) (lf 102266662445218) (lf 123709622509781) (lf 3408225)) (node (lf 7969822190145161560200) (lf 103366643826842) (lf 15101304993) (lf 15369175064)) (node (lf 88521357631641) (lf 118211393151111) (lf 647215) (lf 100067235512366)) (node (lf 90068884478223274941366282) (lf 62127843434513) (lf 3440927) (lf 138552290541646)))) (node (node (node (node (lf 1122439) (lf 128657893703776) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 14363033811) (lf 3506487)) (node (lf 99516339658901) (lf 101717107957911) (lf 120410684874907) (lf 3252619)) (node (lf 981871590655615114) (lf 139100906021045) (lf 6913024039) (lf 138548935098396)) (node (lf 1400995) (lf 15638012041) (lf 1117027413064843444) (lf 119858981978166))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 1761367) (lf 3522881)) (node (lf 100615582834823) (lf 66524816023605) (lf 105180088500219139439820828) (lf 85771570872336)) (node (lf 18144022454295) (lf 12953559225) (lf 1925227) (lf 138549069316126)) (node (lf 88859811084653856798556166) (lf 5436448843) (lf 1711436585662906428) (lf 126456320278586))) (node (node (lf 112710479093899) (lf 106114751733905) (lf 53332287348821) (lf 3424599)) (node (lf 119307280507017) (lf 136902151184537) (lf 139103053652125) (lf 138548129792016)) (node (lf 53328528793617) (lf 1876173) (lf 139104127639757) (lf 15033720928)) (node (lf 7046897705) (lf 5436465227) (lf 3326211) (lf 13825065027))) (node (node (lf 13892968587) (lf 7852204085) (lf 136904298930391) (lf 3539297)) (node (lf 50031738724379) (lf 35738222026805) (lf 1013430876934635680) (lf 136349643374616)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 7584194609) (lf 113261375242286)) (node (lf 129205167038635) (lf 123709085573325) (lf 3195173) (lf 15369683030)))) (node (node (node (node (lf 1368199) (lf 15435874405) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 5973385299) (lf 3359035)) (node (lf 1237015) (lf 101167352135846) (lf 120410617757850) (lf 3449251)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 127558852821190) (lf 100066161770526)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 1693419988130267224) (lf 126456051843126))) (node (node (node (lf 1155211) (lf 138554169589866) (lf 1155211) (lf 1155211)) (lf 62125695688721) (lf 1540279456911376406) (lf 3227973)) (node (lf 118208171532423) (lf 106115288719541) (lf 123709890977949) (lf 100065222246416)) (node (lf 10805829787) (lf 12953526433) (lf 130307900334283) (lf 12215148598)) (node (lf 127005875314855) (lf 7315628109) (lf 1139544861982818492) (lf 138550948364346))) (node (node (lf 918828891648401546) (lf 864788446912512144) (lf 53332287348761) (lf 3359067)) (node (lf 119307280490633) (lf 33539064487963) (lf 1843297) (lf 95667712540696)) (node (lf 53328528777241) (lf 47834058006599) (lf 925799) (lf 15704342563)) (node (lf 15637749927) (lf 114912858300615) (lf 3482023) (lf 119860592590926))) (node (node (lf 13892968607) (lf 16443154611) (lf 136903762043033) (lf 3342691)) (node (lf 50029859659787) (lf 68723570860085) (lf 128658163130530) (lf 95667980976156)) (node (lf 123705863938193) (lf 5973286983) (lf 62129722695729) (lf 11677769774)) (node (lf 129205167022219) (lf 123709085573265) (lf 3162407) (lf 136353804124246))))) (node (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 1008921229322158224) (lf 3326251)) (node (lf 9731940489) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3457393)) (node (lf 102814874558603) (lf 68723839311901) (lf 1876195) (lf 119857237147676)) (node (lf 8265006124671624741008) (lf 15638012103) (lf 203417436438578) (lf 136351119769646))) (node (node (node (lf 84122371432583) (lf 1876080) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 14832804051) (lf 3326269)) (node (lf 30238650327059) (lf 35737953558581) (lf 53332555816989) (lf 3375485)) (node (lf 6936696433977169445004) (lf 9298023808193998979228) (lf 66528037642343) (lf 119857371365406)) (node (lf 1482921) (lf 120410416439435) (lf 16712016057) (lf 105565599039546))) (node (node (lf 1400971) (lf 91882494582086001678942224) (lf 118211661586583) (lf 3211591)) (node (lf 963870386017198214) (lf 136902151184567) (lf 139103053766813) (lf 119856431841296)) (node (lf 18144022470673) (lf 811075) (lf 129758144315562) (lf 1335363)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 2040001) (lf 12885729344))) (node (node (lf 11745239175) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3244381)) (node (lf 7969822190145161576596) (lf 103916399648923) (lf 1585320401054597152) (lf 117657945423896)) (node (lf 53328528744465) (lf 127008023060679) (lf 876591) (lf 16644333688)) (node (lf 15637749897) (lf 53331750412361) (lf 3391773) (lf 128656685744206)))) (node (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 6107619411) (lf 3359031)) (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 1558296054712582170) (lf 3506547)) (node (lf 120407194820747) (lf 106115557187741) (lf 1892455) (lf 128653330300956)) (node (lf 417827) (lf 14027399305) (lf 8389566517) (lf 12214362166))) (node (node (node (lf 110511187435657) (lf 16913309820) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 16443449557) (lf 3440961)) (node (lf 47832447049751) (lf 66524816023607) (lf 68725987057749) (lf 3539325)) (node (lf 8117414155484147122316) (lf 1441187618913452064) (lf 136904835915945) (lf 128653464518686)) (node (lf 1876149) (lf 1053955576194228362) (lf 2072701) (lf 123157785346106))) (node (node (lf 13624500363) (lf 97318524493969) (lf 118761685827734) (lf 3359055)) (node (lf 119307280507029) (lf 106115288703129) (lf 123709890863261) (lf 128652524994576)) (node (lf 35736342749209) (lf 1745097) (lf 68727060930605) (lf 14362632278)) (node (lf 3288670247) (lf 14832738445) (lf 3187075) (lf 12885819456))) (node (node (lf 13892968593) (lf 102266796662946) (lf 136903762043093) (lf 3440993)) (node (lf 1269787) (lf 103366643761306) (lf 15101272273) (lf 126454038577176)) (node (lf 123705863954589) (lf 127007486173319) (lf 13503521123394619293742) (lf 102266258800686)) (node (lf 102816082665643) (lf 62128917192781) (lf 3490079) (lf 119861129461846)))) (node (node (node (node (lf 10134560903) (lf 15033303136) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 14631469267) (lf 3522871)) (node (lf 117108525703317) (lf 101717107859607) (lf 120960977617098) (lf 3375481)) (node (lf 981886983952629915) (lf 103916399599773) (lf 128108608643271) (lf 10603487262)) (node (lf 1466531) (lf 1663051) (lf 1135041811574325428) (lf 123157516910646))) (node (node (node (lf 2885902347) (lf 138553901154406) (lf 2885902347) (lf 2885902347)) (lf 35737416622121) (lf 48934106587159) (lf 3547567)) (node (lf 118207768879239) (lf 66524816023577) (lf 123709890978005) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 12953559217) (lf 7315742763) (lf 11677319203)) (node (lf 100617059377319) (lf 6241755211) (lf 1711436585126035516) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 864788446912544936) (lf 66526426882133) (lf 3490135)) (node (lf 119309428007063) (lf 136901614182553) (lf 9298167940976811344076) (lf 85772107743256)) (node (lf 53330676293663) (lf 1876181) (lf 130307900154029) (lf 1876131)) (node (lf 11879653543) (lf 5436465223) (lf 3350935) (lf 14362001475))) (node (node (lf 11745353863) (lf 12416622771) (lf 123709622509721) (lf 3162467)) (node (lf 32437673615379) (lf 35738222026797) (lf 1859683) (lf 138548666662936)) (node (lf 106113677893785) (lf 1035945575462789254) (lf 7584161873) (lf 117659421818926)) (node (lf 102816082649227) (lf 114912858316945) (lf 3227941) (lf 126458199326806)))) (node (node (node (node (lf 1630343) (lf 15436914790) (lf 1630343) (lf 1630343)) (lf 15906218125) (lf 7852433491) (lf 3391803)) (node (lf 17044108140551) (lf 101167352135830) (lf 1810525) (lf 3506553)) (node (lf 86322065875085) (lf 106115557073053) (lf 127558852821158) (lf 102265185058846)) (node (lf 1384611) (lf 113813212455051) (lf 1693419988130267192) (lf 128655075131446))) (node (node (node (lf 10403029131) (lf 16643981424) (lf 10403029131) (lf 10403029131)) (lf 62126769446957) (lf 1540278906820018198) (lf 3260741)) (node (lf 118209782210711) (lf 101717107974297) (lf 139103053766869) (lf 102264245534736)) (node (lf 10671579287) (lf 12953460897) (lf 129207851638955) (lf 12482723875)) (node (lf 100617059360903) (lf 7315496973) (lf 2072825) (lf 113262583201856))) (node (node (lf 10671497355) (lf 864788446778294416) (lf 66526426882121) (lf 3391835)) (node (lf 119309428007061) (lf 1414163272303001642) (lf 53332555800609) (lf 100065759117336)) (node (lf 35736342732817) (lf 43435608825863) (lf 925775) (lf 15704809578)) (node (lf 12416589993) (lf 14027448523) (lf 3514795) (lf 123159127523406))) (node (node (lf 783713206245867654) (lf 12685090997) (lf 123709622493337) (lf 3244397)) (node (lf 50031738740763) (lf 68723570860077) (lf 827491) (lf 100066027552796)) (node (lf 123708011454621) (lf 5973352521) (lf 13577312604388730732592) (lf 15369355310)) (node (lf 6862972516324592599178) (lf 123709085556881) (lf 3211559) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f611e82450ee1 0x8f435d823b0d81 0x15742af87e4847b 0x1e0403786cc908b) (w 0xd62423c55d0ac2 0x15843c048498716 0x15ac3c2484b9066 0x212e425884d8aba)) (q (w 0x18ac427c6b10bd1 0x214e23486ee90a3 0x1bca42ac6b10c55 0x215e41f881708d2) (w 0x1fa42cc0ff026d 0x178431a485b808e 0x204a42ec3330c6b 0x18ca429c83510a6))) (q (q (w 0x217e2f783330bbe 0x18bc430c69d0d35 0x219607f87ae90c7 0x151a433c38b090d) (w 0x11ec1ac4869808e 0x21b634e866e90d7 0x1684273869b8d36 0x21c60ab84e690df)) (q (w 0x1ed2439c5270b39 0x19aa43ac80701fe 0x21e609d8877909e 0x187243dc6b10d2d) (w 0xfcc35b487d8d62 0x218c199487f8e62 0x21ec30748818b42 0x220e1d2849690f7)))) (q (q (q (w 0x2122442c1dd0a65 0xfec1ac48878782 0x17842f8488987ee 0x202c25387108be3) (w 0xccc2bd84e69117 0x223e17c8710911b 0x20ca448c0b7089d 0x4e2449c55b0ac6)) (q (w 0x225e0ab889581fe 0x22661d380450935 0x226e0ab81530d91 0xa2a44ec1c30a41) (w 0xbec196489f855e 0xe0c1c5844e9143 0x229602485469147 0x229e0a880a10275))) (q (q (w 0xb7c454c87d0c55 0x22ae0ab82fb065e 0x4ea456c1c10a3d 0x19b2457c33110a2) (w 0x502458c6a90d56 0x1c6c3bb88b38166 0x22de3a7800a916b 0x22e63b6807d0f21)) (q (w 0x19c245dc5e30d4d 0x22fe31988bd8ce6 0x176c30948c189ca 0x17a2309c28f0bb7) (w 0x21dc27245e99176 0x1aa4355862c9187 0x2a463c331118b 0x1ac432e48c9820e))))) (q (q (q (q (w 0x188a466c66b1197 0x1aac30f48cf8bbe 0x198a468c5eb0c3f 0x1d4c00548cf919e) (w 0x234e46586a68ea7 0x2a46ac76b0015 0x1d5400547458e8a 0x1d063a0800a8eab)) (q (w 0x17ec1a585d70c85 0x23661fc835891af 0x236246dc36b07c1 0x13241ac48d98972) (w 0xe6c24d44cd899a 0x11c443548dd8986 0x237e1fa835890d7 0x183a3abc7570015))) (q (q (w 0x218c2d0460f8d62 0x238e307862a91c3 0x1952472c5df0c29 0x23a62f688e78d3a) (w 0x1ac432848eb887a 0x17b2477c69711db 0x1cf400548f18bb6 0x1e4c15787fc8e7b)) (q (w 0x70415148f38f82 0x130e261835891eb 0x1e8a47bc2650521 0x23e63cb879308b6) (w 0x1aa247dc8ed0cd5 0x177c2f748fd8d56 0x178c30e82e091ff 0x2154328461d8c56)))) (q (q (q (w 0x1f1415788188ca3 0x1a942fa48558f2e 0x1392480c19d0c32 0x1e922efc5df0ce2) (w 0x1d3c0d846718b82 0x18e41a5474f8fea 0x20bc3b581b08c73 0x1cc42af87228ed7)) (q (w 0x24162af87be9207 0x175c2fd49078f9e 0x12c17545d7833a 0xbba484c2ed0bf7) (w 0x22fc198490b8622 0x64c0cb82a2917f 0x4440868752921b 0x24460fc8230921f))) (q (q (w 0x1842489c1f90a8d 0xa4417089158c3e 0x246613282e0922f 0x197a327c6b10c9d) (w 0x2476329891b8d56 0x1fa48fc40f0919 0x4ea490c3e10092 0x156c397492391d6)) (q (w 0x70429049258e62 0xbec17c8714924f 0x1bf418387889253 0x217e42f813a9257) (w 0x2a496c7390015 0x1d2c005490d921a 0x24be13d809a8e97 0xe740f885570a89)))))) (q (q (q (q (q (w 0x7260c981c89263 0x24ce2b1855d1071 0x24d6185826905d5 0x1e122eec5dd0d0d) (w 0x1e0a343c8390ace 0x1a1e34385610ab6 0x24de026854709f9 0x24e63bb845b0f0d)) (q (w 0x24ee3bd85671029 0x1c2440d84ad1001 0x84410e8546927b 0x142c1e48558927f) (w 0xd3c1a984089283 0x251611c83329287 0x1a324a3c01f1191 0x1a76310868d8d3a))) (q (q (w 0x18ac358c6b10d11 0x252e0b681409293 0x16342da494d8166 0x17662ec86a9129f) (w 0x1aa62da88c5065d 0x1aac3084951860e 0x22ec34449538d16 0x1a6647e86989177)) (q (w 0x168230ec61d065d 0x1634399495588d2 0x1a2e355868a92af 0xc24acc2f30b65) (w 0x255c39a43938726 0x256e130829a92af 0x17362e785cd0005 0x168a2e7c58d0b0d)))) (q (q (q (w 0x136a4aec28f10f6 0x99414644db884e 0xab415786f492bf 0x1db4157877092c3) (w 0x17862f0862492c7 0x13ea312c2b312a9 0x1a9a27dc1990a0e 0x1342a4495590fa)) (q (w 0x1242a449658096 0x24541454967808e 0x25ae157872092d3 0x125c25fc4bf0985) (w 0x25b613e85948987 0x1fb2325c6a30c95 0x12dc46c496f8b1a 0x1e403e892c91b3))) (q (q (w 0x25ce1d2849c92e3 0x1b424bac5250b45 0x8ec11cc7850472 0x8f411c49778446) (w 0x25e615987d08473 0x113a4bdc38506e9 0xd624bec47306c6 0x12e424b497f8972)) (q (w 0x260e18087029303 0x2616010802508a1 0x97a4c3c42d06b1 0x11b422749898356) (w 0x11b423983589317 0x263e1b68450931b 0x1a262f186890b05 0x96a4bfc4b712fd))))) (q (q (q (q (w 0x105a12dc25d034a 0xfe446f425d884e 0x1b6e36d800a91bf 0x178e2f186a70b6d) (w 0x2646029831f024d 0xbba0cfc19f0015 0x235c0ce4993861a 0x1db415686dc91af)) (q (w 0x265e1c28372932b 0x139a45fc8bf09c5 0x21ac448499987e6 0x26761d283e09337) (w 0x4da4cfc87709c5 0x146c27d49a18146 0x269635585ea9347 0x14824d3c8d10271))) (q (q (w 0xeba4d4c38d0706 0xebe24c8497009a 0x26ae14688f10275 0xcba4d6c307065d) (w 0x178c32e48e191c2 0x23ec27345e38916 0xbec3d2465d887a 0x26be2e385bf0f1a)) (q (w 0x12424d2c9a50cbd 0x1a3c32f85830a72 0x17bc2f586730d56 0x120423f83589363) (w 0x26d643b84e69367 0x26e61f589b78272 0x26ee1ac84110759 0xce04780150065)))) (q (q (q (w 0x123a4dec36b08a1 0x7449049bf894a 0x123446684e29383 0xf841b788c8919b) (w 0x854025894103fe 0x160c27b85410a92 0x20fc256858d0e22 0x205c2e085c51082)) (q (w 0x158442583970ec6 0x197c248848d0d0e 0x17ac33986ab0d1e 0x4e2464c0ef0bde) (w 0x232620788c901de 0x25040ff894707c1 0x152437e82150096 0x13dc1cb84ad0a82))) (q (q (w 0x197c2c18491091a 0x19cc35587830d1e 0x3bc2f785eb1362 0x163409c87890e72) (w 0x17042e287890f0e 0x3bc20788c90ef6 0x1754314864c8bdf 0x150232fc0030732)) (q (w 0x163c2d947838aaa 0x239432b458f8606 0x2396176876e9193 0xa324a3c2f305dd) (w 0x21b427149b191e2 0x23a409d46558caa 0x26d409b486d8876 0x2bc47581369387))))))) (q (q (q (q (q (q (w 0x27161f384e691d7 0xd2a4e3c31b0df9 0x39c36e46438c86 0x272e01380e29393) (w 0x16da4e6c0b90db9 0x22c42d849cf918a 0x195e339865693a3 0x113230bc6370c2d)) (q (w 0xf824e9c4490046 0xf824eac35b07c6 0x6c4c749d7803e 0x276e18082e093b3) (w 0xdd64e983750891 0x1aec4eec06d0e35 0xf844eb837693bf 0x139443b813886ef))) (q (q (w 0xa7c01081c893c3 0x55438d49e3853a 0x2bc09b49e58d76 0x27a60ef82a093cf) (w 0x27ae33788e70875 0xd2a4f6c1bd0a3d 0x941b9463d8c7a 0x148a4f7c51d0a3e)) (q (w 0x221429149f186de 0xb1c15048858a3a 0x26061d0898093e7 0xd2a4fac0ff091d) (w 0xe8426146418c82 0x55c0b589de8987 0x404032800a93ef 0x22d438d86fd0d76)))) (q (q (q (w 0x50c0ab816302d6 0x1dba39cc4350e72 0x22d607f80f3138e 0x1272331c6730cc5) (w 0x2bc14646738226 0x258c15b89cc938f 0x218c19749cd8ee2 0x27ee25b888293f3)) (q (w 0x9b24fec36b0891 0x64c0e3426d832e 0x164e2868592838f 0x165a2cac50d0b29) (w 0x66427e45978a1a 0x9ae0cb826a89fb 0x72a0ffc19503fd 0x65c13741cb8326))) (q (q (w 0x211e423884484df 0x14ca298c5090a61 0x142c2ac45338a12 0x8e619482388ab3) (w 0x25b24b8c07312e1 0x6340f6496d8a1a 0xe661a2839883db 0x99a2c8c5050b21)) (q (w 0x140c2a9418f831e 0x62e0c581b484cf 0x13e20dac34306c1 0xd1432f41918322) (w 0xd860cc89368687 0xa27cc5d30005 0x174400145538baa 0x17462f9819c8007))))) (q (q (q (q (w 0x6722e9c5f50339 0x17e40ce45d58bee 0x17ce31d834a833b 0x15ba1a5c63f0695) (w 0x1aac2f3456f8d06 0x179631b85e48bcf 0x19122fac6a30ced 0x1a8c2fe45f78d46)) (q (w 0xe35280028bf3 0x17ca2e9c6a50ba5 0x1a542ea45f38d4a 0x17f634a863c8bab) (w 0xd2a31bc6850cf1 0x19a427c434b8d0a 0x18ee334864089f3 0x1832303c6290c0d))) (q (q (w 0x18a4313460d8c52 0x154e31485528c4f 0x2a0c9c1930015 0x66400541a38346) (w 0x6260c4800a8333 0x2a0cac1950015 0x6840054197832e 0x18a63a3800a8343)) (q (w 0x2a31ec7190015 0x1d8c005463f8eb6 0x191637d800a8c83 0x2a32fc7670015) (w 0x1ae400546698ebe 0x1e00381b08017 0x642004c0090361 0x13f20c8c4ff068e)))) (q (q (q (w 0x10a44b641b18a0e 0xd860258360868f 0x18ea27ec1551371 0x10e422bc45f08ae) (w 0x19e61ad83e08cef 0x65a341c0f513b5 0x26b2342c009000e 0xadc1994695856e)) (q (w 0x1a9631a83308d47 0x10ea355c9a50271 0x4aa35cc5a111de 0x4e438d46fb8206) (w 0xf8402483b08e33 0x2b405485528e8f 0xc142eb40a98276 0x8f449583308eb7))) (q (q (w 0x14944e085208ebf 0xa0c04c476386d6 0x1d9e0948283825a 0x168a477c1e50a65) (w 0x24b2431c33310c6 0x24b249bc009000e 0x30449649b9838a 0xbec085876e9383)) (q (w 0x26b419786fd13b7 0x3bc205849893ff 0xdc42284a018876 0x2816469848c9407) (w 0x28c246891d0875 0x1dd248ec40f08c2 0x27421f4a078abe 0x1c6c442814106b6)))))) (q (q (q (q (q (w 0x160c07780f309ee 0x28263bf840f091a 0x28243bb89fd140d 0x1a9c47688cb0d62) (w 0x13b43b8892b0b6a 0x163437e849f0b92 0x10b43c287890f0e 0x12dc3bc84cb084e)) (q (w 0x212c3bf83590992 0x132605286b8896f 0x16d225bc5c5096d 0x3d618080f5140a) (w 0x23b446586b11411 0x194419944ed8d4e 0x118415b80a30876 0x8f43b886dd0e36))) (q (q (w 0x5f40bf817902de 0x157c3c246518286 0x19da502c7750d73 0x644442867b06b6) (w 0x3cc48e467789ee 0x5cc0c1871b0dba 0xc1c27685b482e7 0x13b63c3858d095a)) (q (w 0x1e14276855d0f01 0x2bc42f44ed8ee2 0x1e063b8876d12c6 0xbcc36e80970255) (w 0x24761998331056e 0xe5c27b854b0a81 0x23f424585830b62 0x18ac31688cb0d62)))) (q (q (q (w 0x54c2f7891c940f 0x24764b8871a8bdf 0x1aec3b884dd0bde 0x17be2e484f507fa) (w 0x160c2ae86771095 0x281c47686b10956 0x13b437e85ef0c56 0x13d450283fd047a)) (q (w 0x1dfc1ac87730efa 0x103c29a8785096e 0x17043c4858d0b92 0x8f419844ed8f0e) (w 0x24ac2568173140e 0x13b40a186510dfa 0x17043b887890b1a 0x1e143c3840f0b92))) (q (q (w 0xc1c46385b482e7 0x1c6a276c58d095a 0x57c27645ef826e 0x19de10a85588ca3) (w 0x13ec463c5410a92 0xf7622489fd07ba 0xa944e682b71391 0x1bec38d49c98ee2)) (q (w 0x22840a982f30ede 0x221237dc333065a 0x160c42584f706d6 0x272437d862b0d62) (w 0x1bf41ee840b0856 0xff435d823d0ca2 0x1dfc1ac84f5140a 0x5cc3bb8785096e))))) (q (q (q (q (w 0x1e242c685c90ee2 0x1b721eec7870b82 0x1abc0c186350d2a 0xc1c27685b5047a) (w 0x50c2c68771095a 0x212c3b1859e89db 0xadc199862f10c2 0x5e40b7823d0dba)) (q (w 0x281427686fd02fa 0x16341ee814309e6 0x17242e087710f12 0x1e143c381730eee) (w 0x740c9416f8d0e 0x8f40b2833282e7 0x1dd431a83fd0d76 0x16342d0855f0d42))) (q (q (w 0x7221eec771056e 0xa8c44281d9003a 0x98427b876d053e 0x160c04e80a506b6) (w 0x1ac421d84390b0e 0x16342d0869711da 0x17043b88789056e 0x1b7422987870b92)) (q (w 0x11b43bb840f08fe 0x5be3bf835902de 0x1a02264c2b30991 0x834328c2670c76) (w 0x144e28985828d03 0x1a1a34ac0491259 0x9b414e46fb9106 0x69c0ed81130ec7)))) (q (q (q (w 0x3b405a8031125a 0x213c09c49c981ce 0x28261998a078c56 0x1dc43c089c9054a) (w 0x1c6c0a9878181de 0x8f435d877112e2 0x172425b84f507fa 0x1b743bf83590856)) (q (w 0xe9434349c988c2 0x54c3c086dc9417 0x25c44e4871b07ba 0x1bec2158a0b0936) (w 0x28141fe86bb047a 0x1dc43c2877f06b2 0x1e1c2e087890b92 0x5bc3bc84b709ea))) (q (q (w 0x1264026892c87bb 0x1e0620889d3092e 0x125402289d71259 0x1254505849a892b) (w 0x1ae43ba89c98df6 0x1e043bb83dd09e6 0x1de425b877f06b2 0x1bec50243dd82de)) (q (w 0x5bc3bc83dd084a 0x5be25b877f06b2 0x235a07ac4ad01e9 0x24b21eec54f0a9a) (w 0x23f42d944b7821e 0x2816077849a8a9f 0x5ba463c3a5118d 0x12b4246416f8b8a)))))))) (q (q (q (q (q (q (q (w 0x1a8c36e4a0b81e6 0x5fc0bc8771047a 0x19820bfc17d0286 0x26409846a38d1a) (w 0x19ec254863a941b 0x24de3bf89368953 0xa94130829f12c5 0x14940d9851e941f)) (q (w 0x1dbc132876c9423 0x2856059844c9427 0x134e26984d506b1 0x13562a084f70b11) (w 0x112239cc7390db9 0x19fc1334a17882e 0x19fe0b4873884cf 0x224239cc1b10a39))) (q (q (w 0x19fc3b8489186e2 0xd9c2904a198b86 0x124032892c9437 0x4244964a1d8936) (w 0xc740044a1f8936 0x280e0608a029443 0x126a511c8b109c5 0x62a512c1130756)) (q (w 0xe1c28f4a278c02 0x6940e34a298a46 0x25d64ba85209457 0x113a4f5c9eb09c5) (w 0x9e41354a2d86e2 0xbba517c2f105de 0x24b2518c1fd020e 0x10544c04a33816e)))) (q (q (q (w 0x1d7c3b8498186a6 0x1aec37e877102be 0xc340fa82ee8ebf 0x28de27b8582946b) (w 0x28e61a78367142d 0x130626284c106b1 0x15042a483cd0ced 0x175430181ec8cef)) (q (w 0x28760828a1c8c07 0x22c627288b10b6d 0x50400d805f1259 0x147401281c69477) (w 0x9dc13640258a3e 0x71451ec2a30542 0x114c2734a3f8176 0xd9c23c844e9483))) (q (q (w 0x291651d86ba9487 0x276e19889db1255 0x291e23c846f06b1 0x15242ab804b03fd) (w 0x3045164a498a82 0x10b41e388489497 0x293620a84969093 0x24b2527c2fb065d)) (q (w 0xcc2528ca1f0746 0xe843c14a5385f6 0x17fe2ff818a8f07 0x294a52ac26b05d5) (w 0x1c6a52bc771047a 0xb40754a45948a 0xd3c1a9816e94b3 0xbcc16e88e494b7))))) (q (q (q (q (w 0x27405f85ee85bb 0x6f413489368bdf 0x7d44e082a1053e 0x28409b48e583fa) (w 0xf341e284969383 0x29761e38358892f 0x1bf438d81051475 0x1dc411e816302ae)) (q (w 0x291251dc1430b8e 0x5ac0ab876f0216 0x1dc419688a11256 0x16b42e38a3b054a) (w 0xbba51dc1430f12 0x24dc4ff81f5127e 0xa9416882d70ee2 0x1e242d68a3b0b8e))) (q (q (w 0xb5e1cb867885a3 0x122a33cc0ff13b9 0x23b4465843905ae 0x19dc1a98a4c85af) (w 0xf8428b8937918e 0x29321bbc3a506ee 0x21244eec883084a 0x29161b5851c9477)) (q (w 0x277e0a8816713bd 0x1c6252fc4251105 0xe6c5264a6192e2 0x1dbc472899494c7) (w 0x8f452b85470666 0x18d41f083f70792 0x1a1c33a836b073a 0x11f433f84e31096)))) (q (q (q (w 0x1ae43ba877f148e 0x23963b8878508a6 0xb5c33589f709c5 0xd240da499588a6) (w 0x2442a983430c92 0x123400880390123 0xd0e21d84390916 0x138433588ed1196)) (q (w 0x156c2ae899507c6 0x1dcc4728777081e 0x114c35c87750e6e 0x1d7a1a4c7710f0a) (w 0x21241fb801d14a2 0x18d41b588db0a42 0xe6c27186751096 0x1dd43bf8a470cfe))) (q (q (w 0x16942df84530d72 0x16962e387710f0a 0x1aec24184c11439 0x5ac36e86fd0e36) (w 0x1dfc4ef816302ae 0x3bc25b87188907 0xd6c21c840b093a 0x28ec38cc3e113ae)) (q (w 0x1a1c2f888ed074a 0x120c27186750cd6 0xd243bc85a50eee 0x171c2d487890ee2) (w 0x1dd43bf84530b7e 0x7fa1a4c77b0d72 0x174c3044483842a 0x6c2274247848e)))))) (q (q (q (q (q (w 0x24b22d4c36d0b4b 0x250c304c06900c6 0x23961b58a170ebf 0x25c442d44898912) (w 0x192c1cc49958036 0x44048464b8c72 0x24601c84390876 0x1a5646d85a90d29)) (q (w 0x212c244c7790912 0x28761a486b90eea 0x116422a80390c95 0x232c16b848b091a) (w 0x1524023892c9477 0x1dd41f089d70a2e 0x29464dc829c8a2f 0xaac2c4876d04c2))) (q (q (w 0xc142fa85d70322 0x163c31c86430666 0x15cc1f7857b0bc6 0x1df427184e508b2) (w 0x18d428787370ee6 0x19b4330868d0cca 0x122c46586a71236 0xd6420d89f7081e)) (q (w 0x145c1cb839d0752 0x1dd43bf852d0b4e 0x14d42e387710d72 0xc163c285bf0f12) (w 0xccc20dc2a50b59 0x16c42bd858b0a2f 0x19ac35384e50b1f 0x15641d98a3b0c56)))) (q (q (q (w 0x15042a4854b042a 0x98416e45e38a6a 0x16242a685b701de 0x1ac451d88fd091a) (w 0x1df4335866d1196 0xb7620787750ee6 0xfcc51dc6090d75 0xb74533c4e514cb)) (q (w 0x1df44fb85e309ee 0x103c35c87750ee6 0xb763c287890a6a 0x1a9c27285730b1d) (w 0x246c46586350cda 0xe5c24589f70cca 0x1ae43ba830505ba 0x1e242e387710f0a))) (q (q (w 0xb76343840f0b7e 0x7d4130855909a9 0xbec3b782ef05da 0xecc2a685b705e6) (w 0xe422c84550c96 0x122c24680ef0122 0x23b446586b111fa 0x27dc272866b0cda)) (q (w 0x1dd439b87730efa 0x143c20787890f0a 0xf8c3ba83df0a6a 0x1dc435c82dd0d0e) (w 0x1ddc42585bf0b8e 0xd243bd8779143a 0x25c409d871a8073 0x27427286750be2))))) (q (q (q (q (w 0xdac34a844f07c6 0x1ae43ba867f1096 0x1c6a048c5c70ee2 0x10dc24e813b096e) (w 0xe9449b42dd8816 0xb441518a12860b 0x160c2c4858b04c2 0x1b7416e843f013a)) (q (w 0x23b4358871908ba 0x19d433586350be2 0xe941f0835b13ae 0x146c53386b90eea) (w 0xd941bb830509ee 0x1dd41d283e113ee 0x171c3b887850d72 0xb4604887770b7e))) (q (q (w 0x16da16ec9db0f11 0x27fc16e85750656 0x8f428b42dd8f12 0xd642c583fb0a5a) (w 0x102c21383c70b06 0x23f416e849d0936 0x19ac33686350d62 0xb441f184e50cea)) (q (w 0xc1427b84fb13ee 0xe40488687074a 0x16fc2e387850ee2 0x1dec35c87750efe) (w 0x3bc53040398692 0xb46260849a8123 0x102c228801b1259 0x138c33588cb0916)))) (q (q (q (w 0xea443586dd13be 0xdac46d8397073a 0x114c35c87750efe 0x10e400881b485bb) (w 0x15c42d840118876 0xd0a1a4c58d0b3a 0xd8c50b4343881e 0x13dc3444377869e)) (q (w 0x1384442840b0cd6 0xf8c1c588490df6 0x114c425836b11b6 0x163435c87750efe) (w 0x10b452f44378f0e 0x12de1b283e0885b 0x19bc47e88610691 0x1a5226ac4e10cda))) (q (q (w 0xb7635c877505ba 0x16f228bc09d0275 0xbcc14f8451068e 0x22fc15289cd12c6) (w 0x102411e85550666 0x170c50c87710c12 0x135433a87890c6a 0x114c424838b09c2)) (q (w 0xe43c3877f11ca 0x1ae43ba836b0f0a 0x1dec3bc82dd07c6 0x113c51986dc85bb) (w 0xcca1a3c45308d2 0x212a28dc5a30af2 0x28ac2ac42dd85ba 0xf1c20485471352))))))) (q (q (q (q (q (q (w 0x226403180470172 0x11a41a3801b0dba 0x16bc21b84d5089e 0xdac01c87870ef6) (w 0xb741d288db07c6 0xd1e3c286b90eea 0x10de1d280910935 0x228c1fd89950a8d)) (q (w 0x17c421b84bf0b72 0x1dfc50c84e50cea 0x1dd41d288db07c6 0xd1c3c4454d8d72) (w 0x212c16e877b0a9a 0x170c4fb877085bb 0x1e141a48789068f 0x19ac34b86a709c6))) (q (q (w 0x1ae43ba840f05ae 0x1dd453284d48a9b 0x125424d458f8d72 0x1e1224ac3a51106) (w 0x125425f87890b1e 0x1de41d283e106ca 0x1ae43ba877f0a9a 0x26e44b1454d8eee)) (q (w 0x151c11e80470666 0x12fc2dc83fb1352 0x170c3b889f7086e 0x18d43bf84d50f12) (w 0x1de41d286750be2 0x19ac47688cb0686 0x14d428783e309c2 0x1ae43ba87730e6e)))) (q (q (q (w 0x212c3bb854d0f0a 0x1e1c3bd82dd1272 0x7449640398072 0x221216ec8db074e) (w 0x1a6c27144bf8722 0xe601c86868a9b 0x163e11f82430bad 0x15dc2d886990b39)) (q (w 0x13562c684d50ae6 0x4ea2f1c5810519 0x103c16b467f815e 0x1a261e1898685af) (w 0x19d234cc39d07c1 0x2bc42c469b90ba 0x23b446583428df7 0x16221a1c4e30cd6))) (q (q (w 0x116c273471984c2 0x19d42f884368e37 0x12541f1873789ce 0xe42528779093e) (w 0x1a1c35c87750ef6 0x13ec52488c690bb 0x287c085801b145a 0x114c34383a50936)) (q (w 0x12cc37e849f10ba 0xe43c484a50ef2 0x217635c87750ef6 0x12541d2875f1499) (w 0x1ae43ba885d0d0e 0xe42528779093e 0x1dea3afc7890ef6 0x127c24a83e30e6e))))) (q (q (q (q (w 0x1cde35c87750072 0x148242ec1c513e1 0x105a1b7c1c506de 0x261e4de8937884a) (w 0x1a54024892d0036 0x364243499591b6 0x22d44a1812f025a 0x2984304803d0716)) (q (w 0x3664ca877911ca 0x18244a1841713b1 0x16fc4ca80d9125a 0x129c37e86750be2) (w 0x1dec3bc8039093e 0x247435c87750ebe 0x3663bb86b90eea 0x36427383e31329))) (q (q (w 0x1dec35c87750eee 0x19d42f88a6081b3 0x3bc4ca83e309ce 0x1dd43bb877b01b2) (w 0x122206cc84b0d72 0x1ae43ba884b08a6 0x147206cc77701b2 0x19e435d412f897e)) (q (w 0xad41578093031e 0x223424885891332 0x18d448d868b0cde 0x4432c865311ce) (w 0x18342fa85f70322 0x1dcc3be86430c72 0x122620786b90eea 0x16242d1809d141d)))) (q (q (q (w 0x23b435888610876 0x139c27b866b0cde 0xde41f88529110a 0x1dfc2e187710912) (w 0x143c29a84a10946 0x16fc3c383970f0a 0x103c35c877507c2 0xe43af877901b2)) (q (w 0x16fc3af44898ef6 0x18e42fb8010897f 0x13dc38c829e8bef 0xa942e1888512c6) (w 0x17dc1bc85290b46 0x10ec04e84bf0f0e 0x19bc47686b110c2 0x12241f184e70cd6))) (q (q (w 0x1d7c3b9877d0efe 0x1dec01c84a10946 0x1ae43bc80d9081e 0x28ea244c7850a1e) (w 0x10e4473866f1332 0x103c3bd848906b6 0x1ae43ba877901b2 0x195c34744898f0a)) (q (w 0x1a1c244884a8bef 0x122425f89388913 0x3663bd80d9086a 0x6c3358a411459) (w 0x11421b892d109e 0x12541d283e30936 0x1dd401c849f0ef6 0x17bc0e344378d72)))))) (q (q (q (q (q (w 0x12644de898501de 0xd6404888dc8913 0x2463bf84890822 0x8446e80451259) (w 0x114c3c0844f06b2 0x244427866b09ce 0xb740ee83e3071a 0x10dc0d88a450a46)) (q (w 0x127c3bd877f06d6 0x1dd43af80d90072 0x16fc49c40918d72 0x1d7c06c877b0e6e) (w 0x24642586870122 0x126c082860913c9 0x1dd4343877b074a 0x1de4048849f0d72))) (q (q (w 0x1e2425986fd094a 0x10ea01cc77b0072 0xd1c3ba40d9881e 0xe4048877b0d72) (w 0x24620784388073 0x238216ec39d0d0d 0x18243ba43478b1a 0x103c43644378d72)) (q (w 0xb7446d44898146 0x1dd452d88df131a 0xb7601c877f0d72 0x22141f0839d0361) (w 0x28c452844bf869a 0x1dbc152896305e6 0x1dc452b83330662 0x64429484a88bdf)))) (q (q (q (w 0x160c2ad859d0692 0x23b434588fd0d2e 0x12fc1ad80910ca6 0x103c287858d0766) (w 0x59415b88808693 0x1ddc1a489b30dba 0x1df4229884b05ba 0x1dd452d88df0ee6)) (q (w 0x17243b8877f0d72 0x17143c3858d0f0a 0x9842f743b38072 0x18d434685871096) (w 0xe5c24586650cc2 0x296c46f874707c2 0x1dfc35c87750072 0x1de43b882390f0a))) (q (q (w 0x54c48e44a98b1a 0x103c42583650952 0x133c0b783770eee 0x237c1d984f5093e) (w 0x1dfc35c877514b6 0x17243b882390d76 0x1de401c85c50f0e 0x1dda1bbc789086e)) (q (w 0x168442584610d2a 0x1dd452d88df0b1a 0x1e1c15b877f0d72 0xe42e487710b8a) (w 0x5fc36e862f10c2 0x1e241bb84f102f2 0xe42e287870f0a 0x5e425e89c882f3))))) (q (q (q (q (w 0x1dd401c8a5b11be 0x1dda0bcc77f0d72 0x237c22982dd05ae 0x1dfc35c877514b6) (w 0x19da0bfc0391096 0x1ddc1e1840f146e 0x5fc27a869509b2 0x1a1c35386b11096)) (q (w 0x1de425684ed0b6a 0x1ae43ba8a5b11be 0x24ac3c286fd0efe 0x16340bc85c90ee2) (w 0x1e2401c85c50f0e 0x5bc1b284fa82f3 0xe9425c83e10cee 0x237c0bc8687092a))) (q (q (w 0x1ae43ba803914b6 0x98414e416f8efe 0xe42e0816e82f3 0x5be0a684888073) (w 0x245a0bfc0a11355 0x176433642d784ca 0x78c29942dd89c6 0x840c943778722)) (q (w 0x10de2af87a08767 0xdb422744958f22 0xbcc177878a8953 0x1e7c2ad87a0897f) (w 0x13c60fd854689db 0x17663ce855d0f41 0x1db42f7c5610f41 0x1e9425288be8c1b)))) (q (q (q (w 0xbba329c5bf135e 0x19439e467983ee 0x1af438e869580be 0x12fa35cc16b02ae) (w 0x113a25fc33114a6 0x126c3ca46bb88ee 0x1db237ec49f094a 0x10dc45c47198ada)) (q (w 0x158445c45ef8bde 0xadc3d147378abe 0x1d7e0fc82f08e8f 0x1dbe25288c114a5) (w 0x1e423bac5610ed9 0x19c43cb47798abe 0x294a338c4a7095a 0x17243cb477b939e))) (q (q (w 0x5940b3878d0efb 0x1e061d287948eff 0x154a3c3c58d0f45 0x16d23c4c0f701f6) (w 0xc0c197827584ea 0x8d411b85d09103 0x12943c086fc846b 0x2a404f846a846f)) (q (w 0x190c2e6865b0276 0x3e420e86390be6 0x198c247848b01fa 0x1e6439d878f11fe) (w 0x166435c85ef0e3a 0xca42d784dd0b96 0x1dd2054c3ef07e2 0x12fc3c583f183f2))))))))) (q (q (q (q (q (q (q (q (w 0x1ae4054863314a6 0x10761f882ee8153 0x22fc32982f30f16 0x16bc26e85cb0d72) (w 0xfc425f446b8652 0x1dbc33a878b0c6a 0x1ae423580a909ca 0xe5c11b87a10153)) (q (w 0x253a11bc3a50f2a 0x19b447e82ef05e6 0x1b7c435844c88d7 0x274056809f0f26) (w 0x1db411a85cd0276 0x8dc440846b03f2 0x1e6439d878f0f36 0x19d42f88635073a))) (q (q (w 0x3f4077866d11fa 0x1e2c245840b01f2 0x232c1cb89bf01fe 0x1c741d287950cd6) (w 0x10743d0409f8bde 0x1e2c04f878d061e 0x3bc07980ff0dfe 0xe5c2f7871d137e)) (q (w 0x19ac46583a50f2a 0x8d61f887a0813f 0x1db411bc06f0d79 0xcc41f8c23b048a) (w 0x18d411a82ef05e6 0x170c3c687a10cea 0x8d4077848e846b 0x27d43c5809f0f4a)))) (q (q (q (w 0xe943ca866b1196 0x27e2f7871d072e 0x26fc07783f10151 0x16fc3d0878d0f4a) (w 0x232c04f87a30b8e 0xe943ca83970cd6 0x3e407e84f8813f 0x133c26583588153)) (q (w 0xbbc13c82f0846b 0x1e6c004873c87e3 0x158c39c879c883b 0x1e541f083a50f3e) (w 0xe2c1c28391094a 0xc22235c4370f22 0x225c04282730416 0x179431383330662))) (q (q (w 0x19d432186350be2 0x91425084a3094e 0x1af43ca899907e6 0x1e3403783a50d72) (w 0x17bc2e183e10e3a 0x15842ad876d0f3e 0x1e3c23587a50f42 0xe141bc84530f32)) (q (w 0x21621b87910716 0xfcc0aa809f09c1 0x1db438e806f0d7a 0x1e42105c5610e6e) (w 0x1e443d0820b07c2 0x21421b838b08a6 0xe4428e81b1070a 0x138a105c79d070a))))) (q (q (q (q (w 0x1c7435e8155013e 0x114c1f088b900de 0x10dc3c8838b070a 0x1db42b1879f010a) (w 0x1af2042c20b0ad6 0x1db438e806f02de 0x1e543d085610e6e 0x13b43c883e1074a)) (q (w 0x120423986df0f26 0xe2c21b80850f2e 0x1072042c453070a 0x129404f420b800e) (w 0x122436f43099332 0x1e6c4c689b30f26 0xc6c177441d88a6 0x4bc3c580ef0a7e))) (q (q (w 0x16fc44a81390dfe 0x27c3d285f10ce2 0x1e5c4cc83090cea 0x1e6c2ae879d083a) (w 0xf842f7871d08a6 0x1e84276899d0f2a 0x1b7c4d98796813f 0x1e6c04f877f02aa)) (q (w 0x183204fc5ef0e3a 0x27c35e830980de 0x125204fc353092a 0x13b404f83590d32) (w 0x13f204fc0850f36 0x7e4177441d81fe 0x1e4c0b786de88d7 0x237c35e846d08fe)))) (q (q (q (w 0x1e6c04f845307fa 0x17bc38e84370f22 0x11ce44a878a82df 0x1db433a89130be2) (w 0x1af42b081551332 0x221c1e483f70f42 0x214229879b06b2 0x1c7421b8791013e)) (q (w 0x1bc204447f8bde 0x1e5c23f83530c1a 0x1e4404f808502de 0x1ec3ba416f886e) (w 0x126c022873d0f42 0x1e6c04f8849074a 0x1e5204fc4370f22 0x27e276809f02de))) (q (q (w 0x5540b7c5ef0e39 0x120647d887088ff 0x15843b68999046d 0x114c04888ed0cd6) (w 0x15743ce836b0f26 0x8de04f835b0f42 0x1e9425fc4a509a9 0x1e342e385c30f46)) (q (w 0x114c3d082370d72 0x1bc12286bc846f 0x1ae4183876d117e 0x1e943c686ff0ac2) (w 0x171c24f84c50f42 0x114c2428a4d0b7e 0x10b41ac83a509ba 0x1e6c04282370f2a)))))) (q (q (q (q (q (w 0x220c2618676890b 0x12141b5844109f6 0x10b41ac83a5013e 0x1e6c04282370f2a) (w 0x1b7c15b85a0810b 0xd2447689b30d2e 0x1e643c7879b0122 0x1e34277835b08a6)) (q (w 0x1e741b587930b92 0x163404f87a10aba 0x17143d185c10f4a 0x277211bc0850f2e) (w 0xdac11b8795074a 0x13a43d0855d0f3a 0x13b404f80850f2e 0x27e0518922810b))) (q (q (w 0x167211bc2fb068d 0x21424a434790c2 0xd262128412810b 0x15242a183c50759) (w 0x82e3cd820a8827 0x121638e81510f2d 0x130e18f831d0415 0x172277c1bb0461)) (q (w 0x176094812b0436 0x16122f2c1610df1 0xecc22745f384ca 0x14940d9895c8c1b) (w 0x65a313c51d0a46 0x9e419346538036 0x24dc2274279842e 0x19c605e87548cb7)))) (q (q (q (w 0x127424d842714b9 0x1cde0fb8a2e8dfb 0xa2a39cc1c10541 0x57c198477584ca) (w 0x1094227477f85f2 0xb823c0c36d131e 0xc2c135478f92d2 0x15623ccc2ef05e2)) (q (w 0x120c2a0479d879a 0xe4429044838a92 0x225e1b58522911b 0xa7a45ac3a50a91) (w 0x7240d381d904da 0x196c22841c9947a 0x263c3c084169173 0x230613285868f03))) (q (q (w 0x23761cb854b0a8d 0x207a2a2c4fb0a89 0x23862838509148a 0x113a472c36b0a41) (w 0x25ea1c3c391070e 0x23ee228844d003e 0x156248bc6770935 0x7451e491d843a)) (q (w 0x7c29141c98392 0xe1c2984923803a 0x24ae05d88b68a63 0x126c496c4270829) (w 0x127249cc673126f 0x2ec0cb4937926e 0xb7a4aec2a1053a 0x1522131c26305fa))))) (q (q (q (q (w 0x10ea4b1c543078a 0x1640474969815e 0x1c840aa86c092f7 0x3c438249858f8a) (w 0x1c424c7c7a90e46 0x26563dc873101e2 0x26aa4d7c4b309c5 0x247417749b9815e)) (q (w 0x1a48ec9630a86 0x1a124e4c24d0492 0x1d024e6c24d0492 0x1d063d98009000e) (w 0x1c0ca81930461 0x22f434749cf8012 0x276e22d88cc93b3 0x5ce118804502e5))) (q (q (w 0x652174c26b05d1 0x5cc17749dd83ee 0x124e249825c93bf 0x1cac00380090c79) (w 0x177e25285de93cb 0x1f2400380090e89 0x27de03b874493eb 0x27da07ac58d01e9)) (q (w 0x15342d049f780e2 0x27fe08687448a9b 0xbaa507ca2906e5 0x7641184a1384fe) (w 0x16542de4a1983be 0x276e20789da943b 0x39250fc31914a9 0x9dc509402b8056)))) (q (q (q (w 0xfac1f987e884ef 0x129425387149427 0x1c5650188fa894f 0x1eba47dc1bf1479) (w 0x1c40054a2b8b92 0x2432519c07700d6 0x6fc1514a37817e 0x233625288cc9477)) (q (w 0x1e400f865b0e29 0x4f4177465b921a 0x434088865a827b 0x1c5600f88b88cb7) (w 0x203a45cc4170899 0x129e25387070966 0x1c1e086804705dd 0x362486c65305d9))) (q (q (w 0x1c1c48646558caa 0x24360cb82f08e0f 0x1522209c1f90825 0x14244f74a4183f2) (w 0x129c49e4a5186a2 0x24f62e187a4894f 0x295e22689d30185 0x296e1ff840106b1)) (q (w 0x29761d581090935 0x297e2a1804f0a81 0x1016202834d080d 0x1392203c04b05d9) (w 0x42c24c4a6187d2 0xe461c8853294cb 0x1c9a533c5ab03ca 0x14bc28f4a69894a))))))) (q (q (q (q (q (q (w 0x132623084c894d7 0x14ca536c5a70541 0x1184375438d871a 0x117440c4a6f88b6) (w 0x1b9a37aca6f0dea 0x100a537c7f108d2 0x1ff2201c34f06a6 0x16ca37ac6f514de)) (q (w 0x11c11848bb9176 0xc7c18e89e494df 0x22960fd88a493cb 0x103c06c85f70b11) (w 0x27060a289c08bef 0x1ca2303c6070c99 0x193644d86b702d6 0x226e12982550415))) (q (q (w 0x18221a4c4430691 0x2fc495460980de 0x193632689849257 0xd824c2c0c11475) (w 0xd1432543618a0e 0xf7628183dc868b 0x1b52325c0230a41 0x1c1251dc7ed07d6)) (q (w 0x273a538c6b507d6 0x6c2539c2c3057a 0x5743814a7583e2 0x147c514853294ef) (w 0x141c53a8a7294f3 0x174c30c82b894f7 0x20dc29388428573 0x186605881408a4f)))) (q (q (q (w 0x7fa53ec1bd0ec5 0x13e2a18541009e 0x29fe4ae81bf0325 0xfb636483ed0fbd) (w 0x18f214dc26d0535 0x65a540c07b00ea 0x65c14e4a838046 0x2a1e180894e950b)) (q (w 0x2a262a189630ab1 0x20ac00380090cbd 0x2a3605d8a3c9517 0x1fc2507ca0f0a45) (w 0x1ffa547c80101b2 0x172440b4a918b1a 0x2a560fc89de9527 0x2a5e537801b0101))) (q (q (w 0x234e50588d30b69 0x273a505c0450101 0xa1a54cc30d0616 0x2e414f4a9b8b26) (w 0x2a7e2078582953b 0x29ca550c4cf1319 0x16344174a738a0e 0x163446a4aa39056)) (q (w 0x2a8c00380090cbe 0x1c00481989547 0x9a43424aa58a0e 0x10a62148596954f) (w 0x277a554c58d1081 0x10bc2c94aab867e 0x164e1d48548885f 0x2a9a339c3ab0ce5))))) (q (q (q (q (w 0x2ab617882ef062e 0xa82557c27714a9 0x165a558c01d0036 0x8642a1459784d2) (w 0x70414e4ab39512 0xa840de8aa6956b 0x9342774ab7853e 0x161255dc1f91573)) (q (w 0x286455248bb9176 0x2a0c14e4abd84ee 0x2afe05e86da9507 0x1b6a560c0bb0db5) (w 0x1bb400386ed0012 0x2400386688db7 0x1c0ca4ac39046 0x24003874a958b))) (q (q (w 0x159c4184ac78fc6 0xc441754ac98ad6 0x6cc0f582308623 0x2bc05086e69597) (w 0x240038754959b 0x19140b0800a959f 0x5840ae86b295a3 0x5340a886c895a7)) (q (w 0x2b5e004800a95ab 0x18fa567c811159d 0x2b6640f8009000e 0x126a56dc0af051d) (w 0x11c02285470b72 0x6c0a045b98756 0x2b7e11d833095bb 0x2b7656e833d1561)))) (q (q (q (w 0xb7c170803703d9 0xf461e8855895c3 0x230232bc657151d 0x23401848c1881e) (w 0x8f43e7438f871e 0xa4c118423d92ee 0x12b4469429385d6 0x12bc31d48d3860e)) (q (w 0x2a3e1d287ee92ef 0x16d42a584a50a82 0x1d6a571c58d0b66 0x2acc4ef43038606) (w 0xbcc17d87ab03f2 0x1ac362475b8b5e 0x2b960ab816b0e4a 0x502573c55d0ff5))) (q (q (w 0x8744ef47078e0e 0x7e42a18a891566 0x12c4257864295d3 0x2bb60f58a8895d7) (w 0x1522577c5610eed 0x119c4e24af18756 0x25de2588976938b 0x2bce0e280b50541)) (q (w 0x27c257ac1cf0315 0xef431d49f18386 0x139c272846308ce 0x66c0c54af78ae6) (w 0x9943ba800f15c2 0x66e43e860f12be 0x62a570c1b30ee9 0x554392400f801e)))))) (q (q (q (q (q (w 0x62e037807d0d8a 0x1fdc4f88967116d 0x156c3fc84f715ce 0x15843bb855f0fb6) (w 0x2b8428f4ae78ff6 0xaa42eb4ae18a4a 0x1bc3624af98562 0x6ac0fd8a8895f7)) (q (w 0x169c14e8763032e 0x1f6c45681c113e2 0x2ba42ae855f0fee 0x156c3fc4afd8b7e) (w 0x1ce257ecafd15ff 0x78c0f28a6f1506 0x22b40e0852314f2 0x2a0c2ae87f69507))) (q (q (w 0x1dbc5474afd95fa 0x1f6c2a585730a82 0xc143f74a8f8abe 0x1f6c54785b7094a) (w 0x23f43ff87ab0abe 0x2ba43ad83310c5a 0x1fc457285bf0ffe 0x98a547caff0b8a)) (q (w 0x10841ee854303d6 0x1684294852b0a96 0x2a442cf85b30b6a 0x18bc43e88fd10c2) (w 0x1eac196862b0c5a 0x1d343eb8ae90eb6 0x16bc54787fd0f26 0xbcc0cd426395fe)))) (q (q (q (w 0x18142c5849f0b7a 0x2bdc2cf84e50c02 0x152c2ae85710ae6 0x152c2a181f90f56) (w 0x18ac11187f30fae 0x18cc45e862f10c2 0x17043f88ae50666 0x2bea0cdc7f90ffe)) (q (w 0x157c3ed857f07e6 0x1774315860f15c2 0x1fdc57283330c62 0xea445b43dd8aba) (w 0xf743d581f90a92 0x157c3fb87db13e2 0x1fe42e087f10aba 0x98c2ad87ff0336))) (q (q (w 0x1e4c54787fd11e6 0x66e57787c115fa 0x98e03d80750331 0x6621eec55f0fb6) (w 0x98c0cd452980f6 0x66e3bb855f0fb6 0x66a295ca910be5 0x1d4542419b8ac2)) (q (w 0x1f6a2b9caf30382 0x914362855f00de 0x1f040cd823b0eee 0x248c03783728337) (w 0xd0211dca290a46 0x1f6c0c08ae305e6 0x157c15286e70ff2 0x1a9c3ba86250ab6))))) (q (q (q (q (w 0x1a4435886170d2e 0x1fc45738a910a56 0x1ffc2e387fd0b92 0x2a0c3c9819b0b86) (w 0x8ec0d9819b0b8e 0x1eac5748afe8477 0x8ee0cd85c30476 0x1fba2bfc4a509c9)) (q (w 0x14ac182868f0bbe 0x1f6c0c587ff15ce 0x1e4c3fe85c30abe 0x1b141f985c71506) (w 0x1fc42ae87f70476 0x2ba43d5819b0b92 0x66c2e1855b0ff2 0x8ac5598afe8317))) (q (q (w 0x1fdc0c5824d14f2 0x66c2e185c70aba 0x66e4ec85848317 0x62e57783dd0315) (w 0x275a115c54f0c59 0xa940bc423b87c6 0xe9c1d941798382 0x14ae1d289d687bb)) (q (w 0x2aaa0c5c18b0ff5 0x6ec535454f8672 0x99e2ea82668bbb 0x12e61a984b914c5) (w 0x17322bfc3f30afd 0x269c17045cd8156 0x16422efc30101e2 0x17e42e8441f883e)))) (q (q (q (w 0x18ac43e89188b23 0x173605385cc8be7 0x1622302c5f50321 0x1a4c0c88585083e) (w 0x107e2e885d70bea 0x86610782190a8d 0x1ce414e8a6f0ca5 0x7944f646258382)) (q (w 0x1a4e0db87628c63 0x1b16252899f1129 0x224c373c9331061 0x1d6e20785868e9b) (w 0x19a23bbc87909cd 0x2ab23c9c63f0ac6 0xfac3f547c1820e 0x1f5e27184e508b6))) (q (q (w 0x1f6e05789b113cd 0x151a3f8c4a50b69 0xf9c32e45578aae 0x202a1aec35d08b2) (w 0x116c369465d8ab6 0x1fa23ebc7d709c6 0x1c6a3fbc5650ab6 0x1c6a389c71314e2)) (q (w 0x1c4c25988431476 0x135439847138fae 0x1ff61ca80308faf 0x284c36183e90da1) (w 0x27bc2b4881e8fff 0x141c1a885090fc6 0x23ce297852090f3 0x1b7a499c4a50ca9)))))))) (q (q (q (q (q (q (q (w 0x1b8a3a3c9610e8e 0x4ea4b0c96112f2 0x2456249798146 0x6d632381b493b3) (w 0x19fa323c5610e61 0x15843f449ed91d2 0xabc35e49ef8ada 0xeac2a34a138da6)) (q (w 0x28ee0c9829c9453 0x2102531ca690e69 0x452534c711060e 0x3cc4054a6b808a) (w 0x8941984a718e22 0x213c30f862b05c6 0xbec07f88950bd6 0x1414280859c844b))) (q (q (w 0x1fbc05787948a03 0x16d41dd86808fdf 0x89c30943bb8b62 0x1408a42278bda) (w 0x184e0038ad68b63 0x4a2340c4a51081 0x4243a54a8f80b2 0x28ee0cb8a3a9523)) (q (w 0x148252cc2c914b1 0x5ac35a4aab86e2 0xabc3f54ac582c6 0xabc5454ad78f22) (w 0x1c3224ae18416 0x1c3204ae38012 0x58c3824ae58012 0x994207858895cf)))) (q (q (q (w 0x1f6446b4aef89ee 0x253a46bc761104a 0x202257bc87d0d4e 0x4a257dc83d094a) (w 0x1e3a10dc3250436 0x240415d478f84ca 0x2bf627d89669203 0x1d1257fc14b0e05)) (q (w 0x83c4ec4b01820e 0x52c0aa86b4841f 0x2c1601080e49607 0x1ada068c0d103d1) (w 0x27622f2cb030bca 0x13a581ca890a16 0x51c3844b078a16 0x2c2e1d5819e9613))) (q (q (w 0x1b12586c5610c81 0x5a43e746c582aa 0x5443714b0f8de6 0x5a436c4b1182ae) (w 0x1c3a94b1382ae 0x209c5724b158012 0x25e41f489b495cb 0x1b9423487ea87d3)) (q (w 0x2c564028b14936b 0x1ad2309c6cb0c25 0x1b2e56986d702ce 0x2b4e36d815d15c5) (w 0x2b8e42084b30e21 0x1b6258bc25315c9 0x1aca58cc15502ce 0x2c6658c86b702a2))))) (q (q (q (q (w 0x2b4c36d815d0e15 0x4b421880988db7 0x267c42c4431824e 0x714062499f894a) (w 0x278e4f1829d053e 0xd02569c5c71515 0x2c760bd8b1b84a6 0x275c58fc0450331)) (q (w 0x1a1c1d283050936 0x127c21a822307c6 0x28044d04b2193de 0x23b433a85f10146) (w 0x2c8432384e70cd6 0x54432349a1893e 0x17c44bc49a19342 0x191c4d084e30cea))) (q (q (w 0x171c3eb873292f3 0x1f5e4d0897902a2 0x5443f683e91081 0x25e62b0884087d3) (w 0xc7458a47d78fae 0x267c3ee49a1863e 0x1584405499f8f52 0x1dda500c7d7094a)) (q (w 0x15b44cf4b218ffe 0x11740a887d707d2 0x28041a143e98146 0x210440587d90ec2) (w 0xf4c22e87d702a2 0x15842b3856b07d2 0x364474885887d3 0xfa62e183e88faf)))) (q (q (q (w 0x278e2838aa713c5 0xd040cc80690309 0x28d410c810b0226 0xe9426e89e3061a) (w 0x270c11d8196830b 0x7d4077811305d6 0xaf419a8aa5146a 0x1a1c1d28305030a)) (q (w 0x544065822313de 0xfa4051845d086a 0x2104499880a830b 0x6141f4c5610477) (w 0x170c051845d02a2 0x69c53e84fa830b 0x27bc18286869267 0xb0c49984350446))) (q (q (w 0x11740a883e9030a 0x312499c5c30146 0xc1427d8ab71562 0x32c34381a9034a) (w 0x27bc1f482c3086a 0x28c22e81510446 0x6162e18933030a 0xfa63f689b5133d)) (q (w 0x203a499c31f1639 0x113a4cfc7bd01fe 0xd4c24349e3825e 0x28060608198890f) (w 0x278a510c31f1441 0x1dda4f1c36b11c2 0x2c841b5892107c6 0x215c32080630446)))))) (q (q (q (q (q (w 0x32c26e856113de 0xf7446d477782a2 0x4bc442838d1472 0x143c1b588e1148a) (w 0x2743bb412f94f2 0x62c11180c11096 0x23321eec5c7030a 0x219c4ce880b01fe)) (q (w 0xdac205844f084a 0x21043dc8857137a 0x32c26e856113de 0x171c0c2818b02a2) (w 0x143c4f143dd87ba 0x88c1ee86868eef 0x29f21eec2231096 0x101c0d14885834e))) (q (q (w 0x101e13489350616 0x11451a8aa51239 0x2804203c40703fa 0x62c09780c10362) (w 0x219c4ce8416919b 0x26f422781b1084a 0x23340c5836b0eee 0x32c26e85c713de)) (q (w 0x207a433c3dd030a 0x219c42548cd8aba 0x25042a348678446 0x6c41d481fd11b6) (w 0x3040cf89ef112e 0x6a40d281bd156e 0x88c42549358586 0x6140c5893513c7)))) (q (q (q (w 0x113a0c2c3dd10ce 0x158441f43dd86d6 0x152249ac5c710cf 0x1c0c94a3583fa) (w 0x5ec0954a7d8012 0x191c2e1818482f7 0x2c762ae872c830b 0x11160118445132d)) (q (w 0x13a4cbc5610de5 0xc7418f8aa51606 0x1b141d2880a9607 0x88c12c86d10432) (w 0x127c044813084b3 0xbfc0ea82b88113 0x21844a7859d0b42 0x138c336866f11fa))) (q (q (w 0x2c5c13880950112 0x209441f8aa904b2 0x27bc42087b90ec2 0x221458183410ac2) (w 0x171c4cb81770446 0x2261448329030a 0x1441e88199009d 0x7560228a3a809f)) (q (w 0x24cc04a804f024e 0x5542b086d1162e 0x5dc58183410112 0x265c57988850446) (w 0xc0416e404f830a 0x1c440a580898966 0x158442087b9107e 0x88c34385c7009e))))) (q (q (q (q (w 0x9660c28996809f 0x9c60c5845b10cd 0x2a74073809504d9 0x116c49a42b98172) (w 0x114c0bb82b90316 0xc413d80e88573 0x2a74227836704da 0x219c22d818b0172)) (q (w 0x13c12c845315e6 0x24ba074c5c7110a 0x2a7422680e70856 0x3a40c082710172) (w 0x114c12c82b90b8e 0x88c343404f809e 0x13e02789e281d3 0x191a138c3a50905))) (q (q (w 0xb144cb404f809e 0x13e2e18185009e 0x6160f981071325 0x147a15cca311475) (w 0x1a1a180c1bd03c6 0xb14111830f0572 0x1a1c20386408573 0x2bcc02782230ac2)) (q (w 0x19ca203c259058a 0x1a1c11d8a25125a 0x28ec0c5845b0ac2 0x6a455b809d0172) (w 0x88c5798407034a 0x9641628935009e 0x101e0ca85488477 0xd4c1d086771499)))) (q (q (q (w 0xc3c0bb83408907 0x19ce0fe8a3a8cdb 0x2c6a11dc23b13c5 0x2bcc15c4677861a) (w 0x158438842b9858a 0x96411d814b0572 0x170c111884b009e 0x11743fd404f8c8e)) (q (w 0x7144ae423b8de6 0x17c58642599476 0x4040a042b980ca 0x219e03989ee8d8b) (w 0x212c0278a3f161a 0x19543a9492d8446 0xe3a495c09d1256 0x87c1e8438f802a))) (q (q (w 0xf4603e8a80843f 0x2afa11ec2230479 0x2c4560492f8166 0x257612a8b16926b) (w 0x99a328c5030ca1 0x52c2ef42678a06 0x24e602489388bbf 0x1a1a32dc65b0281)) (q (w 0xce456e82ef0ce6 0xce6111804f125a 0x278a339c0bb0329 0x24b419c810d04b2) (w 0x62a19cc33d009e 0x2ac45684993881e 0x1b2c0588141021a 0x2c437a892a944b))))))) (q (q (q (q (q (q (w 0x19426e814100be 0x197c4ed88b6953b 0x276e077810d121e 0x191254ec065153a) (w 0x50402f893502ba 0x219c4954abf80ca 0x50400d80b10dea 0x276a37ac4dd094e)) (q (w 0x1bd426e84a71562 0x24ae496804f0672 0x1c1e081830f0e0d 0x6c49c86731219) (w 0x24aa088c1110282 0x4443838a250b8e 0x19ce027892d0672 0x2adc43088730c7d))) (q (q (w 0x57424689350cc2 0x1d5c22d858d081e 0x190445b88d50c8a 0x3bc086890f0cbe) (w 0x13742538a9d157e 0x19cc33b85c700ca 0x24b402787070222 0xa54176415d8672)) (q (w 0x19ce081830f0282 0x1bd44ed807913dd 0xb1433986cb094e 0x4440ae82c709ba) (w 0x19de496804f0672 0x2afc36d810d0341 0xb0c26e84a7153a 0x57416282c7057a)))) (q (q (q (w 0x19dc032892d0222 0x13c339804f0672 0x4460ae8339125a 0x2fc49683390cb5) (w 0x2762027c04f0222 0x170c0274111842a 0x57610382de809f 0x2a4a10ac05f0ea9)) (q (w 0xc7456742c78ac2 0x13e02782c68673 0x149a163c1b71221 0x21bc43085a30b1a) (w 0xfce4cc83f30cde 0x204a293c1c114f1 0x1eba32dc8170aba 0x1fa2339c7ab08b6))) (q (q (w 0x19de42288330ad2 0x1b2e18681f91511 0x17943648b090e51 0x1bd625284e28db7) (w 0x69c34947079016 0x1ddc0ee812e8d27 0xb82097ca45112e 0x93431241dd81e2)) (q (w 0x157c1f447578586 0xfa42af87de87d3 0x1ffc07f89c287d3 0x1ee440b88571016) (w 0x2a1a1f4c90307d2 0x15943f24777895a 0x1f9658e87308f57 0x1ed63dc855d0f69))))) (q (q (q (q (w 0x1d3c545845b159d 0x21ce2f8813a908b 0x205a486c5f10271 0x243e41f87fb08b6) (w 0xe2339c6730f75 0x158440b404f809e 0x24ae0aa89989223 0x2ac42a781f71475)) (q (w 0x2acc1a0433d867a 0xcf43a686cb03f2 0xcf62e1804f09f6 0xcec19a8a950e99) (w 0x208a19ec04f067a 0x1b2e413854f8ab6 0xa7431282691399 0x7bc149492d8382))) (q (q (w 0x24b419d833514e6 0x13c19e8a830a0e 0x20fc2ae88348527 0x1d344b38a3a867b) (w 0x19da41ac4fb1562 0x21dc44a492d80ea 0x157437749358afe 0x26662ad883a9273)) (q (w 0xfa24edc55d102d 0x126c49383730172 0x15641a683cd0a66 0x12409385470db6) (w 0x7ec03a803d008a 0x17242e18a3b00e2 0xcfc3ab809d0526 0x9ec19b82510492)))) (q (q (q (w 0x1ce428389cd0362 0x704541829d0c4a 0x20fa149c835009e 0x2ac4149433f8abe) (w 0xdce0ca8a888527 0x1bbc366816707e5 0x22f438343e98aba 0x24c40b3869f118e)) (q (w 0x1b4457286f30b42 0x13ec1f488411552 0x214c2ae885687d3 0xfcc03783e887e7) (w 0x13c2e1874d0cee 0xb0c16282bd054a 0x10c2162c5c90526 0xfa60d080530212))) (q (q (w 0x8c2162c2c50679 0xb140e0852714f6 0xa4c161833b009e 0xfce2e4865b058b) (w 0x7042938a750461 0xb0c1628acf07e6 0x13c14982bd0676 0x2c4c390404f8b92)) (q (w 0x59c36042939622 0xfce2ae863e858b 0x288c3f844318c82 0x424168469f894a) (w 0x52c58087028e0f 0xbba3abc9ff0e42 0x40c3224835832a 0x102c24f89ea90a7)))))) (q (q (q (q (q (w 0x1b8a493c49d0936 0x11340c542c5858a 0x1c82498c45308b6 0x102c49849eb95fe) (w 0x1d342c9867693ff 0x288e0fd8af08b27 0x49a512c92d1095 0x218428d4a7382ea)) (q (w 0x146e33a866f0c6a 0x139c2bd857710c5 0x2894218451b8a36 0x58c0ab86f88cdf) (w 0x55c391486393d6 0x131c24c49eb8f7e 0x1f2c0ab872c94f7 0x39c1c980e2950f))) (q (q (w 0x2a560ab863c8727 0x2a543a24a9d8eae 0x212c03e8676952b 0x2afe10c825e956f) (w 0x10e4273839713a9 0x246c473866b0922 0x22542f585ed109e 0x5b60b686188873)) (q (w 0x20d2560c45b0315 0x15ac31f46798cf2 0x1eae3d5883095a3 0x1eac2b185690fcd) (w 0x1f2c2b487be8f57 0x5ac0b486b28ad3 0x4340b1885295bb 0x41c54e47578eae)))) (q (q (q (w 0x58c322485390c6 0x1c0c0b086c0953b 0x55c3e44161958a 0x1bf44ce47c98e56) (w 0x53c3724ac5874a 0x2bfe4a485ce95e3 0x2c0628381ad160d 0xbc2581c15f0c89)) (q (w 0x10ac0724b0783ee 0xd4c1e28a4c9613 0xa8c05882da878b 0x67c0c981971476) (w 0x12424d42db8346 0x18340cc8896962f 0x18c4442460d86d6 0x2c6e4a485828c63))) (q (q (w 0x228258ec69d1231 0x1a742c448a18c6a 0x21ec4af469d9232 0x2c860af86b290f7) (w 0x2c8e0ad81650d69 0xdca590cb210dad 0x67c53c43738342 0x66403c8b258326)) (q (w 0x6641b94b2780f2 0x2ca60b2800a86e7 0x1902595c10d0c81 0xe0c2244b2d80e6) (w 0x2cbe41383588707 0x26a2a2c21f0a89 0x26e07280eb0502 0x2c82598c3c90a81))))) (q (q (q (q (w 0x25843c64b219646 0x2c8e2af883892c3 0x7c2d24b338fee 0x54c0a486b48b4b) (w 0x2cd607f848c8d6b 0x1ca259bc859134a 0x2b5658c86eb15aa 0x1f324f5c9eb0fbd)) (q (w 0x1f0a58cc81502ae 0x5ac3674b3982ae 0x2ce659c87268d9f 0x1c8258ccb190e5d) (w 0x51638186e3028a 0x189a36bc14f0dad 0xd3c26b46278566 0x1b3c40a4b3b869a))) (q (q (w 0x1bac0b286c88d9f 0x15943e64add95ba 0x2ce659c8800967b 0x1fdc59fcb330fcd) (w 0x2d0e02f86689683 0x1b0a36bc1490dad 0x2d163df872302a6 0x921b4c3691335)) (q (w 0x266e28381a90a12 0x1f1438481490e51 0xb143e2486390c6 0x2b9c3df42c595ba) (w 0x223e44787ce95cf 0x1b5c36c815b0df1 0x40c4a64145828a 0x23ce0dd88f28daf)))) (q (q (w 0x2d1e1b881c30a45 0x1ada5a4c1070331 0x1f7a5a5c6f902be 0x58c40b4ae795ce) (w 0x55c38e41638e22 0x1ad45a54b4d8f2e 0x25be4b787ea8d6b 0x1a0e3bb89550d05)) (q (w 0x1dde11a8aa11471 0x27824aacaf705c1 0x1aac24743d587aa 0x26140ca43d587aa) (w 0xa94130861c930b 0x18760e087390546 0x10fa4f0c14d0d81 0x8e991d2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(3,1026919682631073927),(4,1026919682631073931),(5,79174099320848),(7,10847144907794660253719),(8,846849518089030855946956030024),(18,8560329705972183711912),(21,65289410570967669760229511),(25,515043509127709532471063355532),(28,1425454),(39,16644579511),(46,544755278406032920444406988938),(66,14564114486),(68,37783396411920545747304477),(72,1540281106246066246),(77,65289816399338940839149704),(79,3247018808625517027353),(84,122407096840658888262115334),(104,574459795310133834048288792727),(108,1540281106246066198),(116,1916975),(122,4612231004015582208029),(136,1067478468093370536),(151,1117019716349255887),(158,846779545692676255),(162,864778000343957537),(174,11585046203638290464813),(176,864776900026572833),(177,1008892085954682913),(182,824246153520562329),(183,12214255646),(185,96768768688283),(188,1040432130981044275),(189,66498041368780108440174737),(191,2066283061724913590297),(194,869297544030822539),(196,9262120995),(197,1753174),(199,11289668611578937106450),(200,194620672491619),(201,11208310918),(202,11476746374),(203,12013617286),(204,15234842758),(205,194071587733554),(206,14905419600110310195234),(207,11342528646),(208,11610964102),(209,12147835014),(216,1917155),(218,14462706763836066160646),(227,819750800968704134),(228,1035930181158944918),(229,1035927981128999046),(234,101167351947398),(238,11584825526706189361181),(246,10994736874783114616842),(255,837765199746654346),(261,819754099772031030),(263,1026919682966642856),(266,1008893737437282400),(268,129206173704365),(269,41875144472763757057525538908229812372),(271,16913375373),(274,37782289463144991374442527),(275,10588683330128273858582),(277,1445724207648178236),(282,1026944424931295389),(283,37783396371375504717447200),(284,95667175825457),(285,963853890657984601),(286,105562780344367),(291,2271877479334687806636249575604240),(300,1040432681274564746),(301,105564995960976),(302,14832845011),(305,15235408047),(307,277331515939561726010775109666),(309,12215287987),(310,12483723443),(311,12483739827),(312,71032730817082911062605962),(314,14020088496554242416693),(315,102816753819818),(316,9298023808193931911324),(321,544757696257672149703024877708),(329,864778000075071521),(333,6863017558368784269462),(348,10671497263),(354,1008911879848984609),(355,8670811988390934077609),(360,8412701696994047139994),(363,2213875031462281166870),(365,9150449852304378118278),(366,37783396411922746716946464),(372,6936818044912748806298),(384,1040455771018895529),(385,123617277192009961460531234),(386,9298217483321558614223),(388,113811668475958),(392,1139516821147631786),(412,67706967192906584519057504),(414,16644882552),(415,16643981391),(417,144296673199045706213600313230392679481376),(418,262473514573395310948597170186),(419,1896081971361939544),(420,119861331779735),(421,14794739153262386675778),(430,3579060206902842753046),(432,129757607059595),(436,8412683683695116361863),(439,1044962121035997319),(441,138554236813446),(442,8486475169637500305608),(443,136355079987377),(449,972895731106586825),(451,128107534688406),(454,136355079921832),(455,14027128969),(456,136355079987368),(457,455612715245090992391564951686),(460,12175328513094859710474),(471,8634067138824709456076),(473,11208417418),(477,517249969260297448407461202620828797698114),(482,1067474072664457421),(488,13892968478),(490,29319845736435318991872026),(494,1040450275608486038),(500,542274563362125525219468836998),(502,8265069165717538734161),(504,102816485294234),(505,126453099315313),(513,117112015798416),(514,123159329751184),(515,1058470170803126406),(521,71032730812578761746538634),(525,1121530463204868153),(526,29319808829436374502596625),(527,503638508511075218679651362702857299361826),(532,138554908500148),(534,1058466323519676623),(535,138555110105305),(536,15436169350),(539,12214460470),(540,34395742009997939151490658874259922970),(546,119310837670039),(555,122408203798455938494070850),(565,1058449279075868826),(569,86445059110946569529327647),(575,819708462119526417),(576,12654903332112488210463),(577,9298217483321558614221),(578,8264961087019103297561),(579,9150593986187239162008),(580,3357703786013250543641),(585,14832787611),(586,13825916982),(587,130306826453197),(595,1135030266030686301),(596,972895730904776839),(603,1040445877025063113),(604,1013430327044595917),(607,4612231016111217008728),(608,1026942225773822109),(609,7121294492848293650486),(612,4464634531228745654297),(614,1139536065151606984),(617,1139536064882999453),(618,4612231016111217016920),(621,9298167940976341516444),(630,15704965174),(631,1040428282691272873),(632,1062978718233125003),(636,14942159955973048975366),(637,1884387),(638,3579064710499651502097),(640,206716307021912),(649,1666395640714379335),(651,157240296472607),(653,36574175444400737622622240),(659,9150625516330956480680),(660,124808462721162),(661,1058466322915647623),(664,1117020816129319062),(665,136355079848104),(674,9298217485519440658573),(678,36574286124867380446691360),(679,15705350257),(681,15089733908562725388294),(683,1058458625931321514),(684,138554371571884),(692,126457663193152),(695,14610325767817192390702),(697,8523328108344030650521),(703,106390084321065885076029457),(711,123616834470152191827386402),(712,10884029392041627942946),(713,126459005190283),(714,136355885252788),(715,9298262511619103187123),(722,14497276039),(724,118761685901447),(728,981871590655615111),(732,139103993290891),(742,117570471175457090184601610),(743,1666400589724663858),(744,14315123789751604543522),(745,14499591230488700059682),(746,14647165183078376472610),(747,15089887040847405711394),(748,15436529718),(749,3449143),(750,1121523315976298665),(751,4612122900030191558685),(752,3547451),(753,11437508292489815449622),(754,711654512695975969),(755,3416349),(756,3121439),(759,12215115830),(760,3547423),(761,1445688469694636058),(762,3187043),(763,3615971714397513334806),(764,3186983),(765,846779546229497995),(766,14647165200672710262850),(767,14462706746241732370438),(769,2150183021712667094620374800023562),(770,213862125977699),(771,2711851),(772,13892722734),(774,8523368657784717525126),(775,3383607),(777,810742502202146832),(779,3547447),(780,824246703410593945),(782,4685689757393953241241532473016346),(783,3416379),(786,1040432681274704047),(787,571996609764109550677863374870),(788,9262121027),(792,1040455771220271273),(794,3547457),(795,3285347),(796,14315123807345938333762),(797,14942313105852063088706),(798,86870680715294),(799,126453099315302),(800,9262121072),(801,15052993570294320398402),(802,85771169087516),(803,10603585566),(805,1044962118284271751),(806,1008911880251637793),(807,3383631),(808,277331515939597768003812868140),(809,12013723786),(810,29319845736440270485192726),(811,129665559276916373820473366),(813,15436873824),(814,14630608986),(815,136348703965304),(817,3514715),(820,128652122570858),(822,7121285486749087408281),(823,1884294),(824,8265109706363072757856),(825,9150593984536695742522),(827,1884366),(828,846779546028163206),(831,1288077325875019807),(832,1134968685258842203),(833,4612231004014038630429),(834,1026919683100868776),(835,1917102),(836,1026942225639629000),(837,3416435),(838,3449203),(841,837770698043023529),(842,100066229624886),(844,1058460275534569670),(845,1589806406348177440),(846,29621708116834920073412634),(847,37783211944481459865616416),(849,3039579),(850,1950094376806252576),(852,37783211921949166198521888),(853,190767415156762),(856,3383667),(858,711654512695713825),(860,819708462857895969),(861,1013428126947156118),(866,720663362091008139),(869,1917157),(871,8634085111984552419361),(875,968376734893449369),(877,1008893188419747873),(883,15705358442),(890,12987070831177367224352),(893,86441553801713007995387935),(894,8412701700842472407194),(899,8412701696994047139979),(905,7140032177226189398194071995605024),(906,119861197062279),(908,100067235717174),(909,12987052816778589241376),(923,842273197621723275),(924,1040432681274695830),(926,100064820248630),(928,837768498281513018),(930,105562378387520),(931,1116992773347090489),(933,113258959781966),(934,1917158),(935,963869287847886934),(937,119856029548634),(938,123154564431968),(939,58035339139943329654644769),(941,1666395639909113906),(943,1058448728716075162),(945,837770698043064486),(947,66498742218954119836795020),(949,1135006073687965820),(951,309514329630138468605683433504),(954,1396148323836420134),(955,69823878811473873219543197),(956,113261912399926),(957,309517654212968340240143351840),(958,106115086680118),(959,11806208973588706598929),(960,981902930159517831),(961,1139539913509396685),(963,1116992771535577142),(964,123615100291544634567647238),(967,2213875032013177929754),(969,128658296619142),(972,869297544634908826),(974,138554371711148),(981,15705358542),(986,15436562490),(992,68915671624569631903293579),(996,1031429878388105249),(1003,27506309415035391927640086),(1005,26296202859679909463449626),(1010,15436333086),(1015,8043744286519219970071),(1016,14020088509750865256508),(1019,1687659),(1022,1049431081818857606),(1023,113259362132049),(1050,846779544618745990),(1058,74961665921321318558793817),(1059,15435964432),(1060,125359158403281),(1061,1884334),(1062,1425511),(1063,3383583),(1064,2629919),(1065,58035339135439730027274273),(1066,9150593972441799458873),(1067,1117015863091658841),(1068,10551947470165694996502),(1069,783720354011021446),(1070,1040455772629557383),(1071,2398328957551801262102),(1072,3449209),(1073,1008911880251736097),(1074,8264979067335235330075),(1075,10671448111),(1076,129758144315531),(1077,1026940026482163865),(1078,3247018815222586794006),(1079,36574286124865180886564896),(1080,12986944725439260139551),(1081,238046415151126),(1082,8486484160886587252763),(1083,2892063),(1084,15369683150),(1085,1697889498870243350),(1086,3383611),(1087,711647912471961630),(1088,114859759342597481028821024),(1089,1058466873409683663),(1090,1040433780853498025),(1091,1026940026280878283),(1092,1026937277300465809),(1093,981870488190722141),(1094,1040450824424702118),(1095,864776897878794299),(1096,1040450275608043655),(1097,1884267),(1098,1288079525166710815),(1099,1040455773166624934),(1100,120960977592459),(1101,7121262966551994310710),(1102,1044962120431952007),(1103,11437526296992653131814),(1104,15975443353523980795952),(1105,118211527385238),(1106,129758144094347),(1107,1288082823433150489),(1108,2629947),(1109,309514328670813196232205615135),(1110,1044962122311065775),(1111,2398346971950310744086),(1112,37782916796576829731733536),(1113,968361891486449817),(1114,1058470171944542378),(1115,117657006293078),(1116,981903480452710550),(1117,4612208495364367941682),(1118,3514721),(1119,29319845722916825407553568),(1120,13651113082135461191735),(1121,1292586425543950368),(1122,3121473),(1123,9298217483321558556876),(1124,2810167),(1125,3383643),(1126,15436914801),(1127,2842939),(1128,2580767),(1129,37783211917454912755327005),(1130,138547727220860),(1131,33853022344527157685223464),(1132,8412728729038447321295),(1133,1040449725382910154),(1134,129204025663563),(1135,1026944424327389391),(1136,125908511481958),(1137,2629943),(1138,1044962121573064870),(1139,3449175),(1140,1292580927314640918),(1141,26599578080272879938953242),(1142,3383639),(1143,136355079848121),(1144,2547999),(1145,1121523314097250473),(1146,1040432131183337622),(1147,1396148323769171990),(1148,9150593984536427307062),(1149,837770147750133895),(1150,3416445),(1151,3514655),(1152,2434136759790973803798492227059736),(1153,13825720350),(1154,113262583488576),(1155,13825998912),(1156,103366643826827),(1157,1139516821147566234),(1158,238046415151130),(1159,1117015867252408409),(1160,15033172015),(1161,1062978718233223343),(1162,2580791),(1163,9298217483321558515866),(1164,1414163272303042586),(1165,3416411),(1166,9298217483319410770074),(1167,1558296054712688666),(1168,62871780463815627174445190),(1169,15503999111),(1170,15704768542),(1171,542278793642921171429886263318),(1172,1134992872366907451),(1173,12987016787981636984849),(1174,15436472459),(1175,968361341193633816),(1176,945838393240854617),(1177,869295894763380881),(1178,309519165554827392302450991121),(1179,120410886193306),(1180,126454038667288),(1181,128657894260832),(1182,106115086909494),(1183,129206173802669),(1184,138554371612844),(1185,123159598211216),(1186,11806208971939372072977),(1187,102815746965565),(1188,3039553),(1189,716158662750707862),(1190,968361341596418201),(1191,1711436585998450748),(1192,37783211921949165929889821),(1193,3039543),(1194,37783396389387154447810586),(1195,1135043456143368222),(1196,1711471770639171692),(1197,828762947891413043),(1198,869293696008462448),(1199,1396148323836420118),(1200,9150449851754151936057),(1201,129207784546474),(1202,129207784136843),(1203,15772434571),(1204,12617969311018801094687),(1205,7084261359569871495198),(1206,136355885252787),(1207,1135043459364593742),(1208,13892837422),(1209,1058466323049865370),(1210,113647550331341190040584248),(1211,122408351372412926619615298),(1212,16912449583),(1213,62871706577752443885592712),(1214,1013428127551529110),(1215,1026944424931451080),(1216,1058469622188785869),(1217,7084252354570109820987),(1218,7932924208295196319882),(1219,8523377666084021330070),(1220,864790646137094288),(1221,1013428127954157718),(1222,1026944424662982860),(1223,7600896314770914394139),(1224,58337054090517623562469515),(1225,14362042451),(1226,837756402579406875),(1227,10200932376),(1228,136355146301553),(1229,127008962429102),(1230,1058466322915647686),(1231,9298140900131283918875),(1232,8043649714780571410522),(1233,15235342503),(1234,2842911),(1235,173175229112346),(1236,127007620407462),(1237,2066283061724913590294),(1238,11806479192865420607517),(1239,12987070831177165439005),(1240,1292563883072307222),(1241,1026944424662892697),(1242,9150512885652569923662),(1243,3579064711049474465818),(1244,3209985700644520198175),(1245,564565645462391544464620978314),(1246,1040449725517127830),(1247,12765709902292852490266),(1248,10551785325185745502233),(1249,29319698112917294823981078),(1250,12987052816778052313120),(1251,11437373169657520209951),(1252,8412584591307564245127),(1253,55616491349509745386070151),(1254,8412584591307698479279),(1255,8412526042313250930856),(1256,1589839395724034140),(1257,118761685926023),(1258,113813010128967),(1259,114363102478471),(1260,1026919682631098536),(1261,15033229408),(1262,102816082649222),(1263,846779546095444138),(1264,7084198277837396107289),(1265,1884207),(1266,7121294485151041167390),(1267,10551929453568162258970),(1268,824256049930616982),(1269,8265069192108837552161),(1270,1544782504635138079),(1271,1687599),(1272,1040455772629491847),(1273,1121502422369616022),(1274,864790096045736000),(1275,105564861620288),(1276,1697892797673570336),(1277,8670983144970466771151),(1278,1040450275608510671),(1279,675606471069343827),(1280,1022435325195247754),(1281,1040449725516931207),(1282,120960977551387),(1283,176473763995674),(1284,2398328957551801262106),(1285,927828395059970182),(1286,544757697290793403921059741836),(1287,8523413693231168536710),(1288,127008760471591),(1289,9150404794861318774800),(1290,972895731106177177),(1291,981903480452710598),(1292,101716571013289),(1293,1044962121573015718),(1294,76473708738656327804879028),(1295,9334894774494990540970),(1296,8412584596254762442891),(1297,1058470171944280203),(1298,1884299),(1299,14905428604010761609222),(1300,1062978719373934731),(1301,106115355115578),(1302,1040450275608019079),(1303,102816552403098),(1304,1058449279075721355),(1305,11745353744),(1306,1058470170803527819),(1307,968374535870038150),(1308,1040451375187288265),(1309,101167351808134),(1310,102266863665302),(1311,1040433780786192519),(1312,1058470170803527855),(1313,1121523315238314134),(1314,1044962122311327951),(1315,1121521666105204940),(1316,71032730754029767500349595),(1317,1040450275608289415),(1318,990912328907784394),(1319,11806479192865622130720),(1320,1040457423172321486),(1321,11806479192865622065184),(1322,846779546498138282),(1323,7969961829223346978968),(1324,65288746528717261354746001),(1325,1026944424327389329),(1326,1058466873409249419),(1327,129758144512139),(1328,12987016787981905813536),(1329,9298140884736309698590),(1330,990912328639144093),(1331,15638143161),(1332,1134992875521056829),(1333,119857371906203),(1334,1121524412602171542),(1335,96768768655499),(1336,981870488190181403),(1337,56825306493165181198278796),(1338,124806315221163),(1339,7084252339176946802713),(1340,1117019716348870822),(1341,1139531116342124698),(1342,1026919682631073959),(1343,828762948495466634),(1344,113811198820382),(1345,1117019716348993711),(1346,828762947891314822),(1347,8486367051903113371681),(1348,1135036313881641130),(1349,1116991675178483832),(1350,837770147146227847),(1351,66498483964537087903039633),(1352,8080601732130087682126),(1353,12952928352),(1354,7084261368920888057889),(1355,62266173752288553118916752),(1356,68915893012529460567990440),(1357,623996741022914030708003848340),(1358,5756005721419746385953),(1359,1666395640378908759),(1360,8412728729038313152669),(1361,9298276004824792498293),(1362,124806650757288),(1363,8412557571359201657000),(1364,138546586230896),(1365,1044962121572728967),(1366,68915671624569631903293594),(1367,846779546699481258),(1368,12349530247),(1369,1135036313881682090),(1370,1040432681274720431),(1371,1884319),(1372,1040437628540108969),(1373,8671010152272834715817),(1374,8375664084311025746090),(1375,8670879547333214011536),(1376,117655865139289),(1377,1053941280395296874),(1378,71032804604059206840533146),(1379,927840490828922958),(1380,15705358383),(1381,96768767647783),(1382,963853886832238615),(1383,1008905284121591904),(1384,126453099315247),(1385,869293695673106552),(1386,1008893188151312417),(1387,9150512902143969075257),(1388,1035926881885814886),(1389,11437373169657520111647),(1390,1008889889078911009),(1391,11806425149670160719904),(1392,74960116241692341310070841),(1393,1134992875521319005),(1394,98967590600816),(1395,8265069192108703334433),(1396,1135036313881764015),(1397,123315045737123898500644930),(1398,1135036313881641003),(1399,13651612981694099316791),(1400,7600743148397011410975),(1401,1040432681274515591),(1402,10847144909444330348550),(1404,123617129618052973334986786),(1405,9298212975316300472413),(1406,15772467339),(1407,1445724207983509554),(1408,129207985717422),(1409,5756005721417598640145),(1410,65288156192370657376403591),(1411,842270998598467723),(1412,65289853522512868277403784),(1413,1058466322579792006),(1414,9262121007),(1415,864774698855833633),(1416,864774697848676383),(1417,711652310518341665),(1418,981883686357368922),(1419,120960977158283),(1420,8634085138376321482785),(1421,176479401689170),(1422,1670868451063160858),(1423,15234982022),(1424,702645114417717281),(1425,15704342607),(1426,1117019716348625030),(1427,1117019715073728650),(1428,5313283863648569401369),(1429,842260551895662704),(1430,113810124882032),(1431,116561924391024),(1432,1058470171273437386),(1433,15705161807),(1434,12765561280206010277919),(1435,27808651527885493341773846),(1436,8265123235304366096417),(1437,1135030266232520905),(1438,128655745998912),(1439,15705161834),(1440,1917134),(1441,1053929733710987370),(1442,7600923336367873310753),(1443,1040455773166362759),(1444,1022419930287661190),(1446,8264961087019841667105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506467,get4 s2506467 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506467 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12320e5c01d0395 0x236a57bc5eb1236 0x6c38a439b8736 0x2d2e2d2860c8e2b) (w 0xe23bbc4bd0eed 0xa941198b4f8c4a 0x2b7e1988adf065e 0x19c1188a75141d)) (q (w 0x281c3bf4a758496 0x304254477f81e2 0x113413e84288953 0x4e213ec5bf053e) (w 0x42c556442981e2 0x9f613e85ac940f 0x2d46094884901d9 0x4c25a9c3c90a8d))) (q (q (w 0x2d562ac821f043a 0x25b62de85bf12d9 0x5025abc5550a8d 0xe745ab417182e2) (w 0x17b42ed8ada96af 0xe2c1c2899c96b3 0x97612e844c96b7 0x2d7603d8075032d)) (q (w 0x1d12249c4930895 0x11f413e4b5f817a 0x2d8613287da84fb 0x124258ecb1d1181) (w 0xf0c1d649a5934a 0x2d9613287b896c7 0xb8e106820705c5 0xe23a3c74712c1)))) (q (q (q (w 0x2b5c3df4961915a 0xe6430381ec95af 0x1244102803b076e 0x198c17282e1166a) (w 0x1624348868f0bc2 0x52438241ed81fe 0x181e2678a8e8733 0x392201c4030ecd)) (q (w 0x23c08f8a8f8036 0x6ac12b411f804e 0x9244ef4b67834e 0x8c2186c1ef061a) (w 0xd944ce41cb8396 0x2aec27d4b6986b2 0x182e31b860a96d7 0x25a44af859b1181))) (q (q (w 0x239c3328617015e 0x18de20786610d1a 0x198622a84590c85 0x2a9c572827f053d) (w 0x1d3214fc1b7104e 0x87410884fb0a86 0x19e2108c1c1053e 0x190214fc211037e)) (q (w 0x70427d81bf0b26 0x2db608386408b27 0x19022c9c1ef0b25 0x209c2c98aa70bf6) (w 0x6fc14f8211036e 0x2b9214fc2a10423 0x9fc1188a19042e 0xa7c0fb82110b27))))) (q (q (q (q (w 0x1402286788bf7 0x171c02745fb8bf6 0x8444f9804e96df 0x4e407782ee809f) (w 0x8cc199862b109e 0x54c15282310b26 0x19c36880770e62 0x17ec320829f0422)) (q (w 0x2d02027c04f0f9e 0x190403d804f03f2 0xb24572404f8bf6 0x2cac5834211857e) (w 0xa7e02780bb0c82 0x27a15fc1df14dd 0x26141ad87fb08c2 0xafc3a68a190a42))) (q (q (w 0xb1c14f8731029e 0xb0c0ef81e50f9e 0x13c14a829715ca 0x27e41f82110de6) (w 0x97a14fc23310bd 0xb0e53782bf80c2 0xa5c161801b0c81 0x27c15e81a7009e)) (q (w 0xb041658ae4813f 0x164c175409f813e 0xa5c14a809f03de 0xaf614e809f809e) (w 0xaf40df80450c81 0x54c45742bd85e2 0x1c436887cf0e62 0x194c0308233139a)))) (q (q (q (w 0xaf413482990462 0x13c04e882705e6 0xb1e0228652857b 0x13c15e82eb05de) (w 0x8bc00d8a84857b 0xaf402781f7013e 0x27e0608640809f 0x1e9a15ec55d100d)) (q (w 0x1ee2164c7bb055e 0x1f12178c80b01fe 0x1d7c01c45939622 0x10f4464895e8bf7) (w 0x293a230c461014a 0x1022403c95f11c6 0x71c29049858716 0xab4050885e939b))) (q (q (w 0xab40a7817e93e7 0x2a160c0808e82ff 0x2c1e05788e90cfd 0x136e24d84db0939) (w 0x151c2cb83530ab1 0x14bc0d884450b5a 0x69449685dd11e6 0x1d402481f7052a)) (q (w 0x29bc10b82c283ef 0x6c0fb82990cf2 0x164a0fbcb6f008a 0x1bac3948593829e) (w 0xf045a942938526 0x8ee11d88168bbb 0x1e1233cc5610071 0x1e16038867910ce)))))) (q (q (q (q (q (w 0x29a419848678ca6 0x298c394492d8f9e 0x16fc0fb865294c7 0x33c2cb85ac83ef) (w 0x16b22cbc295012e 0x31404c843308de 0x1414a82690b2e 0x2042219c8670ca6)) (q (w 0xfb440b446f8f92 0x27bc01c43ed8ffe 0x1a1a3e4c1f70b2f 0x1ffe0fb865303fa) (w 0x1a14022821d05dd 0x151c51a84fb0a5e 0x14243ff86870752 0x7dc3e4865304d2))) (q (q (w 0x7f402282ee843b 0x96c06881288a5f 0x15640318433079a 0xb9c49f83270d0a) (w 0x14841b580c50a5e 0x28d4285821f09f6 0x9a40fe83a90a8e 0x194c0028299052a)) (q (w 0x171c0fb85bf0f92 0x7dc343821d10ce 0x7de4b2891c81a3 0x10f210ec1f90a85) (w 0x1fc210fc45d014a 0xb84134cb350b02 0x17ac30f891b11fa 0xa56252889501fe)))) (q (q (q (w 0x1c8a068c0d10541 0x6ac50f429995e2 0x10ce22d84e285cf 0xeba068c0d10539) (w 0xebe52d83fd0822 0x2482088c50b0221 0xb4c1a0452f80c6 0x51c360458184aa)) (q (w 0x51e35a87030e42 0x164a329c3d31665 0x6042c045938196 0x16060be86068303) (w 0xda21e2c3cd0789 0x53c4f94369869a 0x120e3c184828c0f 0x1dfa0c6c18d0c05))) (q (q (w 0x5d408f46038292 0x11861598460823f 0xfa2297c0050a5d 0xd441b443e98356) (w 0xb4c167800686d3 0x1e0e082894a8eff 0xc5618c83151549 0x204218cc96b0e39)) (q (w 0x103c2e747c98b82 0x1ffe39387330fe3 0x219e02280490df9 0xf5248ec0c10341) (w 0x1aac246492181e6 0x1ba405087948d57 0x45c01f81308dd3 0x86c09541178236))))) (q (q (q (q (w 0x1b8415b87ba8437 0x1cd43b78720927f 0x72a3b7c7270e3e 0x75c4f441cb83e2) (w 0x25ae022811a9297 0x1e2a18cc3190e65 0xabc41f42c98592 0x293a4f4c7a10f9e)) (q (w 0x91435b49f3855e 0x1dbc50fc7210e62 0x28d625287ec8edf 0x24a438083070f79) (w 0x45e08b812a8e03 0x1dea494ca350fb9 0xed41a2477b85f6 0x15040888548876b))) (q (q (w 0x1c1e1d387068223 0x1f3a51ac10f0e89 0xb92578c7cd0ab6 0x103c1328491119e) (w 0xa44464843e9623 0x2cce13088f49193 0x1f2e3e7855d0f95 0x21045a9c55d106d)) (q (w 0x1f140af86c896e3 0x2baa0b0c1610e12 0x2dce27184e707ce 0xb7c01b82030319) (w 0xadc399403785c2 0x1bc48142038db2 0x1be40a289ac96eb 0x1c8436c82b70e42)))) (q (q (q (w 0x644305818e96ef 0x122c2c180930a72 0x103c3ff80f5091a 0x240a049c7330e4e) (w 0x24c39280b907ba 0x232c144850f056a 0x1ccc4a786a70d62 0x3d65b78721060e)) (q (w 0x167c19685790e61 0x24c23b8724831f 0x2ddc0c782b501ea 0x18d446586b110c2) (w 0x253c35786a70d5a 0xc1c144850f12ae 0x1cd437c8b6f0e42 0x25fc24f85c50e66))) (q (q (w 0x24e3958235099a 0xe207ac2650d05 0xad62b0818f96ea 0x1c8418c89510d6a) (w 0x1cc42e285c912ae 0x1be42668735093e 0x1f94049872b046a 0x1ee42ad87b68127)) (q (w 0x3ac14080e48af3 0x182e53582ee8503 0x1332341c04916c5 0x4da266c4d10e16) (w 0xbe43df44d195ee 0x54c35e46ad8e0a 0x52438846b58f1a 0x124306470b8e62))))))) (q (q (q (q (q (q (w 0x1efa392c5a911b6 0xb3457942998532 0x254619f87ea8fff 0x239c21e83d710e1) (w 0x21c6427866b0bda 0xd62535c15b0e11 0x229a216c42d16b6 0x15dc2d14af78be2)) (q (w 0x2bdc33a86a109ce 0x1b8c3e8878d0e8e 0x164c3e884690f9e 0x1f3a2c9c6e309ba) (w 0x1d1e01c86a18ac2 0xe257bc56d0071 0x79c3fe4b7780f6 0x1b440a987308ffb))) (q (q (w 0x1c725bdc7cf16f3 0x18dc59a46b58d6a 0x1d43064b35881e 0x2dfe2c688c096fb) (w 0x2c122c9c5930e41 0x1441414b05804e 0x2dbc03487448507 0x2dbc03d87449703)) (q (w 0xe45b786a09707 0x159c01c4b839706 0x1bc42b186ee970b 0x6c442e874c8ac7) (w 0x2ac453688ee970f 0x7141b789a90036 0x2e1c42583a513ae 0x109407248ef80f6)))) (q (q (q (w 0x884091896c970f 0xc541a7860b05de 0xa8c0f28aa70a66 0x275c00d8ab10a7e) (w 0x14240e28005164e 0x21740d885bf06de 0xe340f28ab08247 0x14f4091496d86de)) (q (w 0x16fc12d896d13ae 0x21740d8807b16de 0x96e2d380d08247 0x2de44a2840f15fd) (w 0x1b44420880b107e 0xa8c15282610ac2 0x96c03c801b1562 0x1ec01c818b0246))) (q (q (w 0x145c181c506de 0x2a7c3f9412391de 0x141628284ff1006 0x1b1c36987f10da9) (w 0x1fc603d884a8a7b 0x79455341238246 0xa8e28482a10546 0x275a091c0690245)) (q (w 0x29b21e1c3c70786 0x1fce1b781c50036 0x2176527885110b1 0x4b23f8c7f30fe1) (w 0x1fce02d8221079a 0x1522477c42b170d 0xea427849458332 0x25b6030859689e3))))) (q (q (q (q (w 0x19124ebc5211095 0x18c5c08a6d8292 0x2a7e5b7814700d2 0x1c12536ca6d0e89) (w 0x1bc33c4aff8abe 0xe403d870496f3 0x191438885610abe 0x1c3c2ad87109703)) (q (w 0x2e2603a8038970f 0x2e043888b8b8ac2 0x262257fc71115fe 0x11c5174989834e) (w 0x2e364e9818a9703 0x2e3e28f81e514f1 0xe561ca81e70a65 0x2e325c8c5f10cfd))) (q (q (w 0x16ca5c6c45308b6 0x23ea196c32d0afa 0x237c5b4457d816a 0x13dc2c1840b13f6) (w 0x22c225cc4b9060a 0x5c2458c5750af6 0xe0c1ba41718166 0xe0e331848a86eb)) (q (w 0x11a4331c5c71075 0x27ee2ad883e88d3 0x26ba5b4c0750cbd 0xddc29049af88b6) (w 0x38c07680230042 0xacc4d84021804e 0x9c21bbc0a11382 0x4144a6427192ce)))) (q (q (q (w 0xa3e159828e9363 0x75e0f181d70a41 0x2af20f1c3f50d31 0x8c455a82eb042e) (w 0x2d7448249c18382 0x1d125c9cb6f0f9e 0x1d7c4e0801b12ca 0x2dbc0fc8b9311ea)) (q (w 0x8c45b78abe8ebf 0x18455a8a190382 0x23d65b787450092 0x2dbc47a81fb0e89) (w 0x145c1890691eb 0x241247acb6f11ea 0x6ac3e782c31706 0x23d40e0826d034e))) (q (q (w 0x7b23afcb6f0ebe 0x6ac16148f5881e 0x2dbc3af8770957f 0x1dc65b78af10ebf) (w 0x1bca5c9c5610f96 0x2e5e3728b958abe 0x26341ce88db1271 0x4ba49cc6e50dda)) (q (w 0x158c23a8b998362 0x24e437944758dca 0x1bb437288df08ea 0x1b9223acb9508da) (w 0x157c377803916fa 0x1b922b1c55d0ac2 0x157c2b1803900f6 0x158e37984750ac2)))))) (q (q (q (q (q (w 0x1b7603589970db9 0x18e2376c1010329 0x2c4a31cc4a10946 0x1b7656e86eb0dba) (w 0x1f7a49cc25102e5 0x2062391c723136e 0x265e39986d302aa 0x2b3656680a10ac5)) (q (w 0x2da24fdc9fb1075 0x138a56ec95100f6 0x10bc14349319262 0x1efc0378146850f) (w 0x1f3c2b0855f0072 0x14cc0f280ec885f 0xe643df4395872a 0x2c4e5c886748733))) (q (q (w 0x1b8a5b4c09d0e71 0x159441c46dd8dba 0x1adc0a786b29723 0x5940a986d88d67) (w 0x7d452a46b38d66 0x3fc17d82e08d6f 0x99415380368db3 0x21c409d403783a6)) (q (w 0x28e051845d10e3 0xfae1f588c30275 0x1cc1b180750a5d 0x117644c897f11b2) (w 0x1b02461c91505c9 0x223c3dc49159426 0x2cbc46683589427 0x1d3433b8111073a)))) (q (q (q (w 0x23362af88168223 0x65c0cc831115d1 0x2a92188c1f9021a 0xc441f8830d16d6) (w 0x242c5748b6b83f2 0xc4603b81f90622 0x4bc5a0490b8e9a 0x171c18881b11216)) (q (w 0x4341f98b2a8623 0x16fc53c43f380ee 0x40c188832707e6 0x64c0cf81a30332) (w 0xbac08680770342 0x43403b89dd032e 0x40c0ca8a2e8207 0x2d02081c0770512))) (q (q (w 0x28dc39e431180fa 0x40e03880770206 0x24bc0b2806b0015 0x5ca1f9c0bd00e2) (w 0x1bb40d0819f04be 0x1bb603b807100d6 0x1dc3768b031465 0x50c1f9814100e2)) (q (w 0x200422d880c87e7 0x197632e88088ddb 0x85208dc11b0259 0x157c3d4490b80ca) (w 0x1cba581c7b91467 0x121a595c70f0296 0x11fc3cb4487869a 0x1e5c0a5871c88ff))))) (q (q (q (q (w 0x2e6e37f85c90bde 0x2e6c3c6814902dd 0x222424a416f8dfe 0x1cf403087189737) (w 0xc2618487910036 0x50c184808501d5 0x1cf403487788e33 0x1de63d0816f00a2)) (q (w 0x296c16c81df011d 0xca434a8b4d0b8a 0xa043bc87190f36 0x50c18480e5012e) (w 0x23a38cc16f010a 0x1c643c6889b1736 0xc240728281012e 0x50c3cd80850ef2))) (q (q (w 0x11c3f9428182de 0x49c04b83590e7a 0xc260b781430f36 0xc2426186b90f19) (w 0x2d32184c79702de 0x29cc18e878d0d2a 0x5bc184820b012a 0x82c022873c8417)) (q (w 0x22c0168027005e 0x13d2043c281010e 0x2340438235010a 0xbc0b781430f36) (w 0x172423f402f8502 0x1ad2043c02f0d7a 0xbe01780870bde 0x17bc3c6814f0e39)))) (q (q (q (w 0x121401786df0b92 0xbe01786df0bde 0x160c27b8ae908e5 0x12e40c58795081e) (w 0x1ec3d2878716fa 0x213c35885c10b8a 0x17bc38e802f0f36 0x13b424a85d9010a)) (q (w 0x21e3d085610eda 0xbec52985750b65 0x2ba45a48a2e8117 0x1e1c045878b03f2) (w 0x171403d87a50f1a 0x125401785c10b92 0x1e842b0876d09da 0x21e04386a70c56))) (q (q (w 0x167a045c4cd0b79 0x16da046c2af13f2 0x3c145416f8aa2 0xb4c004400f851a) (w 0x554005420b859e 0x2dc3aa42818eaa 0xc261c2888c8517 0x2bda1c2c8cd0fbd)) (q (w 0x1943a2447380d6 0x1c457b447f80be 0x12e60b48a6a890b 0x1b7425c8a770f89) (w 0x1f7c46d88128973 0xeea261c55f0aba 0x13942718a6108ca 0x9aa232c66b0d4e)))))))) (q (q (q (q (q (q (q (w 0xbb6176812b04f6 0x1d12266c10d0e6d 0x5ac3a24551953a 0x283a2bac00b0eaa) (w 0xa407146958332 0x19c0cc84128053 0x6f406888848d6b 0x1c455e8a7e837b)) (q (w 0x16fc54181b103f2 0x1dc4b886948d73 0x1c6603e8a0e8dbf 0xe435c84cd0dbd) (w 0x1b7c0e181928dbf 0x133601c86b9099a 0x1bc235cc2af065d 0x205236fc6f30ab6))) (q (q (w 0x1cde2ad883d1162 0x2aec0dd81b10e31 0x2a94528471980ee 0xc2c03e8719139e) (w 0x1cf62ad8ac28e33 0x9345528ae515d2 0x1336266830b0e32 0xd0238ccb6b0361)) (q (w 0x4f43b6cb6f155e 0x1c64507822f045a 0x4f603e84cd00ee 0x1c403b807d0d29) (w 0x1c403b8192845b 0x260c3e9422d845a 0x12b448f44cd8e02 0x15962b288228d2b)))) (q (q (q (w 0x20ba38cc4dd0f91 0xbcc17d82f90116 0x22e285850d06a2 0x157401c88ad103d) (w 0x209c28485070ac2 0x1de62ae8ad88a1b 0x15744134787915a 0x22c07f82d68f93)) (q (w 0x142c283821d0f66 0x6b43a780af100a 0x209a16bc1a9035e 0xb5c36547f38ab6) (w 0x6bc0d489f5148a 0x6cc286879b035a 0xb5e28385090a3e 0x1ecc04580ff0f1d))) (q (q (w 0x20142858507043a 0x6bc2e28ae08d97 0x266a3c7c1ad0352 0x21e43e4881f05ae) (w 0x1b2c2b242d78a1a 0x207c470899b0fc6 0x27d43c782d70f92 0x1e6c0d681af0352)) (q (w 0x147c40f42d78a1a 0x159628485070f92 0x285216bc2d70366 0xfcc4fa46cb88ee) (w 0x207c01281ad035e 0x143428385090f92 0xfce16b872b0352 0x1cac1f9807d10f1))))) (q (q (q (q (w 0x1f2440f802505ae 0x6a428685070a12 0x1dd447186b887e7 0x1caa045c7b30116) (w 0x207c01282d7045a 0x143428385090f92 0x40c045422d8352 0x6cc01283f3045a)) (q (w 0x1cac3e48565103e 0x1e3c2e2882b05ae 0x1424283850d0f36 0x6b40d781a913ea) (w 0x22e25e8a64804b 0x156c3f188c71045 0xd5428388270abe 0x960128719045b))) (q (q (w 0x1e1a16bc07b0cdd 0x6b40d48507035e 0x146a1f9c8270a12 0x23ea286c2af08b6) (w 0x157c3f145658182 0x209c2ae88e10e33 0x16fc41547878fea 0x6bc0d489f50a1a)) (q (w 0x209c0128811035a 0x11bc03586128f1f 0xfcc3cd878f02d6 0x6b40d781a913ea) (w 0x963c380251022 0x19e2060c0c10f01 0x209a012c827004a 0x6b40d781a90ef2)))) (q (q (q (w 0x2bc03e872a87e7 0x23843a7840f1192 0x8b42af88050fc6 0x2c04456879b04ca) (w 0x147c28e81b306b6 0x1ecc41385090a0e 0x6bc0d681a9004a 0x209c2a783f30a1e)) (q (w 0x2e4166827c804b 0x141c10e854e845b 0x19e401288270a16 0x8762e18025904e) (w 0x44213ec5c70049 0x14241ab8351148a 0x4460d781a90a0e 0x1294088884509a9))) (q (q (w 0xd5428388c7100a 0x6b4413876b09ba 0x1fcc41181a9035e 0x1c6410e827d1056) (w 0x17240124111904e 0x25c2012c1111022 0x225c49b41118ad6 0x67c0cc811115b2)) (q (w 0x1cc1d981a10346 0x2a543aa41118036 0x6b632680630353 0xf440d7c6470071) (w 0x9f63068ad0843b 0x110c25480630c12 0x247412f823086a3 0x1d41d98195033e)))))) (q (q (q (q (q (w 0xd5622184a916de 0xd5e012845d0c99 0x25040c382f307d1 0x177446f88af09b6) (w 0xf843e785b90a8e 0x285c1ab85610d0e 0x216c03f823d008a 0x2dbc04e83550072)) (q (w 0xd4405c84430952 0x20fa0c3c025043a 0x1f3c42f82b70b8a 0x15841f084090ac6) (w 0xe405c8b6f013a 0xd4c1a7821d06a2 0x51a1aac075030e 0xd521abc1430252))) (q (q (w 0xf401c8357047a 0xd445b78075008a 0x61e0c384270856 0x28ec11882a5053d) (w 0x1d1403f86b3053f 0x2740c383b3032a 0x2e422184a916de 0x26920c3c21d06a2)) (q (w 0xea431f435181fe 0x158a1aac56b1592 0xd5e32686b313c2 0x1fa1a8c35110b1) (w 0xecc0ca8745053e 0x2dbc04e83570092 0x2e422184a9043a 0xd54304429f830e)))) (q (q (q (w 0x61c22184a90c1a 0x18c14f4187853e 0x6c0624187830e 0x22d43c9429f830e) (w 0x2d40cc819506ab 0x2d60c38419053e 0x2d4291801b0331 0x13409440b58766)) (q (w 0x61c20c40438086 0x10542138898809b 0x1360c380b5009a 0xe9c04e8a05026d) (w 0x2d43838a9e816b 0x10fc32c85f1004a 0x62c20a834f084e 0xd6c10e840b013a))) (q (q (w 0x13d205ac04d088e 0x1f3a0c1c3fd0306 0x8e4198418782ae 0x111c05a8418853f) (w 0x111c20c40b5809a 0x21144364357809a 0x68c0d088b7033e 0xfa65c1875502ae)) (q (w 0x102c1f482cd1475 0x8c06280b50b8a 0x27410e804d088e 0x31453c8354818b) (w 0x6540cf819906ae 0x13401180b50766 0x8c00d80c88047 0x133438087a6809b))))) (q (q (q (q (w 0xd4c213805c816b 0x31615e880a80bb 0x30a10ec4810875 0x13422180230b52) (w 0xd560bb8128857b 0x1c941f083a90861 0x18f21abca171286 0x2dc1ab43e98502)) (q (w 0x1342218447057a 0x2dc3068430857b 0x30a1abc04d0886 0xaf4011835700d2) (w 0x191a15ec2bd00c6 0x139433a85f10276 0x250426386db1222 0x26a424f81c7034a))) (q (q (w 0x13ec01c849b0a8e 0x1d4022804710ce 0x26741f183a512ce 0x6544a24357804a) (w 0x267400d888906ae 0x27415e8411074a 0x9402684470046 0xecc44b874c857b)) (q (w 0x13415e83578362 0xecc03a86868767 0x110c5a542bd857a 0xd5e1ab804c8767) (w 0x6c1f9c5c106e5 0x21a21abc2bd06ae 0x6944e644098752 0x1a1c204894115fa)))) (q (q (q (w 0x237c279842b072a 0x17042e2852f07f2 0xaf402684470886 0x8c1ab80050186) (w 0x8e1ab8075004a 0x156c334404d80fa 0x1a1a1abc641057b 0x2ec586440980fa)) (q (w 0x13602680390046 0x13602680730045 0x18fa05dc3a50831 0x1056306807d109a) (w 0x13406380790045 0xe9c1d98792809b 0x285a063c023017a 0x13406384470886))) (q (q (w 0xd4c03983b08767 0x13401180c70766 0x31c1d48414818f 0x8c02680bd0886) (w 0x13405980ba809b 0x13601184090046 0x13602681110045 0x136026813f0045)) (q (w 0x106405e807304f9 0x1341a4807d0072 0x13622480238046 0x27f405dc0751095) (w 0x2dbc00280c90046 0x31e0208544817b 0x5dc5a888db1095 0x1140128055073e))))))) (q (q (q (q (q (q (w 0x33c06b80d510d6 0x30c0648075017a 0x2f60128b6f000a 0xf342cb88a51681) (w 0x94435805506aa 0x30c06480cf008a 0x33e05e8b6f000a 0x2f44f78a6f0071)) (q (w 0x288206ac1db03c2 0x131c54d40d7804a 0x4465b7879904de 0x4442e185c91675) (w 0x4ac018834f0b8e 0x104004805102ee 0x35406b812700a6 0x14061817701a6))) (q (q (w 0x82a020c02516de 0x5dc02080ed1322 0x33c5b780050186 0x9242cb4041804a) (w 0x165a029c1770682 0xd040298009049a 0x25406680bd02ee 0x2dbc00280c30082)) (q (w 0x6ec33b4041804a 0x2f42cb824d14de 0x106022804101ae 0x14e1a983a11499) (w 0x221a05ec02506b1 0x9443540cf804a 0x35601288de81a7 0x26ea076c0251319)))) (q (q (q (w 0x944d94111804a 0x260128008827f 0x291a003c025000d 0x94424427d804a) (w 0xd3e01284c08693 0x1bf21aac02509a5 0x943424359804a 0xec601289c8873f)) (q (w 0x23621d9c02514b5 0x943444415804a 0x110e01289ce8833 0x2ab2223c025154d) (w 0x9454c445d804a 0x120601289d888df 0x2b12168c02505a1 0x944bf44a9804a))) (q (q (w 0x13360128aa08983 0x281a11ac0250469 0x9410744d3804a 0x136e0128888841f) (w 0xeba279c0250f81 0x9453e43af804a 0x1426012877e8a0f 0x1dda216c0250859)) (q (w 0x94105450b804a 0x82e052828e804b 0xa3e40a855b102d 0x1a5c196c32d0b3d) (w 0xe41e889028a3b 0x1516398856107a3 0x153e3908a1f0661 0x16a64fe802307b9))))) (q (q (q (q (w 0x15843b945b984fa 0x1d4314460d8fb2 0x1f642af87d500f6 0x78c076460d8c1a) (w 0x77617c81dc83c7 0x4461d081110931 0xbe62d4834911b5 0x1ce2314ca311069)) (q (w 0x149450085a3054a 0x16a4472845300ea 0x2cca342c1c1112e 0x3f409c4689813a) (w 0xcc10b82568dfb 0x41c38a819e84af 0x69c0d283250216 0x1641a6822304ae))) (q (q (w 0xca380c5c102fa 0x1c0450681a716ce 0xd4c1a6822302fa 0xb1c4a3403380b2) (w 0x18ac14e82a10662 0x4e4504884f054a 0x1dc40fc82310466 0x14aa0bec1c10446)) (q (w 0xa7646383a51662 0x104416883a10179 0x292c50181c50612 0x1c0620880bc8613) (w 0x72a383c5bf13d1 0x53439041cb834a 0x53635986e30d82 0x1dba38cc2830b01)))) (q (q (q (w 0x274437a472590fe 0x4bc560472b894a 0x6c43a68b4109aa 0x139c11e869a8e9f) (w 0x1a6440b83e309b6 0x114c23b80d308e2 0x1bcc0c583dd06d6 0xca404e80a1015e)) (q (w 0x89c42f43dd8f42 0x88c34383dd0276 0x278c19489e90f42 0xf761658692844f) (w 0x20dc39685df0e19 0xf5c10f469b9026 0x240a10fc5ed11ce 0x4da386c4e71626))) (q (q (w 0x286a146c28d11e2 0x11f40974387870e 0xc5c35b476f8b52 0x7de0fe81f68d6f) (w 0x29a409c85e90b6d 0x17a642087310e16 0x47444083bf04cd 0x179c53487610bd2)) (q (w 0x26b40e985eb11fa 0x18ac49687111082 0xca43988139109e 0x18ac49685e90412) (w 0x1cc41948139109e 0x7ac4d382e4823b 0x28c37941d38a92 0x28e40b81570ff6)))))) (q (q (q (q (q (w 0x826329856d0bf5 0x4721dfcaa9107d 0x171440b45e7932a 0x2840a788068bd3) (w 0x17044204653855a 0x1c3410f88a68ee7 0x5443e78b6f0f42 0x1fa437980a30476)) (q (w 0x87e40b87fb0e62 0x10f2386c8d10cfd 0x2b923bbc3d713da 0x212a3bfc2d3059e) (w 0xae401c478180fa 0x19fa3c3c06b0573 0x1e4e35c878f90a2 0x28223ccc8ff1129))) (q (q (w 0x230211cc7310472 0x994146479b8d16 0x8923d9c7b905e2 0x183422b47c182ae) (w 0x13e630684f888af 0x17f22a9c60d0aa5 0x18341a545fd8c1a 0x18ee306863a8697)) (q (w 0xa321c60d0c85 0x183405440038c1a 0xd0e30683428153 0x19423c4c60d0f11) (w 0x18344bb46518c1a 0x1f563068aea8f93 0xeea2e6c60d0b99 0x183433043bb8c1a)))) (q (q (q (w 0x1f663068b728cc3 0x119231cc60d0c71 0x1b5c39844658c1a 0x1f3c0b18b0f02ae) (w 0x1d43204163902e 0x1f8e5b78b928c1b 0xfaa3abc75710a5 0x2dbc23f43eb82aa)) (q (w 0x1fd60a589208fe7 0xb6a35bc1ab0d6d 0x261c2d442db96de 0x69c0f2829a900b) (w 0x1f8c3e741e5871a 0x1c4430186d08537 0x279a1c6c7cf0f72 0x13b2408c0af11d2))) (q (q (w 0x2b2240fc925015e 0x126c17c84fb12ce 0x24dc03a8039074e 0x101c1d3c045074e) (w 0x2102203c3a70332 0x209e3f688238abe 0x1682415c10905a1 0x21022f1c2af0bc6)) (q (w 0xeb2417c83d0ab6 0x171410c8533069a 0x13ec290894b0546 0x1420981f90462) (w 0x1ec00d801f037e 0x8c2151c01b11f6 0x6c47d43ad9566 0x3bc0be8902906b))))) (q (q (q (q (w 0x51c57482ef09f6 0x1c26985c1042e 0x262403d80771432 0x8c40338b6f0546) (w 0x2ac40df883503f2 0x6fe25e849882fb 0xb9417a82f70319 0x4e42f5861f1232)) (q (w 0x7ec11842a384ca 0x131452e44d38376 0x131c52e44c58ab2 0x2c2c2a3838d098a) (w 0xe3639881a5000a 0x1e841c682f10545 0x20943dc826d156a 0x7ec11180350a6a))) (q (q (w 0x1cc40e681a70f9e 0x93c5bd81df0466 0x28ba0e6c4d300e2 0x7ec0e6804f008a) (w 0x7362f98330809f 0x1f3c50989950e16 0x86415f41df8f72 0xab405087b284db)) (q (w 0x1d343b78b408547 0x62c15186f30362 0x1ee413282f10fb6 0x1ee44d38918857f) (w 0xa24383438d85e2 0xe3417d88410652 0xacc37244c58f72 0xe9420344d38fd6)))) (q (q (q (w 0x2b52383c52b0be7 0x20d6372807d00de 0x2116035807d0d85 0x59c422855f0da1) (w 0x1f43df484580d6 0x21145ba8ad49093 0x21160a880cb09ba 0x6ba340c5c30d01)) (q (w 0x1b440a888450572 0x59c42280390ac2 0x59e2b08b2c82a3 0x6be03e80790072) (w 0x190215cc07706e5 0x1dc422c74b0abe 0x214e2cb885180e2 0x157c3614867835e))) (q (q (w 0x219c48181550da2 0x1b440aa873090d3 0x1ec03a828090d7 0x158401c886909ba) (w 0xe4540886710d6 0x219c434886b0ac2 0x157c42480388503 0xe2424c7cf0ac2)) (q (w 0xa044f7886980d6 0x21ac036828090d7 0x61e0c3873090d7 0x55c38f48798abe) (w 0x55c3e9487f8f4e 0xc8c09848818e6a 0x7ec514432380ae 0x2aa40a8886e83f7))))))))) (q (q (q (q (q (q (q (q (w 0x20fc37988170566 0x25bc43748858f42 0xacc1f6855f0502 0x1ec1bb890290df) (w 0x44c0cc826115fe 0xfc417580ef0216 0xc3409e8aa50616 0x88c57481f91576)) (q (w 0x1f7c49c886e827b 0x1664065821f0abe 0x43c15c4377886a 0x21be03d85f287e3) (w 0xc121bbc3f106ee 0x10d403d83058332 0x994461895e87e3 0x7ac02583f11606))) (q (q (w 0x10d409e80a50566 0x1182025c37701de 0x1fa444287b907ae 0x16821bbc5990196) (w 0x157c4b787a910f6 0x294159859906ee 0x2b54436895686ef 0x102c037807d0992)) (q (w 0x4f4025837712e6 0x16640658b6f0b92 0x12e2e180a5086a 0x1a5c1058a110b45) (w 0x10f432c88ed0c2e 0x12c0d8862706b6 0x225a025c2b3014a 0x2d0403a80a58326)))) (q (q (q (w 0x12c0c581b1168e 0x16a4243842c8097 0x25bc2af83be827b 0xd6e5b287a08417) (w 0xbec07f83d50f7d 0x1f742af880a86ef 0xf5e050828c877f 0xefc25288231251)) (q (w 0x99415983d687e3 0x246445486b88567 0x27142e68638886b 0x20b447f88bd0dfa) (w 0xb92230c4a50ed2 0x1854311889f1596 0x1f0c07f87a68993 0x7141b885228b47))) (q (q (w 0x92c124864c8a47 0xe45ca88348b9b 0x1bcc0a884dd0ac2 0x158c375462782a2) (w 0x1cc03c87548dfb 0x40438a87548fbb 0x19c241ac627020a 0x1f7c41a8141090a)) (q (w 0x121631381430fba 0x1b22338c9110071 0x121438481591216 0x1d9a242c6270dfa) (w 0x2bfa37ec46d099a 0x172424240f581ea 0x1c2603787de890b 0x172456a88170abe))))) (q (q (q (q (w 0x189c33884850c4e 0xd044998338890b 0x1f7c47288128673 0x1212313c56d0ad6) (w 0x9ec48444858b92 0x1d9e18e8051024e 0x1f7605b8041033d 0xd6438a896d033d)) (q (w 0x16404783f70782 0xf06016847b01a6 0x1f74071812101d6 0x9540c0802d05a6) (w 0x1daa3eec143090a 0xd0409682cf00ae 0xc7418f876a906b 0x1dac4b588348ed7))) (q (q (w 0x50c24287dd0b86 0x4b4022811a906b 0xb3c58a887b80ae 0x21ea442c9a10682) (w 0xce41678acf063e 0x172441a8885094a 0x127c3ee8143090a 0x4c406f85a48673)) (q (w 0x10c241ac0570342 0x2a942848507171e 0xd0416782d5106a 0xce424f87dd0212) (w 0x20a43dc4850286 0x2f422783630462 0x33428484810a0e 0x15c028809701be)))) (q (q (q (w 0x21ec096817b00b2 0x50c2428341059e 0x99a041c49f0fba 0xac429b8571040e) (w 0x16842ce85b30552 0x178434b86a705be 0x2a8c2e786910d62 0x102c2e382651516)) (q (w 0x144428f8ad8819b 0x2a8c2ce85850a4a 0x218434685c71516 0x126407789190c42) (w 0x9940c484df019a 0x1c2838acf0962 0x35c3b58aa50e82 0xbcc190831d063e))) (q (q (w 0xbc24f83390106 0x20e3ee85c916de 0x14ec01c83ad0cd1 0xa4416f85850452) (w 0x4d430b85e10d62 0x253c4aa86af0d4e 0x9942e38a8b1546 0x1d0424080070a0e)) (q (w 0x279406b876b154a 0xbcc190831d063e 0x20c3ee8b6f005e 0x9c42b68ac6819b) (w 0x1c55285670cd2 0x1f7401284430072 0x50c0668341059e 0xd3c41a4025890a)))))) (q (q (q (q (q (w 0x23a09ac1a106d2 0x49c1a780db1146 0x4d40208109025a 0xd04242802500ae) (w 0x45a012c143019a 0xd244bd40cd84ba 0x45c06680d301c2 0x25c06f88b8819b)) (q (w 0x19e2066c341019a 0x1040d08ae50886 0xd0416780cd016e 0x943ee8143090a) (w 0x9944aa8ad2819b 0x26843b5874101fe 0xc8418e831f13ca 0x20c01280cd05e6))) (q (q (w 0x963ee8b6f005e 0x652041c4810ed9 0xc3c3b681f30e2a 0xb3c0418185026a) (w 0x1214012866d061e 0xbaa012c7dd0286 0x20e129820f073e 0x1d9a066c0b71395)) (q (w 0x25406681a3020e 0x1f740a18083059e 0xa1a041c485004a 0x11f423d835504de) (w 0x10402880e70262 0xb3c04a80cd0346 0x15844ae40cd96de 0x121404180cd01cf)))) (q (q (q (w 0x9412880390286 0x20c18e80e68107 0x9601282510072 0x20e04d8b090899) (w 0x15842af87090071 0x2bfc2e4814b102e 0xad43984025804a 0x52c3884025804a)) (q (w 0x68a04dc8170e62 0xb3c0d383930082 0x5407140cd812a 0xb3c04a80cd016e) (w 0x9436d84850286 0x84c0b940cd8b92 0xfa41d883410a12 0x50c09581310212))) (q (q (w 0xa400340e78db6 0x652014c0b70a12 0x9340ed823114de 0x4b60a1839301c6) (w 0x9436d804107d1 0xcd409641358b92 0x39c18f8029026a 0x9436d84850286)) (q (w 0x196a073c0cd0b92 0x29bc04088e50502 0x38c12681db03ce 0x9424281430726) (w 0xfa2040c1350b92 0xcd40958131007e 0x9436d81430102 0x84c4ef412d8b92))))) (q (q (q (q (w 0xa418f8131022e 0x50c073812d0762 0x172401286db090a 0x6422740e7819a) (w 0x16c06980e5025b 0xfc1f480b70052 0x12140a1812b0262 0x3342e480250db6)) (q (w 0x16e1408626807f 0x1ff41f480d703b6 0xc7c01480e70072 0x172401286db007e) (w 0x35e0a18485019a 0x4d406b833501c5 0x50c01f831f0052 0x172401286db090a))) (q (q (w 0x2dc0154029819a 0xe24227402b88f6 0x11ec015813501ca 0x1b6c2428143069e) (w 0xfe01485c9004a 0xe206bc5c31675 0xb4c0ed808100b6 0x12143fe80d70062)) (q (w 0xfc01485c9004a 0x1fe022807e8103 0x1fc22181cb0e99 0x10641698b6f05f2) (w 0x34c1e7812708f6 0xcd436d802901ca 0x33409a808101c6 0x50c24285c9004a)))) (q (q (q (w 0x8840f88b4080ff 0x16a06bc0cd0886 0x1fc06b8039038e 0xf3c5b783cd05a6) (w 0xcd401480e501a6 0x50c09a808101c6 0xe4424285c9004a 0x39407182d505a6)) (q (w 0x121409a81430102 0x4d404080e30676 0x130a02dc4850286 0x205c002840516c6) (w 0x124c02e844a80ff 0xdb41e180d309ae 0xac1aa80b7000a 0x14140807e800b))) (q (q (w 0x1b6c02d8029007e 0x172401284850286 0x1c00483e8800b 0xae1b380bc8053) (w 0x206c36a81550e69 0x121405b8134807f 0x1761d182d080b7 0x7841a08121082e)) (q (w 0x113c1c480bd0062 0x16c0758097089a 0x121400283e90286 0x4b42e480250db6) (w 0x16c242814301d6 0x1fe14089108063 0x50c1a085cd0072 0x1b6c0668029063e))))))) (q (q (q (q (q (q (w 0x1fa014c5c9004a 0xfa203fc5c9004a 0x2060dc81bb144a 0x248c38a853f05a1) (w 0x29bc118853107d2 0xa3c04086db03d2 0x37423d805b0b8e 0x50c1a081210062)) (q (w 0x1fc01c824d000a 0x9436d84850052 0x9414040298b92 0x1f7a014c029004b) (w 0x15742af88130b52 0xa406f8025102e 0x1600285c9090a 0x9603b80790b2d))) (q (q (w 0x6843208a790ef1 0x5c402281990326 0x67a014c0250b8e 0x940148171008a) (w 0x940d18485000a 0x12140028171008a 0x123435185ce800b 0x1b040ac87028053)) (q (w 0x15b44f540319642 0x19c034805b8072 0x2a1c409407f8c9a 0x2f643f87ae8103) (w 0x169423b800500fd 0x2642c0407f804a 0x19c01c8b670066 0x164266846d011e)))) (q (q (q (w 0xa4c2d280ed029a 0x1403f81450286 0x1932019c015004a 0x94002814d0d76) (w 0xeca03fc0170032 0x1fc01382931316 0x940028019002e 0x11b42d240178066)) (q (w 0x94002814d0766 0x35433b40198066 0x2dc0728097145a 0xcc00b814308ee) (w 0x2dc23b80830032 0x6600b81430032 0x1c0ec806713ad 0x299c191813104fe))) (q (q (w 0xd24431814301be 0x19342e580d30796 0xa4c2d2847d0066 0x1e0028019004a) (w 0x38c0908359082d 0x287414988630286 0x110400380e3012a 0x2dc43180170286)) (q (w 0xf24067838b0692 0xcc23885cb01a6 0x9414985a508fa 0x19da003c0050032) (w 0x2dc003845106e2 0xa4c2d2847109b6 0x1401280190c9a 0x23344f540078066))))) (q (q (q (q (w 0x144f58879000a 0x1400381a9074e 0x66440881a802f 0x13d41ff8373075d) (w 0x2c2b184770b82 0x1d1431e8153029e 0x12f400380050286 0x12f452e8b40804b)) (q (w 0x5e00b8025074e 0xe9c57f81491205 0x94536863c804b 0x1c0028017085e) (w 0x56c0248b5e802f 0x158c0df8aff093a 0x140a181410166 0x56c3658562804b))) (q (q (w 0x43c0828a350c8a 0x960038005004a 0x57c309806d1089 0x19140d181a1033e) (w 0x140878105146a 0x24bc0a04033800e 0x50c003864502b6 0x22cc02f8b2080ff)) (q (w 0x1b0203fc14300fe 0x22cc2b1815900be 0x1403f87030e8a 0x2c5a03fc143000e) (w 0x170410d4083897a 0x68c4d884bd0132 0x1044019807f0106 0x50c0038005004a)))) (q (q (q (w 0x1b744978782804b 0x143aa874502d2 0xce00b8025000e 0xcc4d8805f0589) (w 0xce00b8025000a 0x58402f85510ea9 0x9400380050066 0x11cc5734017802e)) (q (w 0x96002816100da 0x1d2a019c4530b51 0x1b4003805f0ada 0x28da02fc06b0072) (w 0x1c2ba406b800e 0x2cc0a186c5000a 0x9402f8005058a 0xc60188562804b))) (q (q (w 0x1426c84270d96 0x5943c2800a80bf 0x14424406d800e 0x158c20b86ca80ff) (w 0x17c265807f00da 0x50c2e080ed09ea 0x40402a86fc80bf 0x2ca43a2405588ee)) (q (w 0x13d423b847500aa 0x1c0028143099e 0xc6002803080ab 0x2cc0a080450231) (w 0x1b60a180318062 0x156036805500bd 0xe3c07585c505b1 0x5942b1892f08ee)))))) (q (q (q (q (q (w 0x1d1400581a3033e 0x50c003800500d6 0x13ac4a6840280bf 0x17c0808073007a) (w 0x50c01880550286 0x963c38025002e 0xc6481855f0731 0x25b4422403d8e16)) (q (w 0x54c3a24055800e 0x2dea02fc63d0016 0x154035cb450abe 0x205a02ac005004a) (w 0x27ac2af806d830e 0x20e2b6877080ff 0x16a4040855d030d 0x16a404089db000a))) (q (q (w 0xa4c32683f701a6 0x26602a8025000a 0x2dec0a9855d0d99 0x140a684770b52) (w 0x26402a83fd004a 0xe4278872e819b 0x2dec06685610ab6 0x17041fc823516aa)) (q (w 0xfd40a180d5012e 0x5340a3800700be 0x154012800507fa 0x11dc2d487cb0132) (w 0x15404c83fd029a 0x13202ac025000a 0x8d4026c97d06c6 0x51c23b809989ea)))) (q (q (q (w 0x140a1814d0c9a 0x10bc0a48afe819b 0x1340498235019f 0x154002814309ea) (w 0x15ac30440d7804a 0x35c0408055019a 0x20206bc005004a 0x35c23b8005109a)) (q (w 0x154066806f004a 0x6941924081804a 0x46c0378257034e 0xd34267805900c6) (w 0x35c076809881af 0x20414981450b82 0x5c0028143019a 0x4a2040c055004a))) (q (q (w 0x20433b40998506 0x3760a480928103 0x28e428580cf0125 0x5c002814309ea) (w 0x24e0408055004a 0x24c04085a900fd 0x16a03fc005004a 0x1c0d481ad00c2)) (q (w 0x9403f84770c9a 0x11404c405b800a 0x133402c80d7108a 0x170404980ed08da) (w 0x16c1498145029a 0x50c00b802500aa 0x49a00bc007000a 0xba2012c0950626))))) (q (q (q (q (w 0x6a408381f309e6 0x1c0d581a5062e 0x1560028863002e 0x50c05c894b0781) (w 0x1414988630c9a 0x18c10489ea80b7 0x24083805b04d6 0x218c00b864d00aa)) (q (w 0x41c517405b800a 0x1fe00b800510c6 0x2403f80b914b1 0x14149864d00aa) (w 0x41c012805b0286 0x50c00b829310c6 0x156c0b14009800a 0x5c00481fd1632))) (q (q (w 0x1400381a9000a 0x2402881a88013 0x1c00288630c9a 0x9600381a28013) (w 0x6841f9873d15c9 0x67c0128009000e 0x133404c4025800e 0xeca02ac05108da)) (q (w 0x16e27a81290856 0x16c25e84cb082d 0x13ec2a48b3c80b7 0xd9c34180470532) (w 0x22c2248235009a 0x41c028805500b6 0x940a680170286 0x2400280cb028a)))) (q (q (q (w 0xdd4041829880ff 0x295c03f84f507fa 0x41c028805500b6 0x50c0658145029a) (w 0x140128009002e 0x113405c8b8080ab 0x50c083805100b6 0x2423b8025002e)) (q (w 0x1f3c031803080a3 0x1542b18051004a 0x1ac018c0050012 0x31c3e6405b800a) (w 0x25c02181290ab6 0x3342d480d509d6 0x41c2e08b7b00b6 0x158c23b8031028e))) (q (q (w 0x5c002814300aa 0x2dea018c0250012 0x8d427a83fd1716 0x3740c140438286) (w 0x10c0a2814715fe 0xc40128005009a 0x1c640a640438012 0x11b427480ed028a)) (q (w 0x140a1804308ee 0x9402280250012 0x24540a98318804b 0x94002806a8087) (w 0x158c0a78902809b 0x94018804d00a2 0xc4012803d0012 0x2fc5174009800a)))))))) (q (q (q (q (q (q (q (w 0x240a180170282 0x5c004810d008e 0x64c2e28a78804b 0x18fc0038199033e) (w 0x1c08180390ad6 0x960128009002e 0x2cc48587570281 0x140a184b902c2)) (q (w 0x9400b8009000e 0x242c0b4847e800f 0x1c36b86dd058a 0x1400b8009004a) (w 0x1b3c0328b42800b 0x1e26e87cd1632 0x2600d8b430191 0x38c04b84db167d))) (q (q (w 0x145b7808f0012 0x2b0c1698255005a 0x50c003831f063a 0x2dbc0028008802f) (w 0x5c09280e3000e 0xc7c56182d3005a 0x260038143063a 0x5e1a082510d0d)) (q (w 0x50c02b8ac3059e 0x9600380090302 0x5a016c55f0fcd 0x5e00380090286) (w 0xc61a480e11509 0xf608f80450cd1 0x1cbc3db80af12bd 0xa943cf8101020e)))) (q (q (q (w 0x19a40138a8e809b 0x138433a8617009a 0x127c018803d07c6 0x2dbc0a18a730262) (w 0xb5441d845b004a 0x2b0c12980050316 0x240c08017059e 0x136c5a04031800e)) (q (w 0xc404b80db011e 0x5c1678ac304a6 0x1c00481810286 0x5443784007804a) (w 0x198a003c281000e 0x10243f3400988b6 0x1c59588390abe 0x5e1888686800f))) (q (q (w 0x6c441c876f0059 0x2432a40258dce 0x2bc00385c315f6 0x5c3978b6f0f3e) (w 0xb601287f91012 0xd2a018c5c315f5 0x240430d82ff02de 0x9cc13a403d8576)) (q (w 0x74422a8459007a 0x257c148843309c6 0x213c47e85db0cd6 0x19fc13285eb0bda) (w 0x170c41e83290196 0x943fc80af0f6e 0x2dbc3cf80170e5e 0xf63ae8821000e))))) (q (q (q (q (w 0x1edc00382651371 0x5c3978b6f0f3e 0x139a026c0250ff2 0x1f54330843d06f6) (w 0x2421e40518962 0x943fc80af0026 0x5c3978b6f0f3e 0xbfc17e85d68013)) (q (w 0x14400487891232 0x239c335829103a2 0x17b4427861f0bb6 0xf4026867f0bd6) (w 0x1edc13285c3107a 0x2bc00388210eba 0x2dbc3cf80250ff2 0x10ca004c0170e5e))) (q (q (w 0x42c41d82ed093e 0x1c0bb85c7061e 0x2401287f916de 0x26bc331402d805a) (w 0x213c335802d0e1e 0x1e7c3fc800713ce 0x20f400b872f16de 0x20e200bc0250b86)) (q (w 0x170c41e85990e9e 0xc3c17640258cc6 0x127c259870f02ee 0x20f400b80ef004a) (w 0x265b780090b86 0x5e00484690de1 0x20c2012c8a70e5d 0x5c41c855d0096)))) (q (q (q (w 0x2437885c71076 0xb60188b6f0f3e 0x2dbc3cf807d0049 0x19d42f880090de2) (w 0x1f9c003802d09c6 0x2634380171646 0x1f34003851b1071 0xc3401c40178012)) (q (w 0xb60f78038804b 0x3fc1a883d91021 0xc640687eb081e 0x19ea01ec8f30071) (w 0x164c3e2404b8c76 0xd0c2898090809b 0x23b4252840f0b1a 0x15637a866b0d62))) (q (q (w 0x176c47385e30875 0x129459b405790c2 0x9240e5405b881e 0x290401c407f96de) (w 0x20e43288008103 0x257c01bc32b006d 0x23e07789b68117 0x2462c7878f14a5)) (q (w 0x24e487845b1331 0x134204cc6310a4d 0x103c07f88290c72 0x1bb422d8459015e) (w 0x294a059c18b11f2 0x18d430b85e10116 0x2fe05788f68117 0x1ccc18c851b0e61)))))) (q (q (q (q (q (w 0x2bc3eb40c78e42 0xe00181b48193 0xc605780310f75 0x1892065c2fb1639) (w 0x164400740cd859a 0x3565ac867e819f 0x246206bc5011051 0x1f443d1884305f6)) (q (w 0x37604e861c81b7 0x1b6205cc0b91479 0x17ac30f885d02f2 0x73c06740df90b2) (w 0x18cc30a83330eea 0xa3417b82f508c2 0x1e9413282af086a 0xf542528769105a))) (q (q (w 0x10d2067c0ff0ada 0x206c3cb80e185f6 0x37a067c0ff019e 0x37607f82fb01ba) (w 0x1fb2019c0330315 0x1ea43f5879113e6 0x2e44da40df8f7e 0x3ae352869081cf)) (q (w 0x3b620780ff0871 0xe2081c45b0191 0x210c06ec22501ba 0x1e6431141058fa2) (w 0x215a06dc0ff01b6 0x157c368841d0172 0x243c20e40b98382 0x2bda086c55f0da2)))) (q (q (q (w 0x26da05cc10d0172 0x872086c1c101ce 0x103c22d81ed0d12 0x434541818b09ee) (w 0x2e43f589ef0072 0x2d0429a83ed01fe 0x27c51e40b9870a 0x2da2086c1c100c2)) (q (w 0x243c10f88710422 0x157c086818b14ea 0x43657b81330382 0x1841528a010e71) (w 0x7043f580e70a36 0x7b434487d6821f 0x43c0c5840f08b6 0x88c04c84f70fee))) (q (q (w 0x4342cb87eb0fd2 0x2c0c1df80b9070a 0x119c12088d68173 0x45a086c4fd1412) (w 0x5d422684170856 0x4c41428594821f 0x11c42aa80590b7a 0x1b440ba810f01a6)) (q (w 0x127c25084a3021a 0xbd404e818b07aa 0x1bcc179888f05ee 0x10d415f87b30fb6) (w 0x1e844f4835b0546 0x157c19f80ff0266 0x166287833f019e 0x1b0c067c2451411))))) (q (q (q (q (w 0x27451c8355021e 0x1ab40c587ed08a6 0x146c14686e505e6 0xacc21a850d01c2) (w 0x1fac3c88ad704ca 0x3fc09980590fd2 0xefc1c280b91606 0x3742af877280b3)) (q (w 0x4362e087ec8173 0x16458180b901ba 0x1e8407087728173 0x16405c8b0301fe) (w 0x432087c33f0abe 0x43c3f5879101c2 0x16405c8b0301fe 0x16a43394059877e))) (q (q (w 0x15cc49f40b988a6 0x2e428d80e1854a 0x1ee43d785610072 0x26243b1410d8f76) (w 0x1a144c9410f8c4a 0x18bc35888610b06 0x163407083330c56 0x13dc35f87bd048a)) (q (w 0xe404c806f0b82 0x1eec3dc810d0ac2 0x2822070c0590f5a 0x1bc369410d81fe) (w 0x4661318098822f 0x46e41f85610072 0x1c54069885b16ad 0x243c076411f8b52)))) (q (q (q (w 0x47c092c8170316 0x1a1c11c82b70de6 0x46607f81330232 0x124426d839711b5) (w 0x114448d840b084a 0x27c2f585a906d6 0x3fc0318895024a 0x46606e88410232)) (q (w 0x116c08fc5a90315 0x1b24092c51b08a6 0x43a093c10d048a 0x1bc0e08127054a) (w 0x46c08c85610072 0x1d4a087c0e100b2 0x158401c807b00ea 0x43e02c810f1016))) (q (q (w 0x1bda08cc0dd0ee5 0x43415282b70ae6 0x170408286d5048a 0x3742b0803900de) (w 0x16408780e10232 0x2ad4152859e820b 0x16142d982610ae2 0x18bc35888fd10c2)) (q (w 0x1634529862b0c5a 0x1b1c407824505f6 0x26403785c109ee 0x203440585610072) (w 0x164070810f020a 0x15bc12085d481c3 0x1bc29a86d11412 0xe415f82f705ea))))))) (q (q (q (q (w 0x89c41f89e9086a 0x1ee43b0882505e2 0x1641e9850f0f42 0x146c3d7410581c2) (w 0x43605c87bb0592 0x107c34885f11129 0xaac504410f84ca 0x73417b82f5021e)) (q (w 0x43e07f850f048a 0x3240f686050165 0x99440c818b081e 0x43c08b40b38f46) (w 0x1d943d180db0b5e 0x158401c855b1052 0x1640708105021a 0x62c47c80ec822f))) (q (q (w 0xabc42a80850b52 0xcc28d40ed821a 0x1af4364850d0067 0x43407f80ed019e) (w 0x158401c811700de 0x33e0708059020a 0x1e5428682af0065 0x33c406880b1002)) (q (w 0xa32019c0e100b2 0x170406d40cf959a 0xdac0f140db8f76 0x117c00140ed8b52) (w 0x3f407c843f0026 0x279c0578adb12d2 0x23b4076818b081e 0x15e4315884f0c1e)))) (w 0xf4c28782450666 0x38e7e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,172875276325555833999847699075543440968224966715891729),(2,1761313),(3,128649974784033),(4,128655813328993),(5,79174099320848),(7,767611684168065468537604784168),(8,846849518089030855946956030024),(11,8633621220331608539192),(12,9298167925029865488417),(16,5030609565620882681161019884183687),(17,14161666199),(18,106115422855214),(20,37783396389404198421544986),(21,1040449725651321031),(22,102815948431406),(23,12214255649),(24,5030577385829285130367384519180319),(25,5030609577711653654454680261230623),(27,6368939089060496846576744915148846),(28,1425454),(30,1121523314097201198),(31,9298167906337228292129),(32,869281600038428811),(33,614076294640216609290952581153),(37,1598832848935682120),(38,74961665822243225328615488),(39,71032915162908864891936880),(40,67797768039999964398932169738355474454),(41,1058466873409716429),(42,20771641868173960503573341986724528160),(43,127243907022870158676254742),(44,5030609575897822203174967469932575),(45,309514329630169990502728065046),(46,8080597252170094690443),(47,7084261372219691679777),(53,927847086958968865),(54,1008911880251375649),(63,1058472369222705325),(64,1058470170803527726),(65,8265123232001669980187),(66,14564114486),(67,123707273224246),(68,37783396411920545747304477),(69,71947000835532541952055006751979995158),(70,36574286156377732552253472),(71,5718927560397696532511),(72,4560672553060346798519302003057408087020535839),(73,74962034901257475687391319),(76,9150625516331157872815),(77,1008893188419485729),(79,968374535333167216),(81,67707741789491502785241119),(82,8523413693780991230086),(84,14942272545964605792262),(89,185596095355723900170979238392152324620750110228480031),(90,1135012671697158205),(92,74961924220789191112073274),(93,15436734603),(94,8265006138415519318049),(95,11437373171306787553311),(96,981902930159788167),(98,15436824666),(99,614076294640216583453972627486),(100,27506309415035393471152159),(101,309520072027813163291654938650),(102,9187518980838405824665),(103,557118958925849541338158325786),(104,1121499123901980838),(105,119311441690777),(106,3209985700643714891807),(107,206724829847640),(108,1540281106246066198),(109,5030594712758595036281352250195999),(110,571983611118188938019704406047),(111,6490995069909336106780441988153376),(112,5030609575897305667317656570822687),(115,5030569958189049701855945177112654),(116,1916975),(117,1670871199909281824),(118,1058472921126330575),(122,5755947167477362286647),(129,299610809315886948305078583327),(130,5030609575897305667278623908036639),(135,172866049626288401595387354205337172664913037441097745),(136,4766911016672049768654339180806282),(142,5111558456324874640076766598922266),(143,127008090218582),(145,963884132261617799),(146,571990864525631769989467275296),(151,1117019716349255887),(158,614089292400855664595276783768),(159,123709622419609),(163,864778000343892001),(166,864778000075456545),(168,6509830169),(174,11585046203638290464813),(176,1008911880117420065),(179,113810124881967),(182,824246153520562329),(185,96768768688283),(190,1058469619772547207),(191,292764215704543257),(192,869298093518168209),(195,864777997390716961),(197,1753174),(198,262473513392659557448776220682),(199,86871149756446),(200,194620672491619),(202,11476746374),(203,12013617286),(204,15234842758),(205,194071587733554),(206,14905419600110310195234),(208,11610964102),(209,12147835014),(212,8265006123021014974497),(215,1695903),(216,1917155),(222,1121523313157791913),(228,1035930181158944918),(230,19647258443769187041280026),(233,581900130225687301397571428378),(234,101167351947398),(235,127006882013353),(238,11584848044704326213661),(239,58035302241952130887245872),(242,74961997940199946466934934),(246,2150178081740865013046400839434271),(251,1135036313881763979),(253,1062978719373975691),(255,837765199746654346),(257,9150296712868308394014),(261,138555109785717),(266,1008893737437282400),(268,129206173704365),(271,8265105228602438516848),(274,37782289463144991374442527),(275,614080828111832955135581224991),(277,1445724207648178236),(278,1121523864993980569),(283,37783396371375504717447200),(285,1008923974476628057),(286,105562780344367),(291,2271877479334687806636249575604240),(300,1040432681274564746),(301,1121524412870746278),(308,63145347823020697107979014712485896223),(310,71031845251753689652461707),(312,8670987648569691291822),(315,102816753819818),(316,9298023808193931911324),(318,136903762043084),(320,9664471073),(325,8265109703064537874528),(326,16926990841650492131721238),(327,15705309280),(329,1008911880251703329),(330,37782510941168016761815071),(332,7600923336368410181665),(333,12886401088),(334,9298217483321558556807),(335,11806699912678475268128),(345,36572183006858804033962009),(348,1135036310458982538),(350,128652122570865),(353,7084337948808533295243),(354,1008911879848984609),(355,12013756567),(356,9150449853955188408377),(360,986399382491603098),(363,15436734639),(365,1116993323573264518),(366,37783396411922746716946464),(369,1414190210337841178),(371,1139513522277163178),(376,981886980864598043),(384,1040455771018895529),(385,123617277192009961460531234),(386,76170997591842261526724742),(388,581901642010853752857947226247),(394,1139535512979595432),(396,9150449851754554531870),(406,63145956778113885530151118148204986424),(414,16644882552),(415,16643981391),(417,17614339990117884059277381986131656736),(418,262473514573395310948597170186),(419,1896081971361939544),(423,121510733349021),(424,27506087995559712257204246),(427,15704604806),(428,986403230916870298),(429,102266796113971),(430,3579060206902842753046),(432,129757607059595),(436,118210990121095),(439,1044962121035997319),(441,138554236813446),(443,34231515423619814515075923824446013471),(449,1932094823784398922),(450,15034073184),(451,1040449724912812182),(454,65893319862228857280266271),(456,136355079987368),(458,74961997971732838896312468),(461,8523382168583667310797),(467,14698537099),(472,869293696008708231),(473,123709286916241),(474,262473514573408822846990909450),(477,63140865388219903370051416335550390344),(479,14631419994),(482,130306826485965),(488,10603577374),(490,29319845736435318991872026),(491,16926990841650492131721241),(494,1121498574078992553),(501,3579082724898160951313),(504,1135026966690013277),(515,1058466322848497798),(521,71032730812578761746538634),(522,1013431426891784399),(525,1121530463204868153),(532,1288061931168718877),(534,1058466323519627468),(536,15436169350),(538,36572404390320531703070746),(539,12214460470),(546,119310837670039),(547,842273747646120104),(555,14942407690241203429452),(558,6899906535768945041562),(562,560806112226162714636802317919660936527897),(565,1058449279075868826),(567,7121294495597609738408),(576,98967590625448),(577,1058470171944599757),(579,1117015867454496920),(580,3357703786013250543641),(586,13825916982),(587,130306826453197),(595,1135030266030686301),(596,8670956116774760267930),(603,1040445877025063113),(607,4612231016111217008728),(608,123709890977992),(610,539798076311401317939133284383),(612,8681307118151712408278467210526746),(616,27808651527870649867649046),(617,9150512885651294593079),(618,4612231016111217016920),(630,15704965174),(631,1040428282691272873),(636,1823976541990764550),(637,1884387),(638,3579064710499651502097),(642,203424282624101),(643,98967590600871),(646,36574175444400187866800160),(651,157240296472607),(653,36574175444400737622622240),(654,68462949890891963628448042178331508792),(657,1040455773166428295),(659,9150625516330956480680),(660,124808462721162),(661,1058466322915647623),(663,7674777888649368551563),(665,136355079848104),(670,916151800548384049512738865168),(674,1294366),(678,36574286124867380446691360),(679,96721149830542548432846878),(681,1841990940500246534),(683,1058458625931321514),(684,138554371571884),(690,968376186748395655),(692,126457663193152),(697,8523328108344030650521),(700,15704997946),(702,837770147750158471),(703,106390084321065885076029457),(715,1687726),(721,8043645209524696244251),(722,14497276039),(724,127008090284239),(728,981871590655615111),(732,1121523315238363340),(744,14315123789751604543522),(745,14499591230488700059682),(748,15436529718),(749,3449143),(750,129206643695786),(751,4612122900030191558685),(752,3547451),(754,711654512695975969),(755,5111627781573160871687258135601184),(756,16711024736),(759,12215115830),(760,3547423),(761,129207314800774),(762,3187043),(763,3615971714397513334806),(764,3186983),(765,1058448728715903022),(766,1787984033285242952),(767,14462706746241732370438),(769,2398342468350616248337),(771,292764215570325529),(772,13892722734),(773,8043627195683057156252),(774,113811198623856),(775,3383607),(779,3547447),(780,824246703410593945),(783,3416379),(788,8670816494188309463174),(794,3547457),(795,104878779373510317423648799),(796,14315123814493904920648),(797,1824012830304206920),(799,126453099315302),(800,9262121072),(801,1837523629186318408),(803,10603585566),(805,1044962118284271751),(806,1008911880251637793),(807,3383631),(808,33853944816845430664527916),(809,4611978784842451247129),(811,129665559276916373820473366),(813,15436873824),(814,15705260122),(815,136348703965304),(823,1884294),(824,15033811040),(825,9150593984536695742522),(827,1884366),(828,1425521),(831,1288077325875019807),(832,869256307243982939),(835,1917102),(837,3416435),(838,3449203),(841,837770698043023529),(842,12765709898994048802842),(844,1058460275534569670),(845,623991301299312499258460430386),(846,29621708116834920073412634),(847,37783211944481459865616416),(848,12885426223),(852,37783211921949166198521888),(853,3394610782210772688922),(854,7600923335263932358715),(856,3383667),(857,711652313672458273),(858,71032435610619940699250826),(859,1058448728984494237),(860,11806461178467179749408),(861,1013428126947156118),(876,94905288935630121780789279),(877,1008893188419747873),(878,1008911879848075288),(879,15704719384),(884,8043600154838469697559),(886,9150593986729276547159),(890,12987070831177367224352),(893,86441553801713007995387935),(896,986406530055766216),(899,129207314809039),(902,1418681715068764191),(905,7140032177226189398194071995605024),(906,14631493767),(909,12987052816778589241376),(913,554659403109128004602431799322),(914,5111707020012651614580096152895518),(917,37783211994024354503131168),(923,623992510224929416717212721184),(930,105562378387520),(931,12886327360),(933,113258959781966),(934,1917158),(937,119856029548634),(938,123154564431968),(941,1666395639909113906),(943,1058472918306521134),(945,837770698043064486),(951,1040455773166624921),(952,127005874454574),(954,1396148323836420134),(955,217903744039531901117022855190),(957,37782916774043986778521632),(958,106115086680118),(959,869296444452053104),(960,15436734623),(964,15089702383366206349318),(967,1445703312832987167),(969,36573216069578322816008223),(973,15385107025064159043639),(974,138554371711148),(981,15705358542),(986,15436562490),(992,37782510941170765541007391),(996,14942425704640249831496),(997,15436611648),(1003,27506309415035391927640086),(1004,1010265462141132823407404638240),(1005,26296202859679909463449626),(1009,12281847872),(1010,15436333086),(1015,8043744286519219970071),(1016,136903090692231),(1017,100615985438784),(1018,3579082731498452017181),(1019,1687659),(1023,1121523313090437255),(1026,1040451375120113814),(1027,37781330205429911982964758),(1032,26297162157928485549760538),(1039,1053942378966736919),(1041,16912449615),(1043,16913121404),(1045,986399382491603083),(1047,16913350780),(1058,13825556614),(1059,15435964432),(1061,1884334),(1063,3383583),(1064,13825859743),(1065,1687711),(1067,1117015863091658841),(1068,10551947470165694996502),(1071,2398328957551801262102),(1072,3449209),(1073,1008911880251736097),(1075,159),(1076,10671497262),(1077,10671104033),(1078,3247018815222586794006),(1079,129207314800815),(1081,238046415151126),(1082,8486484160886587252763),(1083,2892063),(1086,3383611),(1089,1058466873409683663),(1093,981870488190722141),(1095,864776897878794299),(1096,1040450275608043655),(1097,1884267),(1098,1288079525166710815),(1102,1044962120431952007),(1103,11437526296992653131814),(1104,15975443353523980795952),(1109,309514328670813196232205615135),(1111,2398346971950310744086),(1112,37783101264017565484982304),(1114,1058470171944542378),(1117,4612208495364367941682),(1118,3514721),(1119,29319845722916825407553568),(1120,13651113082135461191735),(1122,3121473),(1125,3383643),(1126,15033172047),(1127,2842939),(1128,2580767),(1129,37783211917454912755327005),(1130,138547727220860),(1133,1040449725382910154),(1134,129204025663563),(1137,2629943),(1138,1044962121573064870),(1139,3449175),(1141,26599578080272879938953242),(1142,3383639),(1143,7859263322892843270280),(1146,2150178081741049480487137934950431),(1148,9150593984536427307062),(1149,837770147750133895),(1150,3416445),(1151,3514655),(1153,13825720350),(1154,113262583488576),(1155,13825998912),(1158,238046415151130),(1159,1117015867252408409),(1160,15033172015),(1161,1062978718233223343),(1162,9150449851753615007760),(1163,9298217483321558515866),(1164,1414163272303042586),(1165,3416411),(1169,15503999111),(1170,15704768542),(1171,542278793642921171429886263318),(1173,12987016787981636984849),(1176,106393220434204796455190560),(1178,309519165554827392302450991121),(1179,120410886193306),(1181,128657894260832),(1182,106115086909494),(1184,138554371612844),(1185,123159598211216),(1186,1058456974516109446),(1188,3039553),(1189,100617193595030),(1192,16644685944),(1193,3039543),(1194,37783396389387154447810586),(1195,1135043456143368222),(1196,1711471770639171692),(1197,828762947891413043),(1199,1396148323836420118),(1200,1044962122311065646),(1201,129207784546474),(1202,129207784136843),(1207,1135043459364593742),(1208,13892837422),(1209,1058466323049865370),(1210,113647550331341190040584248),(1212,16912449583),(1216,1058469622188785869),(1218,1008925627570028688),(1220,105565264421008),(1223,7600896314770914394139),(1226,837756402579406875),(1227,9150593953747551846433),(1228,136355146301553),(1230,1058466322915647686),(1231,9298140900131283918875),(1233,15235342503),(1236,127007620407462),(1237,2066283061724913590294),(1239,106390084357094681826557981),(1242,9150512885652569923662),(1243,3579064711049474465818),(1244,3209985700644520198175),(1246,1040449725517127830),(1247,12765709902292852490266),(1248,69823841746828046554751146),(1249,29319698112917294823981078),(1250,12987052816778052313120),(1251,11437373169657520209951),(1257,118761685926023),(1258,113813010128967),(1262,102816082649222),(1265,1884207),(1267,10551929453568162258970),(1268,1116998272918880313),(1269,8265069192108837552161),(1271,1687599),(1272,1040455772629491847),(1273,96718677800160054364004384),(1275,105564861620288),(1277,16644915320),(1279,675606471069343827),(1284,2398328957551801262106),(1285,927828395059970182),(1291,981903480452710598),(1295,864777999537807390),(1297,1058470171944280203),(1298,1884299),(1299,14905428604010761609222),(1301,106115355115578),(1302,1040450275608019079),(1303,102816552403098),(1304,1058449279075721355),(1305,113262180835386),(1309,101167351808134),(1310,102266863665302),(1311,1040433780786192519),(1313,1121523315238314134),(1316,71032730754029767500349595),(1317,1040450275608289415),(1318,990912328907784394),(1319,11806479192865622130720),(1321,11806479192865622065184),(1322,846779546498138282),(1326,1058466873409249419),(1327,129758144512139),(1329,9298167939323516395550),(1332,1134992875521056829),(1335,96768768655499),(1336,981870488190181403),(1338,69823362217046124644319377),(1341,1139531116342124698),(1343,828762948495466634),(1348,1135036313881641130),(1350,837770147146227847),(1352,8080601732130087682126),(1353,12952928352),(1355,62266173752288553118916752),(1362,124806650757288),(1364,138546586230896),(1365,1044962121572728967),(1368,12349530247),(1370,1040432681274720431),(1371,1884319),(1372,1040437628540108969),(1374,8375664084311025746090),(1375,7084364972055564959883),(1382,1013393482733314071),(1386,1008893188151312417),(1387,9150512907648506642489),(1390,16644431992),(1391,96722588789153246367678496),(1393,1134992875521319005),(1394,98967590600816),(1396,1135036313881764015),(1398,1135036313881641003),(1399,13651612981694099316791),(1400,15705047104),(1401,1040432681274515591),(1402,10847144909444330348550),(1404,123617129618052973334986786),(1407,1277980),(1409,13825949754),(1410,65288156192370657376477319),(1411,3210102802481504583711),(1414,9262121007),(1416,27506272463000450896314394),(1417,1589818500908843039),(1421,176479401689170),(1422,35062206468091818094813210),(1423,15234982022),(1426,1117019716348625030),(1427,1117019715073728650),(1431,116561924391024),(1434,36573400654127493898756127),(1435,27808651527885493341773846),(1436,8265123235304366096417),(1440,1917134),(1443,1040455773166362759),(1444,1022419930287661190),(1447,1040432681274703918),(1449,138553901154417),(1451,1139539912234213546),(1453,1058466323519627465),(1454,13893001391),(1456,26296313544650700127199258),(1462,842259452384034928),(1463,1581239),(1464,16913318012),(1467,13892640814),(1468,13892722801),(1469,864777999538323489),(1471,111830250545357214578073655),(1474,1425515),(1475,15704752156),(1476,13892673582),(1478,945830146903646297),(1479,1117019716349010086),(1480,15704391759),(1482,10201194520),(1483,13825671192),(1484,1117021365952241871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506467 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4001806f0d7d 0x36c3c582c90ac2 0x1640708033020a 0x91430186fe8007) (w 0xabc48a808701f3 0x99406740db81b6 0x33e2d4808508ee 0x2d8404380f90d79)) (q (w 0x3fc06d80cf0316 0x164082800316f2 0x257a001c03301c2 0x18ac076860f0fde) (w 0x202c12283330cba 0x1bc36340cf8f2a 0xabc2b08039019e 0x1eb4406880b0f2a))) (q (q (w 0x16407080330006 0x211402782c28007 0xe40e0857d14ea 0xbec58e802f13de) (w 0x17044208aa91722 0x202c5bd883f0de6 0x205c3f487b905e2 0x53c0ab818b0266)) (q (w 0x27aa019c003000a 0xc099804f8abe 0xa9419640598066 0x2ad431a86970d4e) (w 0xbec13086910d62 0x25bc3f681ed0b06 0x1fac04c85c109ee 0x15842af87f70072)))) (q (q (q (w 0x140c5840f1466 0xefc02c80330006 0x25bc06587ec819f 0x28cc07f855f0b82) (w 0xbc1df80050316 0xc0198059019e 0x4cc5bc864c8067 0xcc0018157102e)) (q (w 0x1a4031864080b3 0x2de435f40cb96f6 0x5f403a805e819f 0xe404c806f0362) (w 0xcc09980cb0ac2 0x14f202fc00300b2 0x10c2e0895f12a6 0xbc13280050316))) (q (q (w 0x33c2b0803900de 0x17c01780af0196 0x140a9818b0266 0xe02c80330006) (w 0x16a4019c453136d 0x34c1f186988087 0x16a41b580438086 0x156c3e681030316)) (q (w 0x1f8c3c682b30dc6 0x1e9c2d187c30f8a 0x166c3cd4059920a 0x32437d87db0bd6) (w 0x1f34076805f8316 0x1f8c3c682650ab6 0x168c3e1890500b2 0xc14d40598f4e))))) (q (q (q (q (w 0x34e037864c819f 0x6444e38af90cf9 0x1a4417f81ed0c2e 0x16345bf8b1d0ab6) (w 0xe406985c10fa6 0x33c01782650ac2 0x62c207890507a6 0x1f443e78059000a)) (q (w 0x1f1c3e185a30f4e 0x143c09980030e86 0x16603d860c8007 0x1392067c1c11479) (w 0xf6a069c3e50962 0x13e43e483e706be 0xe5c2c481910cf6 0x127c24c849b0816))) (q (q (w 0xf9c32840db8a6a 0x1dec2728423040e 0x34c06d88bf0b6a 0x1ac447e88bd05be) (w 0x3ec07b887d0c9e 0x18ac316863301de 0x99429a8a53039a 0x44416840db85f6)) (q (w 0x15f42cb40e194ba 0x297432083090146 0x4cc0778995098e 0x2bcc37940a38006) (w 0xadc2638a5d1476 0xcc4199888f054a 0x27409b884f0c56 0x15b401c81c1147a)))) (q (q (q (w 0x28e0018b030146 0x8c4537801b0329 0x15b401c81c1147a 0xcfc2af80a30466) (w 0xdc422989748147 0x271c04e818b145a 0x183c43081c312be 0x18ac31786410072)) (q (w 0xccc2638a5d13de 0x2bd207cc13303be 0x1a4430b889f13de 0x19f430081910b12) (w 0x1904006878909f2 0x29ec2638a5d0816 0x3bc07d80f7132a 0x363b085350266))) (q (q (w 0x114c27e80670da1 0x131c52e8641145a 0xe4447818b013a 0x15b421a87db051a) (w 0x1e844f480f9001a 0x143c19f800306b6 0x3658180a30abe 0xadc51d857d0dc9)) (q (w 0x39c0c540a3854a 0x2afa073c7eb08b6 0xa9405187630d26 0x1fa40e080e70a36) (w 0x2a4407040a38fd6 0x1c145168387098e 0x257c0ee81b3013a 0x994307887d0eea)))))) (q (q (q (q (q (w 0x12645c68a9081cf 0x184434585890816 0x17d42fc8191001e 0xbd435685d1098e) (w 0xccc35c823f0486 0x62c22980e70c56 0x2b5c132850d0a36 0x27bc01c80a30f22)) (q (w 0x1fa43f087490fd6 0xc29a850f001a 0xe2006c5cb1606 0x341c2400f8132) (w 0xe9c03d865e801b 0x23e1f1808e8147 0x236c229847b0952 0x4f4073c5a906d6))) (q (q (w 0x28c33c40f7874a 0x28e0068003107e 0x3e61d385290131 0x14aa07dc5610f71) (w 0xe943208937011e 0x62c22d8561074e 0x3e401c80a301ee 0xe44888003001a)) (q (w 0x23e001800d01f2 0x15a051c0af100d 0x15841134057815e 0x101c03d8039020b) (w 0x1ec203410d874a 0x158408bc0390223 0x34047810c8233 0x23e483800d8006)))) (q (q (q (w 0x39a086c00d0535 0x275447540e7874a 0x2bc49380ef1386 0x134073818b08b6) (w 0x1f44099810d0f1a 0x23c1d2800d0f8a 0x157c08e400d8006 0x13657f80f10266)) (q (w 0x1fb456f88c50b69 0x2d402687e912de 0xc24f84bd0976 0x2640be8b1e809b) (w 0x2c0c026849b0b2e 0x136001800d0a6a 0x342cb817d1089 0x136001804d0756))) (q (q (w 0x2d407884350929 0xc25e84bb15fe 0x3c421a8436811f 0x208a05acaff016a) (w 0xdc41b940e7900e 0x39c04e8acd0d76 0x2d40438a5d055e 0x16ca086c003001a)) (q (w 0xbec47e808d0ae2 0x37c4b787ed0c5a 0x170408687e90f22 0x25440068b03011e) (w 0x1704006408d809a 0x2bc15780e6811f 0x1fb205ac0b5010e 0x2d43c88ad70146))))) (q (q (q (q (w 0x2340c58b03011e 0x136006804d12a2 0x2362608415096d 0x220c01181e50e0d) (w 0x23420381c506de 0x1ec01c8105074a 0x3402683a5080e 0x136483800d8006)) (q (w 0xe9c3a2807b0e8d 0x36001800d009a 0x4cc4f581571199 0xfec1f0404d801a) (w 0x9c477408d86ca 0x220c2038a4d0046 0x1341d2808d069e 0xa4c00281430006))) (q (q (w 0x4cc006864d10c6 0x2c1432580e48047 0x25c1ca8373004e 0x4fc27a84010766) (w 0xa62013c4bd14ba 0x1ac2e08027172a 0x52457f814f0286 0x3400289810266)) (q (w 0x32a011c0230006 0xe94203807b0cf2 0xc00681330046 0x462011c907001b) (w 0x1f3c0118027874a 0x1c02006c00d0006 0x8e084849900ba 0x1f62026c00d1681)))) (q (q (q (w 0x34c4e2864308c6 0x6c404c868680d7 0x23e3c78330811b 0x5e40a845b002d) (w 0xabc00b855b0c81 0x1a1c0c589f113f6 0x6c404684ed025e 0xc02683a7001a)) (q (w 0x1704001c00d15e2 0x236006808c802f 0x25e046800d09d9 0x266204cc00d0af1) (w 0x20ba051c9e9055e 0x2bc04c80a3100e 0x6c4097818b012e 0x3400b804d011a))) (q (q (w 0x5c0068af0802f 0x23f4315851c802f 0x1844307858d05f6 0x26642bc895f105e) (w 0x4cc0518b410196 0xbc002818b015e 0xc00b85c1011a 0xe0068af1001a)) (q (w 0x282447f82330991 0xc3da4017912a 0x2362b2866e809b 0x116c3eb809d11f5) (w 0x236337808d0316 0x99407f82af002d 0x2342ec80c51096 0xcf432d80c51096))))))) (q (q (q (q (q (q (w 0x10c200bc003009a 0x19dc1d3884b00f6 0x1b6200bc003002e 0x21f446588fd04d2) (w 0x13617d862b0c5a 0x23606282fb0529 0x2dc204bc2d70071 0x26600b80030b82)) (q (w 0x10c2051c22b065d 0xabc2ec817d00ea 0x1d344258677067a 0x3fc07884b4816b) (w 0x19442fe82e30cce 0x21842cf85710702 0x18bc28183bd10fa 0x1aa405184210c56))) (q (q (w 0x224c05a8237149e 0xcf42c687b505f6 0xc00b84dd0132 0x2664868690802f) (w 0xee01d82b10319 0x1394271837f0775 0xb9401d89be8147 0x185c2f088cb0eea)) (q (w 0xbfc17e86750cd6 0xee252826512aa 0x5e00b80030f95 0x1c1a019c0330b49) (w 0xe205ac71b07c6 0x3bc49340d380ce 0x211c41940df826e 0x1a432040e582a6)))) (q (q (q (w 0x3942ae80bb16f6 0x5c00181330cee 0x123c46e85b6802f 0xc00b87ca8177) (w 0xb8200bc5bf0007 0x90c19940e592b6 0x71455540e78556 0x127c1a785e681e3)) (q (w 0x2654571811c821b 0x187c2d580e48233 0x3bc52581390bd6 0x8c0708641013e) (w 0x14d4099810d0232 0x146442082fb0a5a 0xeac4b289168047 0x8e011852306e6))) (q (q (w 0x16b4427858b08c9 0x148404e82970276 0xd3c23c83671486 0x20ac1bc8535093e) (w 0x8b4379811914ba 0x209442086410756 0xc07885350266 0x3bc070898e813f)) (q (w 0x176084805c81c3 0xaa072c55b0eb9 0xae226844f0822 0x37a052c1990149) (w 0x225437040df90ee 0x62c2d4847d0dd2 0x13b2050c0af0142 0x102c008410996de))))) (q (q (q (q (w 0xb444b9864906f2 0x2b407787890dfe 0x23b409d81390852 0x2d433a866b0be2) (w 0xf4c2878109074a 0x23e43d1873b0316 0x289a008c4dd16de 0xdec00983b90c76)) (q (w 0x10f427384e3081a 0x24c009c86d01ae 0x13740c580090ace 0x3bc2058972815b) (w 0x8a427b82e50b12 0x35e088803904e2 0x2fc0e880ad074a 0x21842ed88e70cd6))) (q (q (w 0x17b4427861f0d16 0x143c33f89b90bd6 0x44132818b015e 0x2b65b7877c8023) (w 0x44084c5c9051d 0x176c06b80be821b 0x17ac2f6861f0d16 0x4341d282650cfe)) (q (w 0x460c58011015a 0xe9405a845b01bd 0x2bc2bc8a2b016b 0x1eec0c58b6f0f16) (w 0x35e5cc80118022 0x19c206fc5dd0859 0x37c0ca807b01da 0xd641f180ef136e)))) (q (q (q (w 0x35c1d28b5b133a 0x16a4229836b074e 0x2dbc24a40118022 0x2fc0e8801281af) (w 0x21842ed88e70cd6 0x19fc4d585ed109e 0x24aa009c265015e 0x143c00940bf917a)) (q (w 0x254206fc01113de 0x4406b80df08b6 0x1ddc27340df8316 0x1e2c3398b13015e) (w 0x2dbc26e80df0f52 0xe1206fc18b0022 0x4406f810d8b92 0x1e241bc864281bf))) (q (q (w 0x1d243f0813301c2 0x15dc1a385ec8223 0x46609987230272 0x127c25884af0222) (w 0x2d043f487ed09aa 0x254406f85c30416 0x4424a80ab09ba 0x6440cd411196de)) (q (w 0x1902035c67d00d6 0x13f401a86d100ce 0x210403587890aa6 0x4442af8761104a) (w 0x1fdc28780a70156 0x27bc01c85c30416 0x25445b7849504ca 0xda43a540358022)))))) (q (q (q (q (q (w 0x26ac08c84d301c2 0x29743f489510266 0x135457f849f1682 0x82c3f487ed0112) (w 0x125413280df0b86 0x4426e895116de 0x5742d94089806a 0x2be430f88fd05fe)) (q (w 0x1ac09d89ab0bd6 0x157c3b088251082 0x143c4a880350112 0x9942e1820b0fee) (w 0xd60088b6f092a 0xac422834d00b9 0x2dc3a5405d945a 0x177c57f805d0082))) (q (q (w 0x170c09987ed136a 0x114c5b7849504ca 0x10405b864080d7 0x215c2ef8aff00ba) (w 0x114c035855f1082 0x170c26e8265006a 0x4424a813301be 0x4340088b0316de)) (q (w 0x15449e40118022 0x13b447c87950a6a 0x13745b7873b0f46 0x202c081883e806b) (w 0x1bb422d80b280ab 0x1542ad85610026 0x13745b7818b006a 0x10c379401387a6)))) (q (q (q (w 0x16a4178883f0566 0xd609781b106d6 0x162436380bf0d1d 0x26f4037840b03da) (w 0xe42d4845307a6 0x2dc05240438ac2 0x236c037898480ab 0x1634406405d8b52)) (q (w 0x1a2c42c8585101e 0xa4430a861111fe 0x2ae41c888e50366 0x154243805d0a7e) (w 0x170c03a8043013a 0x14d401a85610072 0x21427b81b104ca 0x2dbc00985a9025e))) (q (q (w 0x4e26e80110a1e 0xd62e184bf0f79 0x1eec3d680b90f72 0x4e26e80110026) (w 0xf543f484d50fd9 0x3fc4a885c307e2 0x10e0088013077e 0x3d2018c45b0061)) (q (w 0x11344e9874b0082 0x1fac3f680290816 0x62c2e183f107aa 0x99402184530062) (w 0xefc06b813301fe 0x4c58180110026 0xe42b08a930027 0x4bc132805e8063))))) (q (q (q (q (w 0x6c42bc89fb01fe 0x172440040418cba 0xedc210804a8087 0x2cdc1be84ff0322) (w 0x32440881ed06a2 0x2bc02180ff081e 0x26f2021c26507a6 0xacc20586eb0516)) (q (w 0x2004041881903da 0x4bc03a84f701da 0x143c13280430316 0x14d4018822307a6) (w 0x4400980ad0082 0x432008c0131456 0x14a008c0110026 0xd641e380ef0066))) (q (q (w 0xf8c4a189a9165e 0x6642958069003a 0x15841d28271102e 0x4e1d380390d0e) (w 0x21ca008c5c70021 0x139c07f86750dd2 0x1a4140401d936e 0x17242b088170c82)) (q (w 0xc601c8011074e 0x2cd42e48681102d 0x15843dc883f1016 0x62c5b7802f0062) (w 0x171c01c8011000a 0xce03782808063 0xc4008886f051e 0x14e42fb40418b92)))) (q (q (q (w 0x1c04986370922 0xa3c4fd80ff081e 0x140c580af0cba 0x10e5b7802f04ca) (w 0x195a019c0331001 0x2dfc255868f08ae 0x265c140803f166a 0x2bc09985c300de)) (q (w 0x14d420781ed09fe 0x62c1e982230086 0x2dbc0178265000a 0x103c0f681910cf6) (w 0x140c5850f0066 0xbc132822307a6 0xce021853516de 0x2e43dc80350f5d))) (q (q (w 0x4401987bb0f5a 0x17242e380410062 0x2112019c9ef0063 0xe14140806700c2) (w 0xcc01c80310022 0x1c49d40118b92 0x1c40a4031970a 0x260048814800f)) (q (w 0x18fa019c0110e99 0x21d433b83a700f6 0x16433b40358022 0xd600880350aba) (w 0xe9427d826503a5 0x2dbc00885d90cee 0x13544ff8028807f 0x15741328837094a)))))))) (q (q (q (q (q (q (q (w 0xcf432d809d0b86 0xa65b785d90b8e 0x6342e980010bfd 0x24641728291040a) (w 0xac4154861f0bb6 0x4dc14685eb0bda 0x157440e87590052 0x176413282230a6a)) (q (w 0x62e3833d16de 0x102c28a803b1261 0x129404c85870b0a 0x99429a88411552) (w 0x88c2e1809d104a 0x171c19e8833018a 0x2bb2014cb6f0bb2 0x17ac30f82e50b86))) (q (q (w 0x1fc0008029026e 0x99427d80c50cb6 0xd401f8b6f0bb2 0x4442580110066) (w 0x19dc037884a8003 0x196c00080110502 0x172400887b50022 0x1ef42bf87b88003)) (q (w 0xdca008c7ad0d7e 0xa61d385c300f2 0x2603e8b850011 0x449280270e61) (w 0x9c0148008804f 0x116c08f872c8013 0x298c26a855d08a6 0x170c39987310e6a)))) (q (q (q (w 0x2400087290b8e 0x9e03c86408013 0x22014c56100e6 0x44814009835e) (w 0xce42880388003 0x600488530001 0x1902004c4630145 0x1c415c403593e2)) (q (w 0xfe12880388077 0xe2020c1991649 0x7c401c4043836e 0x14e0fc80388097) (w 0xe202ac1c30071 0x1dc01c405d913a 0x19e118803880bf 0xe2035c22303fd))) (q (q (w 0x1c401c406f8382 0x1d6117803880e3 0xe203bc24f0071 0x88c524407b8496) (w 0x1fe489803880fb 0xe2042c2230391 0x13bc01c40898762 0x2660b980388127)) (q (w 0xe2051c4130071 0x11bc01c40a794fe 0x2ce55e8038815b 0xe2030c0610071) (w 0x288c01c40b78a4e 0x2fe5a380388173 0x14ba06bc46b0071 0x15cc01c40df8446))))) (q (q (q (q (w 0x3d65ae803881c3 0xe2081cae90071 0x2b7401c410d9382 0x4664ee80388223) (w 0xe208dc223053d 0x27dc01c411d8d6a 0x49e55c8038823f 0xe2094c1fb0071)) (q (w 0x9b401c412b82fa 0x3360668038825b 0xe2018c2230061 0x16401c40cf819e) (w 0x4c61ee803880b3 0xe2009c2230025 0xd401c4133952e 0x3e607c8038806b))) (q (q (w 0x62a01cc03b0071 0x255c4604005800a 0x62e480008077 0x4d600080030fc9) (w 0x19da09bc6770f02 0x16fc09b413d92e2 0x3bc1d282d0827f 0x1b6448c8363018a)) (q (w 0x27423e887d089e 0x201c0c586ef0c56 0x26e417d8653149e 0x4fc09b869b106e) (w 0x19dc00087cb04ca 0x7ac45a41418fca 0x210417d88ab071a 0x13ec09f81410aba)))) (q (q (q (w 0x1f2c32d87b504ca 0x5063f286770002 0x12940a2c8b10399 0xbec2ae80c510ea) (w 0x101a062c0010f96 0x2d4a0a7c3a5053a 0x5040a784c5018a 0x196c3e586770fca)) (q (w 0x1ed427d813f0002 0x1f92062c9e3027a 0x432d87cb02ae 0x21a435f40c5818a) (w 0x43d787a702d6 0x171455b80c4827b 0x17c1b940c5826e 0x4fe07e83b4826f))) (q (q (w 0x1f0a0a0c2ad07ad 0x1b6202dc7c500b6 0x16a0a9c6fb11a2 0x271a02dc721015e) (w 0x31a0aac32f11c6 0x566399872908b6 0x1ca20adc18b12e2 0x16a42298971018e)) (q (w 0x314006815a818f 0xa2406380010512 0x31e00080c5001a 0x3140adc00d1205) (w 0x17c020415d8002 0x1c4020415f80e2 0x31c0af815c82c7 0x40ad40c7818a)))))) (q (q (q (q (q (w 0x3140af80c501da 0x2ddc2f9415b818e 0xec4a489f282bb 0x57439385c10e6a) (w 0x1c8448187330316 0x4062800d0e3e 0xca01dc15b018e 0xee01d80c792e2)) (q (w 0x4062800d0a89 0x57e435838482b7 0xee01d815b12e2 0x56c01d85c10071) (w 0x27bc0398b268077 0x4062800d0c8e 0x21ac488400d8076 0x1ce1d289368077))) (q (q (w 0x31423e85a90709 0x20c0a086eb001a 0x1ebc13280010f8a 0x158401389ee8107) (w 0x5062df800c804f 0x3140a0892306e5 0x59617d82de82b7 0x56a09bc1371205)) (q (w 0x56e0a0855914be 0x259403e80bf0329 0xe844b18483122e 0x1f60a080c502b6) (w 0x2e5c05fc8910331 0xcc48189070ca6 0x409488271606 0x16e40a0855900fa)))) (q (q (q (w 0x27bc062800d04fa 0x56e062800d0b72 0xe9c1d2806b0a8d 0x5045bb837280d7) (w 0x157c3f0416b8252 0x5540478037104a 0x99429a81570e1a 0x2c0c483813705f6)) (q (w 0x4a40b58385104e 0xde0c581410002 0xdc035c06b13dd 0x5042ac815b006f) (w 0x4dc1d08116826f 0x2e5c23e80be822f 0x2c0c48389030ca6 0x340008033104e))) (q (q (w 0x45c01b8141018a 0x1a7201bc07d0252 0x2c0c483826505f6 0x102c24d80ef104e) (w 0x250424b83cd0736 0x3140008037078a 0xe8403e84f70282 0x1ae0358037826e)) (q (w 0xf144a0839b13dd 0x504062803700d6 0xc0c1984037826e 0x11541f7857b0c86) (w 0x39c1a184e508b2 0x21ac05e406b894a 0x232c31a866b00d6 0x1294207848b0cca))))) (q (q (q (q (w 0x1ee43d787bd0f5a 0x439f87b10f4e 0x504062850f0a6a 0x16e02d87d280fb) (w 0x1cd4407899f1621 0x1c9c38b806a817f 0x141433f87290e62 0x23fc45e868d0c56)) (q (w 0xb7c311862110fa 0x402d80bf05f6 0x504062850f0a6a 0x25c40c5807d04ca) (w 0xf4c0a08a8903d6 0x23d4407406b806e 0x22c404740bf8e6a 0x196433a809100a2))) (q (q (w 0x55404582a701cf 0x200c39387510fde 0x994144818b1016 0x22c4075411785f6) (w 0x54c2528aef0e62 0x9940c58535022e 0x54c40040eb85f6 0x16c05f80eb0e52)) (q (w 0x13dc132818b0a6a 0x4035897101d7 0x62c1cb807d0282 0xb7a035c03707a6) (w 0x298c17d848b119e 0x99458880ff0e42 0x298c1c14137881e 0x13dc57781ed0d1e)))) (q (q (q (w 0x103c09b81eb0a86 0x99429a8b390032 0xe5c03e806b12e2 0xf4c01b81410002) (w 0x2c4c27240198316 0x134407e834507de 0x1c7a035c3d3015e 0x116422a806b12e2)) (q (w 0xf4c28785350686 0x12943dc87b10e7e 0x103c0a087bd0f5e 0x3142dc818b0f5a) (w 0x4f405e406b801a 0x403e806b017b 0x3142dc818b07a6 0x17840b2406b801a))) (q (q (w 0x2bbc0f686910e42 0x2fc0758b39081e 0x7ac035826512e2 0x642a0854709ee) (w 0x14d400085b90316 0x156401b80c5001a 0x51200cc3d30282 0xfc41bb838d01fe)) (q (w 0xe1441389071206 0x5045818001077e 0x6401b806b8066 0x55c435890280fb) (w 0x6403e8385120e 0x28409d40198002 0x19d42f889710e3e 0x31414487af0022))))))) (q (q (q (q (q (q (w 0x1c943944011801a 0xf8c00e407d8002 0x236c041845308fa 0x3406282890b52) (w 0x203c08b8800803b 0x210408786d48107 0x20c0a98769105a 0x1f400e818b00b6)) (q (w 0x166406285350002 0x44132839d001a 0x50401b80190c12 0x25c4326401992e2) (w 0x6600086090032 0x240a050c001120d 0x57c050838502ae 0xdc00c806b01d7))) (q (q (w 0x202c11287308033 0x3ec2b087cf1082 0xa601481410002 0x4036c56100d9) (w 0x27bc014c0290076 0x6601b80190077 0xde1d38b770341 0x7403e40fd8032)) (q (w 0x47c304839d003b 0x50400680c50b72 0x43e00087a701fa 0x43c0c5897100b5) (w 0x3f40a080010f4e 0x504304801080b7 0xf7c00e401181fa 0x16e434c89710c12)))) (q (q (q (w 0x50400680c506d6 0x18e200ec01101fa 0x2bc2fa84d108b2 0x103c0c880ff0192) (w 0x20b440780bf0e6a 0x54c04140bf84ca 0x1c92041c18b04ca 0x143c05f80830c12)) (q (w 0x4429a805b0316 0x50407e801d07a6 0x1ca205fc001018a 0x14d405f881b0106) (w 0x4402d80fd0282 0x1a82008c971003a 0x4c014401d8002 0x191a009c0c50022))) (q (q (w 0xa41d38013004e 0x146420d40118022 0x274099858b100e 0x152c01588bb00c2) (w 0x4a427b82190aae 0x22440d080b90756 0x240c3298b9708fa 0xbec132804b0066)) (q (w 0x2c0c41389ef120e 0x340a080190022 0x39a009c001018a 0x157c3f087490116) (w 0xbec0aa82a7015e 0x1f241f5402784ca 0x36c0ce835d048e 0x9c3b088250fd2))))) (q (q (q (q (w 0x2bc0aa82a70556 0x9e17d82650a6a 0x80401380331205 0xe1441380130316) (w 0x442878b03120e 0x406281410032 0x1aa009c01113de 0x4600880130076)) (q (w 0x744b88b770351 0x4e1d380110002 0x55c32380790341 0x4401b8013074e) (w 0x6401b89110032 0x240a00cc0a10027 0xe144f781570072 0x4c00881410032))) (q (q (w 0x25c4304864c8027 0x7600880198002 0x72013c0010179 0x42009c0130052) (w 0x342e2801301d6 0x462e28002801b 0x4e000800312ad 0x7639a82fb0a9d)) (q (w 0x2052014c00d0e99 0x1b7a015c55b0a1a 0x1dbc4b8892502fe 0x2492019c1b11682) (w 0x2d044b88001002e 0x14439b4017801a 0x24432c8675011e 0x156c41088150116)))) (q (q (q (w 0xbec0aa82a701ca 0xe9c01a403784ca 0xd42e28036806b 0x62c40f81530cba) (w 0xa2449280030066 0x20bc5a080290362 0x2bc42bc8265002e 0x2d044b88001001a)) (q (w 0x4438f4017801a 0x61a013c001004e 0x1c2ad881712e2 0x4449240079682) (w 0x2d044b88001000e 0x34074800d002e 0x3623e85a8800f 0x80a00bc9710269))) (q (q (w 0x1ca409282a501c2 0x1c7439887330e42 0x5c0008003000e 0xa600385ee802f) (w 0x2dc200bc971002d 0x1f943da87cb011a 0x16fc27d814f0002 0xce4b8865b002e)) (q (w 0x1d3201ac5bf002d 0x24d400540338066 0x1643a988d50eaa 0x13b2005cb890c12) (w 0x134529403782ba 0x1e9417d84a51162 0x1c7401b8795006a 0x1e343c587a10f2e)))))) (q (q (q (q (q (w 0x28f201bc0070002 0x1afc122885f013a 0x29201cc7b90e3e 0x2c03e403b8fe2) (w 0xa9401c803b060a 0x1fc43048b891476 0xcc01b806f0ee2 0x28ea005c035002e)) (q (w 0x6c428f8b890b4e 0xdc3f8806f0016 0x644b880170066 0x25c409a85c50017) (w 0x4008871c802f 0x1c2f780070016 0x742078b1a8023 0x1c7c30484f70e4e))) (q (q (w 0xc00780f90026 0x62c2e087710002 0x5c008800b01da 0x664b8800b0b8a) (w 0x4400ec1b1001d 0x2c2e28019002e 0xa9445086908023 0x287c27b80e10b06)) (q (w 0x3c009840f0d66 0x57439387350c12 0x25c401385c50006 0x1400580010b82) (w 0x1c008802f0ee2 0x171400e4005802e 0x1c008802f0016 0x278c002c005002e)))) (q (q (q (w 0x3e10a82c48017 0x1cc4008c5610009 0x1e82009c0010006 0x1200bc0070022) (w 0x414d401981f6 0x59c002401d802e 0x4c0058a3f0026 0x4e2df800b802e)) (q (w 0x1fc400283a71619 0x202a013c00b002e 0x4440b88410f82 0x740138013000a) (w 0x171400286470032 0xe9c32040118016 0x143f881668027 0x160058011002e))) (q (q (w 0x1400080031205 0x1252005c5bf0007 0x15a2008c005000e 0x4400280010ebe) (w 0x213c28b80ce802f 0x240c17d8adf0c56 0x6600286771606 0x1fa40008023013d)) (q (w 0xeac096401d800a 0x33416687ff1476 0xefc00c801d043e 0x240c1c2867701ba) (w 0x4c400b88271606 0x1400080030022 0x2d0400289ef0016 0x14429400b800a))))) (q (q (q (q (w 0x1433b400b8016 0x1c402f82da8023 0x1bc5468162802f 0x171400180290022) (w 0x2e00289ef0016 0xc00b800513dd 0xe0058007005e 0xc02781870bd1)) (q (w 0x1714000800b000a 0x75430c40058006 0x5a40074011859a 0x19400886dd0fe6) (w 0x964042400f8286 0x40416680b1014e 0x3c0b082c502da 0x1714003802f0002))) (q (q (w 0x60058003000a 0x41d284fb0101 0x52c0c740038cee 0xc2c00040058bca) (w 0x2e1898000800f 0x2007c1f50001 0x14c000401183fa 0x660898000802f)) (q (w 0x200ec10b0001 0xc3c0004023820e 0xa61758000804f 0x2017c2ef0001) (w 0xb400040338636 0xd618b8000805b 0x201bca310001 0x28c000403980fe)))) (q (q (q (w 0x12e13b80008077 0x2026c4470001 0x2b4000404f88ba 0x14e059800080a3) (w 0x202ccb490001 0x35c000405b94aa 0x1862fd800080bf 0x2032cb6d0001)) (q (w 0xc540004025804a 0x1c6068800080d7 0x203cca2f0001 0xb9c000407d8102) (w 0x206305800080ff 0x2041c1030001 0x48c000408584b6 0x23608680008117))) (q (q (w 0x2047c1190001 0x18a40004091823a 0x28635b8000813f 0x1d32000c1f70001) (w 0x10c03840038006 0x171c32640438596 0x2964b2803a8147 0x5c00d804b01c5)) (q (w 0x45400d80588097 0x25c512803a814f 0x68a001c00309f6 0x25c3d5403b8046) (w 0xb0403840038006 0x10c01680750902 0x1e941838330805b 0x1d63c680870dfe))))))))) (q (q (q (q (q (q (w 0x532043c989064d 0x14c55280e300ee 0x50c0058121006a 0x1dc03d804c812f) (w 0x2d045bb808e809b 0xd4005850680f7 0xd600b807a8017 0xcdc028407980f2)) (q (w 0x19ac4d74051824e 0x213c3e987030f8a 0xb7203dc67f0f26 0x1bfc47c87970966) (w 0x1aa2047c7a30f4a 0x1cd44ab86f9095a 0x2b639083190e4e 0x243a058c2af01a9))) (q (q (w 0x17b457880570056 0xae0c584ed13ce 0x20bc32e891b0d29 0x13b402bc9e70bd6) (w 0x562059caff124a 0x27ec2e185c10056 0x66403e402b8316 0x16a03ec3a50032)) (q (w 0x8c0d183730066 0xc5c480408173 0x2ddc0228372817b 0x2f65bb80bc808b) (w 0x1e400c80410005 0x1fc0eb825e817f 0x34c03c80990b86 0x2fc0018035003e)))) (q (q (q (w 0x1740eb853280ff 0x6e00d8055070e 0x85c04380070111 0x19ac389838480bb) (w 0x17244818139109e 0x62c02e805b1312 0x34c00f807f0036 0xc00e8099017e)) (q (w 0x2f401a807901de 0x24c03b8a0a8037 0x294035808080bb 0x2f402e80b90036) (w 0x1ae0018079006a 0x1e01280071549 0x18ac03a86b9120d 0x4441198139109e))) (q (q (w 0x11dc061407580ce 0xd4c20b8a1708a2 0x45410b83610ab2 0x172c03a89a30132) (w 0x17400380ad01de 0x2e405e80a50006 0x6c1798079006a 0x1ec047407780d6)) (q (w 0x1d60c580750222 0x44424a80b1120d 0x1dc03a81b30316 0x3bc1798007015a) (w 0x17405c801b014a 0xc03c8035017a 0xd405c808100d6 0x16a035c0790036))))) (q (q (q (q (w 0x1d62e180331312 0x12544818793120d 0x1d6a03bc2f3004e 0x17ac1df820b0d16) (w 0xa413089030272 0x1c540c5807500ee 0x34c2d880990222 0x3bc05e801b00d6)) (q (w 0xd5a035c03500f2 0xaa03ac02316ee 0x3bc03581b1025e 0x1d4059800300f2) (w 0x3bc001812f0316 0x6c03581b100f2 0xc01180408037 0x1ac00d8b408057))) (q (q (w 0x1ae30481468037 0x1f405c808100a2 0x422028c00316ee 0x1440158aff000a) (w 0x1e400d803516ee 0x14015806a800b 0x1600d807916ee 0x1b6c02c80150095)) (q (w 0xfc13d85c915aa 0x14c00383410052 0x49c0128083154a 0x1e0a180030b86) (w 0x544c4809700b5 0x29404c8091014e 0x1c00e80230172 0x2bfc0a48906802b)))) (q (q (q (w 0x1c00a8147031e 0x1400d803500f2 0x2d3a002c0051682 0x1bc05b8b8f0602) (w 0x50c4578902800f 0x172c4a0879d09ea 0x111402480390b76 0x75c558809d032e)) (q (w 0x85c55280531296 0x8cc3b8802f05e6 0x2dbc033804d1312 0x6c400b808d01ea) (w 0xc002806f000e 0x19345048902802b 0x282c150812b054a 0x3d400a80ef058e))) (q (q (w 0x19c0468233009a 0x1dc45b781b1002e 0xc002800700de 0x1e0798056800b) (w 0x56402876f0185 0x13b432e8007170d 0x16fc0224007924a 0xc9a00bc079000a)) (q (w 0x6402d81a10b8e 0x19200dc5bf003a 0x1e400b8023057a 0x54003818a8047) (w 0x5c0d8801b0046 0xd400180050b7e 0x640d1400780f2 0x54059818a8033)))))) (q (q (q (q (q (w 0xec00c80170362 0xc00285bf000e 0x6a003c07901de 0x85c04c40158032) (w 0x20c02d805d154a 0x1e400380030b7e 0x1c5a08005006a 0x232c47e80ba802f)) (q (w 0x22c4198862b0c5a 0xe143fa83070fd2 0x241c48183bf104e 0x171457f84a701de) (w 0xec5a085bf0b8e 0x1e40038015002e 0x16a003c035000a 0x171c12f8989042e))) (q (q (w 0x19c069801f007a 0x1714051401580aa 0x218a00bc0050c12 0x1c2e380b90b8a) (w 0xc0028035002a 0x6400b8b408033 0xd400a800700f2 0x9e2003c003000a)) (q (w 0x2dbc030805f009e 0x6c40428960802b 0x16fc0218067002a 0xc002806f005a) (w 0x28241e84015800e 0x5c2e28292802f 0xb34152877116de 0x3bc01680670466)))) (q (q (q (w 0x1bc0028071002a 0xe0638003000e 0x2437a400593c6 0x19ac2f588fd094a) (w 0x15840014007909e 0x27bc00140098f42 0x170c3508002802b 0x540828002802f)) (q (w 0x5e00b85450b7e 0x8f200cc9790005 0x1bcc34c860707ee 0xc1b5800d0b72) (w 0x1a408d400d8f9e 0x1cc0cc801d14d2 0x139200dc3a7029e 0x1154268848b027e))) (q (q (w 0x2c1c1be85e9094a 0x6c405840f01b2 0x246c473862b0cd6 0x19fc2f585ed109e) (w 0x89c006818b015e 0x14d42b088250f9e 0x3a400c83d30006 0x1400b80150006)) (q (w 0x67405580a8801b 0x4ec09c82b10552 0x1a7c003854d041a 0x3dc40584a50e56) (w 0x3b42d4881708a6 0x20fc3b088250a6a 0x20fc05a8a928037 0x1c549401d8b8e))))) (q (q (q (q (w 0x2bc33f801d1016 0x20fc554801b0316 0x14d42e38561104a 0xc07480190006) (w 0x1400b8015001a 0x3c2002c0090a8a 0x1e1b981c5010a 0x1772004c2cb0379)) (q (w 0x16e400380df008e 0x542df800306d6 0xe9c4a24007800a 0x3c244880b074a) (w 0xb3457286f30476 0x1fec2e287f10582 0x29c4005809e801b 0x3403886ab01de))) (q (q (w 0x202c25287fb081e 0x171440b87f10026 0x3a400385bf1082 0x240018561002a) (w 0x1e00189e3000a 0x18c06f8b571309 0x3dc06080410022 0xdac2d488170b96)) (q (w 0x1c00a8b6f01da 0x278c00280e90ac2 0xcc04f40098006 0x172c1a1888b00ca) (w 0x1d845b78817121e 0x2562005c80b0ff6 0x1ac4032809f0d4e 0x234c2a585830e22)))) (q (q (q (w 0x2104554854709ee 0x17041d480110002 0x202c207800b0c82 0x2404587fb0026) (w 0x2dbc07487cf107e 0x1c002801507a6 0xc2b085670ad6 0x1b400140018a8a)) (q (w 0x158404d40058002 0x2540108372800f 0x6043bf8ae50682 0xdc0a882810de6) (w 0x158401888170142 0x170c2e38007004e 0x50c001800516de 0x158406540058002))) (w 0x172400080150006 0x219c00189e3000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h71 h73 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2506467 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4124,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1076,Z2055,Z3505⟩,⟨(R u71 Z348 71),(R u82 Z1328 82),Z2267,Z3816⟩,⟨Z646,Z1510,(R u34 (R u18 Z2557 18) 34),Z3945⟩,⟨Z820,(R u34 Z1813 34),(R u57 Z2922 57),Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1126,(R u34 Z2128 34),Z3593⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),Z2330,Z3864⟩,⟨Z703,Z1542,(R (R Z2645 u119 119) u123 123),Z3966⟩,⟨(R u82 Z902 82),Z1886,(R (R Z3094 u59 59) u64 64),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4164 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1199,Z2198,Z3639⟩,⟨Z558,Z1424,Z2362,Z3903⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1653 u95 95),(R (R Z2747 u119 119) u125 125),Z3986⟩,⟨Z961,(R u98 Z1932 98),(R u128 (R u127 Z3293 127) 128),Z4068⟩⟩,⟨⟨(R u71 Z329 71),Z1235,Z2233,Z3737⟩,⟨Z611,(R (R Z1470 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3924⟩,⟨Z792,Z1769,(R u63 (R u55 Z2815 55) 63),(R Z4009 u120 120)⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z3339,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4128,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),(R Z2063 u120 120),Z3546⟩,⟨(R u71 Z382 71),Z1341,Z2276,Z3833⟩,⟨Z653,Z1525,(R u98 (R u82 Z2583 82) 98),Z3952⟩,⟨Z830,(R u98 Z1829 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4033⟩⟩,⟨⟨⟨Z175,Z4149,Z175,Z175⟩,(R u55 Z1142 55),(R u98 Z2151 98),Z3613⟩,⟨Z525,Z1398,Z2335,Z3874⟩,⟨Z719,Z1606,Z2664,Z3972⟩,⟨(R u82 Z909 82),Z1894,(R u128 Z3116 128),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1210,(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨(R Z564 u73 73),Z1428,Z2367,Z3909⟩,⟨Z780,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3993⟩,⟨Z966,(R u98 Z1943 98),(R u128 (R u127 Z3300 127) 128),Z4072⟩⟩,⟨⟨(R u71 Z333 71),Z1262,Z2242,Z3756⟩,⟨Z615,(R Z1494 u95 95),(R u128 Z2473 128),Z3930⟩,⟨Z796,Z1781,(R u63 (R u55 Z2823 55) 63),Z4015⟩,⟨Z1021,Z2019,Z3460,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),Z2091,Z3574⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3841⟩,⟨Z660,Z1530,(R u55 Z2595 55),(R Z3957 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2991,Z4038⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4153,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3617⟩,⟨Z544,Z1403,Z2343,Z3881⟩,⟨Z723,(R (R Z1630 u31 31) u64 64),(R Z2694 u120 120),(R Z3977 u120 120)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1903 u97 97),(R (R Z3198 u61 61) u64 64),Z4057⟩⟩,⟨⟨Z275,Z1216,(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨Z596,Z1436,Z2371,(R Z3914 u120 120)⟩,⟨Z784,(R u98 Z1737 98),Z2773,Z3997⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z3319,Z4077⟩⟩,⟨⟨(R u71 Z340 71),Z1288,Z2253,Z3762⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),(R u128 Z2480 128),Z3935⟩,⟨Z809,Z1792,(R u55 Z2860 55),Z4019⟩,⟨Z1053,Z2028,Z3467,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3582⟩,⟨(R (R Z509 u66 66) u73 73),Z1381,(R (R Z2325 u111 111) u125 125),Z3859⟩,⟨(R Z669 u73 73),Z1535,Z2624,Z3962⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z3071,Z4042⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4158 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1190,(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨Z548,Z1415,Z2357,Z3899⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R u128 Z1648 128),(R u55 Z2712 55),Z3982⟩,⟨Z949,(R u34 Z1916 34),(R u128 Z3217 128),(R Z4061 u120 120)⟩⟩,⟨⟨Z288,(R Z1231 u120 120),Z2228,Z3724⟩,⟨Z604,Z1442,Z2380,Z3919⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2805 u120 120),Z4005⟩,⟨(R u82 Z998 82),(R u55 Z1970 55),Z3331,(R Z4095 u120 120)⟩⟩,⟨⟨(R u71 Z344 71),(R u82 Z1319 82),Z2257,Z3771⟩,⟨Z631,Z1503,Z2511,Z3940⟩,⟨Z816,Z1799,(R u55 Z2866 55),Z4024⟩,⟨Z1064,Z2042,Z3495,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4125,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R Z2060 u120 120),Z3521⟩,⟨(R u71 Z352 71),(R u82 Z1331 82),Z2269,Z3821⟩,⟨Z647,Z1513,(R u34 (R u18 Z2560 18) 34),Z3946⟩,⟨Z821,(R u98 Z1826 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4029⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u34 Z2131 34),Z3595⟩,⟨Z519,(R (R Z1393 u95 95) u123 123),Z2331,Z3866⟩,⟨Z706,Z1546,(R (R Z2646 u119 119) u123 123),Z3969⟩,⟨(R u82 Z903 82),Z1887,(R (R Z3096 u59 59) u64 64),Z4048⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4167,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1200,Z2200,Z3641⟩,⟨(R Z559 u73 73),Z1425,Z2363,Z3906⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z3987⟩,⟨Z962,(R u98 Z1936 98),(R u128 (R u127 Z3294 127) 128),Z4069⟩⟩,⟨⟨(R u71 Z330 71),Z1236,Z2235,Z3739⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3925⟩,⟨Z793,Z1777,(R u63 (R u55 Z2817 55) 63),(R Z4010 u120 120)⟩,⟨(R u82 Z1009 82),Z2011,Z3341,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R Z4129 u120 120),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,(R u18 Z1093 18),Z2064,Z3559⟩,⟨(R u71 Z385 71),(R (R Z1363 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3835⟩,⟨Z654,Z1527,(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z2965,Z4034⟩⟩,⟨⟨⟨Z176,Z4150,Z176,Z176⟩,Z1156,(R u98 Z2152 98),Z3614⟩,⟨Z529,Z1399,Z2337,Z3875⟩,⟨Z720,Z1617,Z2665,Z3974⟩,⟨(R u82 Z910 82),Z1898,Z3117,Z4054⟩⟩,⟨⟨(R u65 Z237 65),Z1211,(R Z2218 u111 111),Z3661⟩,⟨Z565,Z1429,Z2368,Z3911⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),Z2753,Z3994⟩,⟨Z967,(R u98 Z1944 98),(R u128 (R Z3316 u120 120) 128),Z4073⟩⟩,⟨⟨(R u71 Z334 71),(R (R Z1285 u73 73) u121 121),Z2247,Z3758⟩,⟨Z616,(R (R Z1495 u95 95) u125 125),(R u128 Z2475 128),Z3931⟩,⟨Z797,Z1789,(R u63 (R u55 Z2824 55) 63),Z4016⟩,⟨Z1023,Z2020,Z3462,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4135,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),(R (R Z2112 u73 73) u97 97),Z3575⟩,⟨(R u1 Z423 1),Z1369,Z2309,Z3849⟩,⟨Z664,Z1532,(R u55 Z2606 55),Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),(R Z3012 u121 121),Z4039⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4154 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,(R u98 Z2163 98),Z3618⟩,⟨Z545,Z1404,Z2345,Z3895⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),(R Z2699 u120 120),Z3979⟩,⟨Z917,Z1905,(R (R Z3199 u61 61) u64 64),Z4058⟩⟩,⟨⟨Z281,Z1222,Z2223,Z3718⟩,⟨Z599,Z1437,Z2374,Z3916⟩,⟨Z785,(R u98 Z1739 98),Z2776,Z3998⟩,⟨(R u18 Z981 18),Z1958,Z3325,Z4078⟩⟩,⟨⟨(R u71 Z341 71),(R u18 Z1299 18),Z2254,Z3763⟩,⟨Z622,Z1500,(R u128 Z2481 128),(R Z3936 u120 120)⟩,⟨Z812,(R Z1794 u97 97),(R u55 Z2862 55),Z4020⟩,⟨Z1057,Z2031,Z3488,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4140,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u82 Z1119 82),Z2117,Z3585⟩,⟨(R (R Z510 u66 66) u73 73),(R Z1388 u95 95),(R (R Z2326 u111 111) u125 125),Z3860⟩,⟨(R Z670 u73 73),Z1536,Z2636,Z3963⟩,⟨(R u18 Z890 18),Z1880,Z3087,Z4043⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1191,(R (R Z2193 u47 47) u59 59),Z3633⟩,⟨Z555,Z1420,Z2358,Z3900⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R u128 Z1650 128),(R u55 Z2713 55),Z3983⟩,⟨Z950,(R u34 Z1917 34),(R u128 Z3218 128),Z4063⟩⟩,⟨⟨Z293,(R Z1232 u120 120),Z2229,Z3726⟩,⟨Z605,Z1446,Z2381,Z3921⟩,⟨Z789,Z1746,(R u63 (R u55 Z2808 55) 63),Z4006⟩,⟨(R u82 Z999 82),(R (R Z1980 u7 7) u47 47),Z3333,Z4103⟩⟩,⟨⟨(R u71 Z345 71),(R u82 Z1322 82),Z2258,Z3773⟩,⟨Z632,Z1504,(R (R Z2538 u97 97) u121 121),Z3942⟩,⟨Z817,(R u34 Z1800 34),(R u55 Z2869 55),Z4025⟩,⟨Z1065,Z2044,Z3496,(R Z4120 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4126,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R Z2061 u120 120),Z3524⟩,⟨(R Z377 u7 7),(R u82 Z1334 82),Z2270,Z3823⟩,⟨Z648,Z1515,(R u34 (R u18 Z2561 18) 34),Z3949⟩,⟨Z825,(R u98 Z1827 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4145 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u55 Z1133 55),(R u98 Z2145 98),Z3596⟩,⟨Z522,Z1394,Z2332,Z3868⟩,⟨Z714,Z1548,Z2647,Z3970⟩,⟨(R u82 Z906 82),Z1892,(R u128 Z3114 128),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1202,Z2205,Z3642⟩,⟨(R Z560 u73 73),Z1426,Z2364,Z3907⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),(R Z2749 u119 119),Z3988⟩,⟨Z963,(R u98 Z1937 98),(R u128 (R u127 Z3296 127) 128),Z4070⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1248 57),Z2236,Z3741⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3928⟩,⟨Z794,Z1778,(R u63 (R u55 Z2820 55) 63),Z4013⟩,⟨(R u82 Z1011 82),Z2013,Z3399,Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u18 Z1094 18),(R u57 Z2067 57),Z3561⟩,⟨(R u71 Z386 71),(R (R Z1364 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3837⟩,⟨Z658,Z1528,(R u98 (R u82 Z2587 82) 98),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R u57 Z2966 57),Z4035⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,(R u71 Z1161 71),(R u98 Z2154 98),Z3615⟩,⟨Z530,Z1400,Z2339,Z3876⟩,⟨Z721,(R (R Z1628 u31 31) u64 64),Z2681,Z3975⟩,⟨(R u82 Z912 82),(R Z1900 u97 97),(R Z3121 u123 123),Z4055⟩⟩,⟨⟨(R u65 Z238 65),Z1213,(R (R Z2219 u111 111) u123 123),Z3670⟩,⟨Z594,Z1430,Z2369,Z3912⟩,⟨Z782,(R u98 Z1735 98),Z2767,Z3995⟩,⟨Z970,(R u98 Z1948 98),Z3317,Z4074⟩⟩,⟨⟨(R u71 Z335 71),(R (R Z1286 u73 73) u121 121),Z2250,Z3759⟩,⟨Z617,(R (R Z1496 u95 95) u125 125),(R u128 Z2477 128),Z3933⟩,⟨Z804,Z1790,(R u63 (R u55 Z2826 55) 63),Z4017⟩,⟨Z1046,Z2021,Z3463,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4136,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u82 Z1109 82),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3578⟩,⟨Z497,Z1370,Z2320,Z3854⟩,⟨(R Z666 u73 73),Z1533,(R u55 Z2607 55),Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R Z3015 u121 121),Z4040⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,Z1184,Z2170,Z3619⟩,⟨Z546,Z1407,Z2351,Z3896⟩,⟨Z725,(R u128 Z1645 128),Z2700,Z3980⟩,⟨Z940,(R u34 Z1906 34),(R (R Z3200 u61 61) u64 64),Z4059⟩⟩,⟨⟨Z282,Z1225,Z2224,Z3719⟩,⟨Z600,Z1439,Z2375,Z3917⟩,⟨Z786,(R u98 Z1740 98),Z2787,Z4000⟩,⟨(R u18 Z985 18),(R u55 Z1961 55),Z3327,Z4079⟩⟩,⟨⟨(R u71 Z342 71),(R u18 Z1303 18),Z2255,Z3764⟩,⟨Z628,Z1501,(R Z2483 u111 111),Z3938⟩,⟨Z814,(R Z1795 u97 97),(R u55 Z2863 55),Z4022⟩,⟨Z1058,Z2039,Z3489,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4141,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u82 Z1120 82),(R u34 Z2119 34),Z3589⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3861⟩,⟨Z695,Z1538,(R (R Z2641 u119 119) u123 123),Z3964⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,(R (R Z3092 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4161,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1192,(R (R Z2195 u47 47) u59 59),Z3635⟩,⟨Z556,Z1421,Z2359,Z3901⟩,⟨(R u71 Z752 71),(R u128 Z1651 128),Z2732,Z3984⟩,⟨Z952,(R u34 Z1922 34),(R Z3228 u125 125),Z4064⟩⟩,⟨⟨(R Z296 u66 66),(R Z1233 u120 120),Z2230,Z3733⟩,⟨Z606,Z1453,Z2435,Z3922⟩,⟨Z790,Z1751,(R u63 (R u55 Z2811 55) 63),Z4007⟩,⟨(R u82 Z1000 82),Z1985,Z3335,Z4104⟩⟩,⟨⟨(R u71 Z346 71),(R u82 Z1323 82),Z2259,Z3774⟩,⟨Z633,Z1507,(R (R Z2539 u97 97) u121 121),Z3943⟩,⟨Z818,(R u34 Z1801 34),Z2872,Z4026⟩,⟨Z1069,Z2046,Z3498,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),(R Z2062 u120 120),Z3525⟩,⟨(R u71 Z380 71),Z1337,Z2275,Z3829⟩,⟨Z652,Z1516,(R u98 (R u82 Z2577 82) 98),Z3951⟩,⟨Z828,(R u98 Z1828 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4032⟩⟩,⟨⟨⟨Z172,(R Z4146 u120 120),Z172,Z172⟩,(R u55 Z1136 55),(R u98 Z2148 98),Z3604⟩,⟨Z524,Z1395,Z2333,Z3873⟩,⟨Z718,Z1552,Z2652,Z3971⟩,⟨(R u82 Z907 82),Z1893,(R u128 Z3115 128),Z4050⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1205,Z2211,Z3644⟩,⟨(R Z562 u73 73),Z1427,Z2365,Z3908⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3991⟩,⟨Z964,(R u98 Z1942 98),(R u128 (R u127 Z3297 127) 128),Z4071⟩⟩,⟨⟨(R u71 Z332 71),Z1256,Z2240,Z3745⟩,⟨Z614,Z1479,(R (R Z2460 u47 47) u64 64),Z3929⟩,⟨Z795,Z1780,(R u63 (R u55 Z2821 55) 63),Z4014⟩,⟨(R u82 Z1012 82),Z2016,Z3452,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),(R u57 Z2076 57),Z3572⟩,⟨Z405,(R (R Z1366 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3840⟩,⟨Z659,Z1529,Z2594,Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),(R u57 Z2972 57),Z4036⟩⟩,⟨⟨⟨Z185,Z4152,Z185,Z185⟩,(R u71 Z1167 71),(R u98 Z2157 98),Z3616⟩,⟨Z531,Z1401,Z2341,Z3879⟩,⟨Z722,(R (R Z1629 u31 31) u64 64),Z2682,Z3976⟩,⟨(R u82 Z914 82),(R Z1901 u97 97),Z3177,Z4056⟩⟩,⟨⟨(R u65 Z239 65),Z1214,(R (R Z2221 u111 111) u123 123),Z3680⟩,⟨Z595,Z1432,Z2370,Z3913⟩,⟨Z783,(R u98 Z1736 98),Z2768,Z3996⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z3318,(R Z4075 u120 120)⟩⟩,⟨⟨(R u71 Z336 71),(R (R Z1287 u73 73) u121 121),Z2252,Z3760⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),(R u128 Z2478 128),Z3934⟩,⟨Z807,Z1791,(R u55 Z2829 55),Z4018⟩,⟨Z1051,Z2025,Z3465,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4137 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3579⟩,⟨Z498,Z1375,(R (R Z2323 u111 111) u125 125),Z3858⟩,⟨(R Z667 u73 73),Z1534,Z2623,Z3961⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,(R Z3016 u121 121),Z4041⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4157,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1187,Z2174,Z3620⟩,⟨Z547,Z1413,Z2356,Z3897⟩,⟨(R (R Z747 u31 31) u47 47),(R u128 Z1647 128),(R u55 Z2704 55),Z3981⟩,⟨Z948,(R u34 Z1910 34),(R (R Z3201 u61 61) u64 64),Z4060⟩⟩,⟨⟨Z287,(R Z1230 u120 120),Z2226,Z3722⟩,⟨Z601,Z1440,Z2376,Z3918⟩,⟨Z787,(R u98 Z1742 98),Z2789,Z4004⟩,⟨(R u82 Z997 82),(R u55 Z1964 55),Z3328,Z4081⟩⟩,⟨⟨(R u71 Z343 71),(R u82 Z1316 82),Z2256,Z3765⟩,⟨Z630,Z1502,Z2488,Z3939⟩,⟨Z815,(R Z1796 u97 97),(R u55 Z2865 55),Z4023⟩,⟨Z1063,Z2041,Z3491,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4142,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u82 Z1121 82),(R u34 Z2125 34),Z3591⟩,⟨Z517,(R (R Z1390 u95 95) u123 123),Z2329,Z3863⟩,⟨Z702,Z1540,(R (R Z2642 u119 119) u123 123),Z3965⟩,⟨(R u82 Z901 82),Z1882,(R (R Z3093 u59 59) u64 64),Z4045⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4163 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1197,(R (R Z2196 u47 47) u59 59),Z3637⟩,⟨Z557,Z1423,Z2361,Z3902⟩,⟨(R u71 Z761 71),(R u128 Z1652 128),Z2745,Z3985⟩,⟨Z960,(R u34 Z1924 34),(R u128 (R u127 Z3291 127) 128),Z4067⟩⟩,⟨⟨(R u71 Z328 71),(R Z1234 u120 120),Z2231,Z3735⟩,⟨Z607,(R (R Z1469 u31 31) u61 61),Z2448,Z3923⟩,⟨Z791,Z1753,(R u63 (R u55 Z2814 55) 63),Z4008⟩,⟨(R u82 Z1007 82),(R u71 Z1988 71),Z3337,Z4105⟩⟩,⟨⟨(R u71 Z347 71),(R u82 Z1325 82),Z2262,Z3813⟩,⟨Z634,Z1509,(R u34 (R u18 Z2551 18) 34),Z3944⟩,⟨Z819,(R u34 Z1810 34),(R Z2885 u64 64),Z4027⟩,⟨Z1070,Z2052,Z3500,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
