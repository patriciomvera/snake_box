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
private def s2506467 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14630559834) (lf 90119) (lf 90119)) (lf 106114751783057) (lf 118761685926086) (lf 3277107)) (node (lf 118208171548823) (lf 136902151184567) (lf 139103322218715) (lf 3309933)) (node (lf 18144022437905) (lf 869298094524989600) (lf 1049465172316979368) (lf 138548666662936)) (node (lf 7046897705) (lf 14832771277) (lf 66528305946681) (lf 117659958689846))) (node (node (node (lf 11745353873) (lf 15704342629) (lf 11745353873) (lf 11745353873)) (lf 102266796671155) (lf 103971162662587912732344344) (lf 3375425)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3408249)) (node (lf 88521357631641) (lf 43435608825863) (lf 68727060930605) (lf 138548935098396)) (node (lf 129205167055019) (lf 53331750412365) (lf 1711436585662906428) (lf 12483076154))) (node (node (node (lf 7674638256168252833928) (lf 16912449648) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772796951) (lf 9150593986187843240136) (lf 3162443)) (node (lf 14698127515) (lf 68723570860061) (lf 106993846205060452603936802) (lf 86871082516496)) (node (lf 106113677861009) (lf 15638012103) (lf 843823) (lf 138549069316126)) (node (lf 12685025453) (lf 123709085524113) (lf 3195139) (lf 12885819456))) (node (node (lf 12147990677) (lf 35737953558553) (lf 1810525) (lf 3539291)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 128108608643239) (lf 85772107743256)) (node (lf 1876149) (lf 129207314800843) (lf 203416228479026) (lf 11677491246)) (node (lf 35737416622125) (lf 14564368595) (lf 3490079) (lf 15369617486)))) (node (node (node (node (lf 4765048839) (lf 14630649946) (lf 4765048839) (lf 4765048839)) (lf 797232803100295312) (lf 118211594469526) (lf 3424567)) (node (lf 14429905047) (lf 106115288703129) (lf 139103053766861) (lf 3375473)) (node (lf 53328528793617) (lf 811075) (lf 7181459531) (lf 102265050841116)) (node (lf 15637749927) (lf 14832738445) (lf 1693419988130136120) (lf 15369420854))) (node (node (node (lf 11678236816) (lf 16643981413) (lf 11678236816) (lf 11678236816)) (lf 4094107701) (lf 119311441764505) (lf 3506497)) (node (lf 32437673631771) (lf 103366643826842) (lf 1585320401323098192) (lf 3539321)) (node (lf 88521357598865) (lf 127008023060679) (lf 139104127639757) (lf 102265185058846)) (node (lf 1417261) (lf 62127843434513) (lf 139104664395965) (lf 12483166266))) (node (node (lf 1728661) (lf 1396146124410372118) (lf 50033349713947) (lf 3359055)) (node (lf 120409073901723) (lf 68723839311901) (lf 860261) (lf 105562780467216)) (node (lf 8265006124671490523280) (lf 15638143177) (lf 7584194641) (lf 12885426211)) (node (lf 15906349229) (lf 6107619411) (lf 3416479) (lf 14362001475))) (node (node (lf 17044108140551) (lf 35737953542169) (lf 53332555816989) (lf 3408225)) (node (lf 1302559) (lf 9298023808193998979228) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 100617059377319) (lf 5436448843) (lf 8389566549) (lf 123156980039726)) (node (lf 62125695688721) (lf 14832836821) (lf 3227941) (lf 136353267253326)))) (node (node (node (node (lf 109962438312073) (lf 15369764960) (lf 109962438312073) (lf 109962438312073)) (lf 3691421747) (lf 53332287348809) (lf 3277113)) (node (lf 48930482233367) (lf 136901614182553) (lf 123709890928797) (lf 3424627)) (node (lf 53328528777241) (lf 1745097) (lf 129758144512202) (lf 117658213859356)) (node (lf 12416524425) (lf 5436465223) (lf 16712016057) (lf 136351656640566))) (node (node (node (lf 1187857) (lf 128658296356966) (lf 1187857) (lf 1187857)) (lf 12685058227) (lf 136903762043081) (lf 3195205)) (node (lf 50031738724379) (lf 1548349) (lf 15101305049) (lf 3391869)) (node (lf 123705863954577) (lf 126458200129735) (lf 925803) (lf 117658348077086)) (node (lf 4094042157) (lf 53331750363153) (lf 2072801) (lf 113262583201856))) (node (node (lf 1466523) (lf 101167352135846) (lf 1558296054712582170) (lf 3490135)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 1908965) (lf 119856431841296)) (node (lf 811043) (lf 1663051) (lf 7583965233) (lf 15435874339)) (node (lf 3288719403) (lf 14698602707) (lf 3547567) (lf 15704342595))) (node (node (lf 30238650327047) (lf 66524816023577) (lf 68725987057749) (lf 3539297)) (node (lf 157232310509590) (lf 1441187618913452064) (lf 66528037642343) (lf 117657945423896)) (node (lf 100067236446375) (lf 7315529805) (lf 112434676557187076642734132) (lf 128654538260526)) (node (lf 35737416572945) (lf 9003002018649834406036) (lf 3211559) (lf 14362124374)))) (node (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 102816619602099) (lf 66526426882073) (lf 3506491)) (node (lf 119309428007049) (lf 33539064487963) (lf 139103053717661) (lf 3309941)) (node (lf 35736342700049) (lf 1876181) (lf 129207784521898) (lf 126454307012636)) (node (lf 90068884478223274941366282) (lf 14027448523) (lf 2072701) (lf 113262180548666))) (node (node (node (lf 11879456905) (lf 15704391786) (lf 11879456905) (lf 11879456905)) (lf 16443220149) (lf 136903762026649) (lf 3342661)) (node (lf 10671595675) (lf 68723839311931) (lf 15101272273) (lf 3539325)) (node (lf 123705863938201) (lf 5973352521) (lf 876647) (lf 126454441230366)) (node (lf 7315365933) (lf 123709085573321) (lf 1843393) (lf 12885729344))) (node (node (lf 1220629) (lf 1515577) (lf 990912328639266970) (lf 3359067)) (node (lf 121506572181645) (lf 103916399599773) (lf 57731273482311) (lf 128652524994576)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 7852417075) (lf 16912449571)) (node (lf 11879702699) (lf 7852433491) (lf 3391773) (lf 117661569302606))) (node (node (lf 10671562903) (lf 101717107974297) (lf 68725987057693) (lf 3309923)) (node (lf 18144022470681) (lf 12953559217) (lf 66528037642281) (lf 126454038577176)) (node (lf 3288670247) (lf 14027432139) (lf 1135041811574325428) (lf 102266795671606)) (node (lf 106114751783085) (lf 1540279456911474710) (lf 3309867) (lf 14362214486))))) (node (node (node (node (node (lf 1161964990027087878) (lf 15369715802) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 106114751766673) (lf 972895731106496662) (lf 3326259)) (node (lf 118209782161559) (lf 101717107875993) (lf 123709890977949) (lf 3211631)) (node (lf 35736342749209) (lf 581699) (lf 1117020815994978472) (lf 86871887822876)) (node (lf 11879653543) (lf 15906513101) (lf 66527500640313) (lf 119858981978166))) (node (node (node (lf 13892837521) (lf 15705350250) (lf 13892837521) (lf 13892837521)) (lf 1482805) (lf 103972048106303450790821912) (lf 3408193)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 1843297) (lf 3424633)) (node (lf 88521357631633) (lf 98531217785703672605851654) (lf 68726792233005) (lf 10603487262)) (node (lf 102266259734699) (lf 53331750412361) (lf 1711436585126035516) (lf 15369453626))) (node (node (node (lf 1237141) (lf 138555109113976) (lf 1237141) (lf 1237141)) (lf 1396146674501828646) (lf 9150593986187708924056) (lf 3195211)) (node (lf 120409073885339) (lf 68723839311925) (lf 15436906723) (lf 95667175669776)) (node (lf 123705863905425) (lf 13490512009) (lf 647215) (lf 11677319203)) (node (lf 11879686285) (lf 1008921229187940496) (lf 3293443) (lf 136352327729216))) (node (node (lf 99516339658901) (lf 66524816023607) (lf 53332555817045) (lf 3244381)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 127008828350631) (lf 86871619387416)) (node (lf 125356406571176) (lf 119860593524939) (lf 2007157) (lf 113261375242286)) (node (lf 35737416622121) (lf 14832804051) (lf 3522847) (lf 126457662455886)))) (node (node (node (node (lf 92919001391241) (lf 136354072559706) (lf 92919001391241) (lf 92919001391241)) (lf 864788446778294416) (lf 1777753) (lf 3506487)) (node (lf 118209782210711) (lf 136901614280857) (lf 121510733389981) (lf 3457393)) (node (lf 53330676293663) (lf 630857) (lf 7181262891) (lf 105563585773596)) (node (lf 12416589993) (lf 15906480269) (lf 1693419987324829752) (lf 126456051843126))) (node (node (node (lf 13825720464) (lf 16644874360) (lf 13825720464) (lf 13825720464)) (lf 3825639445) (lf 123709622509769) (lf 3522881)) (node (lf 50029859676187) (lf 103366643761306) (lf 1585320401323098144) (lf 3187075)) (node (lf 106113677910169) (lf 127008023109831) (lf 139104127639725) (lf 105563719991326)) (node (lf 3288703019) (lf 62128917192781) (lf 139104127525053) (lf 136351925076026))) (node (node (lf 1269911) (lf 101717107957927) (lf 1558296054712647754) (lf 3359063)) (node (lf 14698373275) (lf 95509714816837451367415836) (lf 893029) (lf 9664225296)) (node (lf 319523) (lf 14564270217) (lf 7584194609) (lf 13825064995)) (node (lf 15906218125) (lf 120410953392339) (lf 3449251) (lf 14630469699))) (node (node (lf 30238650343447) (lf 66524816023605) (lf 68725718605909) (lf 3440993)) (node (lf 18144022454295) (lf 1581121) (lf 127558852591782) (lf 105563317338136)) (node (lf 127005338443943) (lf 6241755211) (lf 8389566517) (lf 11677769774)) (node (lf 35737416605713) (lf 16443449557) (lf 3309861) (lf 138552290541646)))) (node (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 3959857203) (lf 66526963769431) (lf 3359035)) (node (lf 84628054252200188107210772) (lf 9150449853405433594024) (lf 139103322218701) (lf 3473779)) (node (lf 35736342732817) (lf 1876169) (lf 129758144512170) (lf 119857237147676)) (node (lf 15637881001) (lf 5302214727) (lf 16711884985) (lf 138550679928886))) (node (node (node (lf 10035389090458612408332) (lf 15435956326) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 16443154611) (lf 119311441666201) (lf 3227973)) (node (lf 32437673615371) (lf 35738222026805) (lf 123709890961569) (lf 3416479)) (node (lf 123708011454623) (lf 1646665) (lf 925799) (lf 119857371365406)) (node (lf 3288702989) (lf 62128917192721) (lf 2072769) (lf 117660629778496))) (node (node (lf 1728667) (lf 101167352135830) (lf 1558295504352788506) (lf 3539287)) (node (lf 103914386186381) (lf 139101174472891) (lf 1941733) (lf 123154966773776)) (node (lf 368681) (lf 50033081294923) (lf 62129722695729) (lf 15704342563)) (node (lf 3288719399) (lf 1744981) (lf 3383707) (lf 917571))) (node (node (lf 47830836371463) (lf 94298575369917379513745432) (lf 53332555767837) (lf 3162467)) (node (lf 157232243359766) (lf 1441187618913386528) (lf 66527500755017) (lf 119856968712216)) (node (lf 126455515512999) (lf 5436448781) (lf 1135043461982748884) (lf 11677859886)) (node (lf 62126769446953) (lf 1761367) (lf 3309863) (lf 15369683030)))) (node (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 66526963769429) (lf 3522875)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 139103053652125) (lf 3342709)) (node (lf 53328528744465) (lf 125358554317000) (lf 1941613) (lf 128653330300956)) (node (lf 102816082665643) (lf 13893198023) (lf 68727329366109) (lf 117660227125306))) (node (node (node (lf 14026940553) (lf 136355146301546) (lf 14026940553) (lf 14026940553)) (lf 16443154581) (lf 123709622395033) (lf 3162439)) (node (lf 102815008792731) (lf 68723570860085) (lf 15101272225) (lf 3383707)) (node (lf 106113677893777) (lf 7047159881) (lf 876623) (lf 128653464518686)) (node (lf 11879686315) (lf 114912858284177) (lf 138555109933248) (lf 15369502784))) (node (node (lf 10537345173) (lf 35737953558581) (lf 120960977617050) (lf 3391835)) (node (lf 121508719730829) (lf 139100906021037) (lf 6913024071) (lf 9664593936)) (node (lf 1876137) (lf 120410416455883) (lf 203417436569682) (lf 100067235512366)) (node (lf 11745452199) (lf 6241853525) (lf 3359007) (lf 119860592590926))) (node (node (lf 12282175639) (lf 136901614297269) (lf 105180088500219139439820828) (lf 3342691)) (node (lf 18144022470673) (lf 12953559201) (lf 108807456308923179341512744) (lf 128653061865496)) (node (lf 3825541159) (lf 14832738507) (lf 2039929) (lf 105565330604086)) (node (lf 97318524526737) (lf 1540279456911376406) (lf 3326251) (lf 136353804124246))))) (node (node (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 106114751733905) (lf 118761685926038) (lf 3359031)) (node (lf 12282224791) (lf 136901614297257) (lf 139103053766869) (lf 3244399)) (node (lf 53328528793625) (lf 614467) (lf 1925227) (lf 95667980976156)) (node (lf 12416524455) (lf 14027432077) (lf 1693419988130267224) (lf 123157516910646))) (node (node (node (lf 13892968593) (lf 917605) (lf 13892968593) (lf 13892968593)) (lf 3825639475) (lf 123709622509781) (lf 3440961)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 53332555800609) (lf 3449251)) (node (lf 106113677910173) (lf 118211393167559) (lf 110016382146554406048989228) (lf 95668115193886)) (node (lf 128654538801323) (lf 62128917192783) (lf 16980484285) (lf 126456320278586))) (node (node (lf 1269909) (lf 1396146674501828630) (lf 1794139) (lf 3244363)) (node (lf 12550660251) (lf 35738221912093) (lf 15705342179) (lf 100065222246416)) (node (lf 8264866511433774596240) (lf 14564335817) (lf 13503521123394619293742) (lf 12214255651)) (node (lf 15906250925) (lf 1728595) (lf 3326211) (lf 138551351017536))) (node (node (lf 117108525703317) (lf 66524279136297) (lf 53332555817037) (lf 3318163)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 127558852821190) (lf 95667712540696)) (node (lf 1368103) (lf 128656686547147) (lf 8389599349) (lf 117659421818926)) (node (lf 35737416622097) (lf 16443416787) (lf 3178789) (lf 128656685744206)))) (node (node (node (node (lf 110511187435657) (lf 138553095848026) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 53332287348821) (lf 3522871)) (node (lf 963870386419859607) (lf 106115288604825) (lf 139103053766813) (lf 3359091)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 130307900334283) (lf 10469531676)) (node (lf 11879653513) (lf 1695823) (lf 16712114409) (lf 128655075131446))) (node (node (node (lf 13825851536) (lf 16912449637) (lf 13825851536) (lf 13825851536)) (lf 7852204085) (lf 136904298930391) (lf 3547567)) (node (lf 32437539397643) (lf 846779546229620890) (lf 1585320401323032608) (lf 3219847)) (node (lf 123705863954585) (lf 117661570236615) (lf 130307900154029) (lf 10603749406)) (node (lf 4094009387) (lf 53331750395921) (lf 1139544861982818492) (lf 138550948364346))) (node (node (lf 1466519) (lf 101717107957911) (lf 12765561280206010400794) (lf 3408215)) (node (lf 1286173) (lf 106115557187765) (lf 958565) (lf 113259361976336)) (node (lf 352291) (lf 15638012041) (lf 7584161873) (lf 14362001443)) (node (lf 8707709976289488486540) (lf 14430150867) (lf 3482023) (lf 15033172035))) (node (node (lf 47830836387863) (lf 35737953443865) (lf 68725718605901) (lf 3490145)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 127008761233574) (lf 10201096216)) (node (lf 127005875314855) (lf 7315497035) (lf 68727597867093) (lf 15369355310)) (node (lf 62126769446957) (lf 16443482325) (lf 3326245) (lf 119861129461846)))) (node (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 3959873587) (lf 53332287348761) (lf 3391803)) (node (lf 101715094462613) (lf 9150449853405299277976) (lf 123709890863261) (lf 3506547)) (node (lf 53328528777233) (lf 1745101) (lf 1062978719843958954) (lf 123155772080156)) (node (lf 15637749897) (lf 1504246261309063238) (lf 136904835801273) (lf 105565599039546))) (node (node (node (lf 9731940489) (lf 136354877866086) (lf 9731940489) (lf 9731940489)) (lf 12685090997) (lf 136903762043033) (lf 3260741)) (node (lf 50029859659787) (lf 35738222026797) (lf 15101305041) (lf 3441021)) (node (lf 88521223381137) (lf 5436416071) (lf 925775) (lf 123155906297886)) (node (lf 7315267629) (lf 123709085573325) (lf 2040033) (lf 119859653066816))) (node (node (lf 1728691) (lf 101167352037526) (lf 121510733439179) (lf 3211609)) (node (lf 121508719763613) (lf 103916399665309) (lf 2007269) (lf 15369109520)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 13577312604388730732592) (lf 917539)) (node (lf 3154468903) (lf 5973385299) (lf 3522833) (lf 16643981379))) (node (node (lf 47832447049751) (lf 94300641436780481642561560) (lf 68725987057741) (lf 3228003)) (node (lf 87971601793174) (lf 1441187618644951072) (lf 66527500754985) (lf 123155503644696)) (node (lf 126456052383911) (lf 7315628109) (lf 1135043461982748852) (lf 136351119769646)) (node (lf 62126769446929) (lf 48934106587159) (lf 3326247) (lf 126458199326806)))) (node (node (node (node (lf 112711552966797) (lf 15435874405) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 66526963769417) (lf 3326269)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3252619)) (node (lf 53330676293657) (lf 1630279) (lf 68727060930667) (lf 10469900316)) (node (lf 129204361732267) (lf 114363102478534) (lf 1711436585663037532) (lf 119859250413626))) (node (node (node (lf 97316510998665) (lf 138554169589866) (lf 97316510998665) (lf 97316510998665)) (lf 9002857885867424759956) (lf 136904298930329) (lf 3211591)) (node (lf 120407194837147) (lf 33539064438813) (lf 1013430876934635680) (lf 83572547584016)) (node (lf 123705863938193) (lf 14027399367) (lf 876591) (lf 10604118046)) (node (lf 12684992683) (lf 123709085573265) (lf 3162371) (lf 126456722931776))) (node (node (lf 12147957909) (lf 66524279136309) (lf 120960977551514) (lf 3440987)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 6913024039) (lf 136349106503696)) (node (lf 1482925) (lf 129206509478091) (lf 203417436569650) (lf 102266258800686)) (node (lf 96768768688294) (lf 7852466261) (lf 3408159) (lf 123159127523406))) (node (node (lf 14429659287) (lf 106115288719529) (lf 123709890978005) (lf 3211625)) (node (lf 35736342749213) (lf 12953526449) (lf 136904835915977) (lf 10201464856)) (node (lf 3825606697) (lf 15906480331) (lf 66528306077785) (lf 12214362166)) (node (lf 106114751783081) (lf 1540278906820018198) (lf 3211569) (lf 138552827412566))))) (node (node (node (node (node (lf 4764917767) (lf 128657491050586) (lf 4764917767) (lf 4764917767)) (lf 864788446912544936) (lf 118761685827734) (lf 3408183)) (node (lf 14429708439) (lf 136901614297241) (lf 121510733455517) (lf 3285391)) (node (lf 35736342749201) (lf 680003) (lf 7315742763) (lf 100066027552796)) (node (lf 11342766217) (lf 15906611405) (lf 1693419988130267192) (lf 12214640694))) (node (node (node (lf 13892968607) (lf 1876080) (lf 13892968607) (lf 13892968607)) (lf 7852171315) (lf 136903762043093) (lf 3473729)) (node (lf 1269787) (lf 103366643826858) (lf 53332287299617) (lf 3506553)) (node (lf 123705863954589) (lf 127007486189767) (lf 110016824868412175078228012) (lf 100066161770526)) (node (lf 128655344107691) (lf 53331750412305) (lf 16980353213) (lf 128655343566906))) (node (node (lf 1466517) (lf 1396146674501730326) (lf 51133398278171) (lf 3342667)) (node (lf 14698143899) (lf 68723839311917) (lf 827491) (lf 102264245534736)) (node (lf 8265006124671624773776) (lf 14027399305) (lf 7584194665) (lf 12482723875)) (node (lf 12684992653) (lf 5839167571) (lf 3350935) (lf 13825065027))) (node (node (lf 1237015) (lf 66524279136281) (lf 68725987057755) (lf 3375457)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 127558852821158) (lf 100065759117336)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 8121131061) (lf 119858445107246)) (node (lf 62126769446959) (lf 14295916693) (lf 3195173) (lf 13825343566)))) (node (node (node (node (lf 109962438246537) (lf 15033213024) (lf 109962438246537) (lf 109962438246537)) (lf 32439284441139) (lf 66526426882133) (lf 3211577)) (node (lf 1253401) (lf 136902151184537) (lf 139103322218709) (lf 3391859)) (node (lf 35736342732825) (lf 1679561) (lf 129207851638955) (lf 113260167282716)) (node (lf 15637815465) (lf 5436465227) (lf 16712016089) (lf 12214730806))) (node (node (node (lf 13825851550) (lf 16913309820) (lf 13825851550) (lf 13825851550)) (lf 12416622771) (lf 123709622509721) (lf 3178821)) (node (lf 50029725442059) (lf 102816283967642) (lf 1585320401054597152) (lf 3375485)) (node (lf 106113677910161) (lf 126457663258823) (lf 1135037413527748780) (lf 113260301500446)) (node (lf 7315234859) (lf 62128917192777) (lf 2072825) (lf 12885450816))) (node (node (lf 1728663) (lf 101717107859607) (lf 1558296054712647706) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 1876195) (lf 117657408552976)) (node (lf 417827) (lf 8560262142083443769480) (lf 7584161841) (lf 14630469667)) (node (lf 1433647) (lf 14698586323) (lf 3514795) (lf 15435874371))) (node (node (lf 47832447000599) (lf 66524816023593) (lf 68725718605853) (lf 3514795)) (node (lf 157232310509594) (lf 1441187618913452080) (lf 1908841) (lf 113259898847256)) (node (lf 127005875364007) (lf 6241787981) (lf 68727597867061) (lf 126455514972206)) (node (lf 62125695672337) (lf 14832803989) (lf 3162407) (lf 123159664394326)))) (node (node (node (node (lf 5033517067) (lf 15033303136) (lf 5033517067) (lf 5033517067)) (lf 11289668611578937106466) (lf 66526426882121) (lf 3440955)) (node (lf 119309428072601) (lf 1531963) (lf 139103322218653) (lf 3539315)) (node (lf 53330676293661) (lf 1876173) (lf 129758144315562) (lf 15369207836)) (node (lf 1400875) (lf 114912858300615) (lf 1121530463204868280) (lf 12482797626))) (node (node (node (lf 11879456909) (lf 138553901154406) (lf 11879456909) (lf 11879456909)) (lf 12685058197) (lf 123709622493337) (lf 3293509)) (node (lf 50031738740763) (lf 35738222026781) (lf 15101304993) (lf 3506557)) (node (lf 106113677893785) (lf 5973286983) (lf 925743) (lf 15369224222)) (node (lf 4094009357) (lf 114912858316945) (lf 2040001) (lf 123158187999296))) (node (node (lf 945853788618670228) (lf 100617260679318) (lf 120960977617098) (lf 3342681)) (node (lf 103914386137229) (lf 139100906021045) (lf 1892455) (lf 126453501706256)) (node (lf 1417385) (lf 50033081278475) (lf 7852548147) (lf 16643981347)) (node (lf 97318524510375) (lf 6241820755) (lf 3490073) (lf 16912449603))) (node (node (lf 47832446984199) (lf 106115288719541) (lf 53332555702301) (lf 3260771)) (node (lf 1318945) (lf 12953559225) (lf 66528037642313) (lf 15369175064)) (node (lf 1384489) (lf 7315496973) (lf 1117027413064843444) (lf 138550143057966)) (node (lf 91882494582086001678942224) (lf 1540279456911474758) (lf 3244331) (lf 128657222615126)))) (node (node (node (node (lf 112161729937549) (lf 15436914790) (lf 112161729937549) (lf 112161729937549)) (lf 12550856883) (lf 66526963769369) (lf 3350935)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3375481)) (node (lf 53330676293649) (lf 47834058006599) (lf 68727060930637) (lf 136349911810076)) (node (lf 129205167038635) (lf 1712209) (lf 1711436585663037500) (lf 123157785346106))) (node (node (node (lf 114908697043081) (lf 16643981424) (lf 114908697043081) (lf 114908697043081)) (lf 1499191) (lf 136903761928345) (lf 3342663)) (node (lf 12550643867) (lf 68723570860077) (lf 1859683) (lf 85771570872336)) (node (lf 123708011454621) (lf 14564270279) (lf 843855) (lf 136350046027806)) (node (lf 15906218155) (lf 123709085556881) (lf 3187075) (lf 128655746220096))) (node (node (lf 14295441557) (lf 35737953558569) (lf 120410617757850) (lf 3490139)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 128108608643271) (lf 138548129792016)) (node (lf 1876141) (lf 129207314784459) (lf 203417436438578) (lf 105564793733166)) (node (lf 1450033) (lf 5973385237) (lf 3440927) (lf 13825253454))) (node (node (lf 100615985504407) (lf 106115288719513) (lf 123709890977997) (lf 3244397)) (node (lf 53328528793629) (lf 12953526433) (lf 136904835915945) (lf 136349643374616)) (node (lf 7046832169) (lf 13758980237) (lf 66528306077753) (lf 113261912113206)) (node (lf 97318524493969) (lf 119311441748167) (lf 3162419) (lf 123159932829786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7a293c4cb0a4d 0x1b220f4c1e903ea 0x7a60f486c303ce 0x1f8e29985350fc5) (w 0x14dc3b780250dad 0xd1418d48458a66 0x20cc29b876e908f 0x14cc2a087729093)) (q (w 0x176a424c8491097 0x213e310884d8d76 0x107c37c485181da 0x215635d862090a7) (w 0x20fc40b841f0df9 0x216605b80ec90af 0xbd4315c5d10c55 0x20d4429881290b7))) (q (q (w 0xbd42e7862890a7 0x1a94351485d8bc2 0x1e7a430c62510bf 0xd142214863816e) (w 0x219e219831a90cb 0x1a8c434c6a50cd5 0x21b62c484af10d7 0x1e92437c10b095d)) (q (w 0x199a438c805016e 0x1aec34f4873909a 0x21de35d861290eb 0xecc36048798cce) (w 0x218417a487b8e7a 0x21d4302487d8b12 0x21fe1b0845690eb 0x140a440c25904a5)))) (q (q (q (w 0xde442348838312 0xedc1dd831a86f3 0x178e2e885e2910b 0x1c72443c1e705e9) (w 0x12ba444c80908d2 0x1c72445c2f50aa2 0x684394488d856e 0x19c129488f8e4a)) (q (w 0x14c429c88329123 0x225605b80ee9127 0x64c12848978216 0x42c08386d29133) (w 0x17fe35585fe9137 0xbba44ec2630485 0xaec2cf489f8572 0xd1420348a18ade))) (q (q (w 0x1ac07848a3867a 0x21dc31048a5820a 0xae4178829b114f 0x4e43db48a98216) (w 0xd8438d48ab826e 0x139a456c7130e1e 0x213c07848af82de 0x1acc33448b185e6)) (q (w 0xb7415448b38d62 0x1d9404080f4916b 0x9c3bf48b78e4a 0x174c35748b98eb6) (w 0x22f6337866c9177 0x230625688bf8c52 0x91c2e5c5cb0c11 0x176e45d85da8c13))))) (q (q (q (q (w 0x188a461c8730959 0xbcc462c6b10d66 0x232635d8658918f 0x173c30c48cb8cce) (w 0x18563598614919b 0x233432f48cf8bba 0x234646486ae919b 0xbca469c48d1035)) (q (w 0x171c31c48d59182 0xc6a46bc5ed061a 0xcac1ce48d98772 0x236623f88d891b7) (w 0x124e249848f0635 0x2376244835b08b9 0x1da2433c42910cd 0xc6a46fc7dd004e))) (q (q (w 0x1aec30248e1876a 0x2396430858891c7 0x182a473c8e30c41 0x1a9432748e98b9e) (w 0xfec476c5df11d7 0x23c635d864a91df 0x172c2ef48f38d3e 0x1784474824891eb)) (q (w 0x1e0413187fa91ef 0x5bc12b48f98f66 0x23f6244831a91f7 0x1e4247fc2150491) (w 0x24063c287810826 0x1ac2481c8f10ccd 0x173c2f049058d66 0x174c309829c920f)))) (q (q (q (w 0x215432546138c42 0x1edc13188188c97 0x1ab42f348558f0a 0x12b2484c1550c1e) (w 0x1e4a2e7c5cf0cda 0x1fcc0b1466d8b62 0x18be317830c9217 0x1cba486c82f02c5)) (q (w 0x1ec2487c73d0a6a 0x244e3e089118a6a 0x171e0aa85c70bd9 0x8ae186822b0c72) (w 0x3d22f6c04f08b5 0x245e062891580f2 0xaaa48cc2d30551 0x22fc17942d385a6))) (q (q (w 0x24760d081dc9237 0x181a48fc1a10a2d 0x92414e89218c2a 0x249610a829c9247) (w 0x249e37280270ddd 0x24a604280c701e9 0x196a324c6bb0c91 0x24b6326892b8d66)) (q (w 0x3c2497c3c9089d 0x14c439d493191de 0x5bc27549338e7a 0x24de1e48804926b) (w 0x24e615c82b70e41 0x24ee3d282b70e31 0x24f638282c90eed 0x24fe3af85430f61)))))) (q (q (q (q (q (w 0x1ffa42ec85d01e1 0x14524a0c7150156 0x14561ae819d0a5a 0x10a44a1c3cd0809) (w 0x14e42998838928b 0x1ce40548718928f 0x87c12949498f4a 0x1a2a4a6c07b1297)) (q (w 0x14f43b945cd8b9a 0x14c43b8468b9072 0x1dd2345c68b0a6e 0x20524a7c7650826) (w 0x1ffa4a8c7690a7a 0x254e38a881b08de 0x25560de81c90a2d 0x255e18883150785))) (q (q (w 0x1a424acc1e505e9 0x256e30b86918d4a 0x188435dc6bb0d19 0x257e09080f492bb) (w 0x57414949618102 0xdec1b2496382ae 0x16821b2c45b08be 0x172435889658aca)) (q (w 0x168446282f08b93 0x181a4b3c2c90d63 0x25ae34789698d66 0x3d2346c8bb0d19) (w 0x8d415448bb8172 0x2414350496d845e 0x184e30982f08d43 0x1cfa4b7c41f0b11)))) (q (q (q (w 0x1acc34749718aca 0x25ce1a5800e8d1f 0xa4b8c9710e81 0x157a2dec5bf0b7a) (w 0x21d42c545bf8aca 0x8541224975848e 0x18842e9860512ef 0x98413186fe8c0b)) (q (w 0x1d6c131875e92f3 0x17462e8861a92f7 0x130a30dc26712dd 0x21dc35744c3899e) (w 0x2486490824292df 0x14424bec2630e55 0x8542b045ab8b56 0x121624288fc92ff))) (q (q (w 0xf4422f48fd88ae 0x13c07a49818196 0x219c03e84029307 0x2616065845a8807) (w 0x19024c3c2330aed 0x4cc07a46418d56 0x262e2b287ea9313 0x117a46cc47d11b1)) (q (w 0x79436d498d86c2 0x73c0f3898f8ee6 0x263e0f4898e9323 0x1f0a28ec51d0b45) (w 0x109418d499384ce 0x26562048405064a 0x1024202833f065d 0x10ac1928406865f))))) (q (q (q (q (w 0x12ce2598404932f 0x94a4ccc4bb01e9 0x11724cdc173030a 0x11fc18d499d88fe) (w 0x268623f8456933f 0xc6a4d1c2c10e15 0x12cc22d49a587d2 0x269e19f84048967)) (q (w 0xc6a4d4c37b08b5 0x196a4d5c4250856 0x55c14a496992d2 0x26be23e899e935b) (w 0xaba4d8c4190b11 0x16d43db49b3841a 0xee61dc88e0936b 0x168a470c99b04ad))) (q (q (w 0x5522e9c5d30d5e 0x98437248d791ae 0xcfc196499b8eb6 0x246e48d84aa936f) (w 0x11724dcc3b3095d 0x245a244c48906be 0xd841ce49bb825a 0x269e4d38408937b)) (q (w 0x117a4dfc8730955 0x138c26149a99352 0x270e10d82529383 0x3ba4e2c6b30bb9) (w 0x25a412249c7919e 0x25a61e48215089e 0x3c24e4c42d0809 0xbc24e5c24511ea)))) (q (q (q (w 0x239417849cd8592 0x273e06482a891cb 0x174e22585d30cb1 0x19661fd8903095d) (w 0x16bc3bd82b90f25 0x271432d49d18b6e 0x156c2848452938b 0x19bc35986950cb6)) (q (w 0xc6a4e9c5e10bba 0x11424eac43b086e 0xa9a1aac3550156 0x12ba4ebc2330472) (w 0x276e07789d990e6 0x2a407649dd874e 0x206c2d7881893bf 0xc6c1e5836293c3))) (q (q (w 0x4600880408797 0x11424f1c32b0811 0x232c25549e588ce 0x2fc0d149e7889e) (w 0x144428c89e9837e 0x159438e855b097e 0x16d4420883f08de 0x14dc1a888170b62)) (q (w 0x196c229844f0d16 0x177433786b30d2a 0x3ba4f5c0a70bc2 0xf244f589ed814e) (w 0x14644f4870493d7 0x12fc1a8846f0a22 0x196c2ad8453089e 0x19bc35987710d2a))))))) (q (q (q (q (q (q (w 0x29c2f085dd13a6 0x1dd42b280ef0eee 0x1da42d885b50eee 0x178605383c913d6) (w 0xd642e2861f0c8d 0x14a4288465b8006 0x167a4e9c35d0ee3 0x19422b5c2c30ad6)) (q (w 0xaa43ae48e991d2 0x27ae47a824493d3 0x193e32788690955 0x21a61fc88ed01e1) (w 0x3b24f7c9d901d9 0x12ba477c07511de 0xb7438249f18746 0x18e631c830c93e7))) (q (q (w 0x1b924fac09f0dc9 0x23142d149f78106 0x27ee459859c93f3 0x19424fec0f701e9) (w 0x18b430646518cde 0xc741cf839c8c1b 0x2806160829c93ff 0x1a8e35186a50cb9)) (q (w 0x1b0c352c0230e49 0xcc6198839c9407 0x12b4502c87301dd 0x282646584ac940f) (w 0xfe2505c07501d9 0x94a506c66b11d6 0x18cc1864a0f809e 0x284619684e48c67)))) (q (q (q (w 0x220e272888309d9 0x14024d0c35f1341 0x2dc22845018312 0x18de31b830c9427) (w 0x23f250ac5b30ebd 0x21ac2c248fd86be 0x42c08f8a02942f 0x1c9405c87049433)) (q (w 0x3dc0858117116e 0x27cc3ae4a1b87e6 0x197a4f9c0b70156 0x1d4122465f8cde) (w 0x25ec13889f6943b 0x218417849f78ebe 0x288623e887e943f 0x1002511c2d10551))) (q (q (w 0x13542b94a258656 0x15de26a85768ae7 0x15d22bcc4d50af1 0x21143f1457589aa) (w 0x140e2688502908b 0x263a297c4d30a5d 0x13544c3498f85d6 0x6660a68198930f)) (q (w 0xd6227dc4c909f5 0x13342b84359860a 0x53e0a782168ae3 0x59a10bc4cb0a49) (w 0xc0c19141678296 0x5460a884c08647 0x196a260c07d1289 0x170c0014525860a))))) (q (q (q (q (w 0x17162e280028b87 0x552001c5c10005 0x179c0aa45c18bca 0x179e2f481548bcb) (w 0xc320aac5eb02a9 0x18d418645e98c62 0x17ae3428544861b 0x17622a2c6830a89)) (q (w 0x19bc2eb45d98d66 0x175631685d48baf 0x18ea316c6ab0ce5 0x1aac2f746318d56) (w 0x18d635686428bdf 0x1792001c6ad0005 0x1ab42f445e58d5a 0x18ee34e86748bd3))) (q (q (w 0x18ca2f3c69d0bcd 0x1a1c33b46338d3a 0xc36343830c8c87 0x18da2e1c6650b85) (w 0x187c2fa46378cca 0x17ee30f85fa8beb 0x1872301c61f0c05 0x187c2e2461d8c3e)) (q (w 0x131c18481508b8b 0x131626784c482a3 0x277230fc3e5130d 0x103c31b465b8212) (w 0x19961fb840f882e 0x2802337c31d0739 0xadc17846738162 0x19de13889cc8ceb)))) (q (q (q (w 0x235a341c27105e9 0x692279c4f309ea 0x69615782a9037a 0x18ac17944f580a6) (w 0x1a1e4e280ee8d0b 0x1a762c488f307f1 0x282a355c0bb01c1 0x3bc39246ad8156)) (q (w 0x3c403985c48d67 0x261e16385c6928b 0x27760f4893d05e5 0xbca1aac46f06a9) (w 0x21842c54a0193f2 0x834440486185ea 0xae4061875c9103 0x27341788705144f))) (q (q (w 0x156c346859c9453 0x28b603f809e9457 0xfe2517c8d1089d 0x1b4518c44f125a) (w 0x1d8a519c3c90832 0x151c2c34a358a6a 0xc7403383fc946f 0x12fc392888301ea)) (q (w 0x113c2ad80a70156 0x28d251cc76d0792 0x1aec51c8765144a 0x168435788f11192) (w 0x16e425b875f127a 0x1dd42b2870508c2 0xf8c1f487730eee 0x123c23e87670922)))))) (q (q (q (q (q (w 0x123e424876d0636 0x123a34ec06f0d39 0x28bc2d0448f8b6a 0x28e2517c2c10162) (w 0x1abc47888c90d76 0xfe432582f4946b 0x1c9420c827100da 0x49c0f4875f0dca)) (q (w 0x3dc09e813f0272 0x28e629a87728c97 0xc743324a3b8ec6 0x12fc0a888830cf2) (w 0x1b940558a328ccb 0x4c609881430e4a 0x11bc1648a350b41 0x1dba519c7750aca))) (q (q (w 0x1d7c3b98a330a66 0x1b9403280e08edf 0xbd417982710562 0x12fc28d85109467) (w 0x112c2ad859d06a2 0x188c46486bb120a 0x17845194a358c42 0x2ec3ae45e1820e)) (q (w 0x28ce1798a330572 0x227c12c8a2d12f5 0x1b9403289bb0eba 0x17843928a330232) (w 0x16c43bb875f0946 0x16e425e83bd0d86 0x14cc33288488bc3 0x23c435d846d0ab6)))) (q (q (q (w 0x1c142f08621146a 0x28ec1de81e90ede 0xc6c3b0876b097a 0x14143b9848f0eda) (w 0x1ddc2b285b90792 0xbca2f0c7750b62 0x11bc0988a3503d2 0x3dc3258705127a)) (q (w 0x1d7c3bb85650bc2 0x1dd41e485b90b62 0x231c2d041318ee6 0x17862b2846f0592) (w 0x6fc297464b8226 0x1dbe28885190ccb 0x100451283970986 0x27dc13889f4872f))) (q (q (w 0x1c92463c75f04b2 0x41c158875d0d56 0x1aae17a82ef113e 0x212425f832b1105) (w 0x1aac31086bb0ab6 0xe5c1e283e7118e 0x1b0c0f4864b0e0a 0xc6c25e8a3b077a)) (q (w 0x1d943b9848f0eda 0x15942dc875f0262 0x4c63ba85b10eee 0x50c31586770dc9) (w 0x17842d081e90d72 0x15943af846f0592 0x49c014439781ee 0x4c41cb8705027a))))) (q (q (q (q (w 0x1dd42dc85b10eee 0x2242098c68b0ee6 0x6140b943e7841a 0x1d6c12982571106) (w 0x1bc18e820d097e 0xfdc2af855b00ce 0x1a7c47886bb07f2 0x1ddc13885650b12)) (q (w 0x1dd42dc85b10ebe 0xf2421b86e50816 0xc6c09884250eca 0x99c34e41318eda) (w 0x1b4080886882e7 0x18dc340464b8832 0x1a760dc8677842e 0x13ee2f2867d09f5))) (q (q (w 0x117233ec4db0ab5 0x21fc34546ab86c2 0x188442680ee9123 0x22424fac2f5118f) (w 0x1db418d8a3b079e 0x4c60988767091e 0x235a247c46f145d 0x167a448c5210a3e)) (q (w 0xd843b74a2d920a 0x4c62da81308edf 0x28be055846f089d 0x1d7c0f486830dc9) (w 0x4f407b813f0272 0x28ce348865c8d07 0x11ae33c846b0c6d 0x246a51ac76d02c5)))) (q (q (q (w 0x94c4bd4a3b822e 0x12a251ec259041a 0x5942734a3f8722 0x8543ad4a4189de) (w 0x2042024a438eba 0x126424d831a948b 0x291e25f85608933 0x4741784a498a22)) (q (w 0x286e50d86e49497 0x101c526c04f0801 0x85e33f8216949f 0x157233fc11d1435) (w 0x13142724a1b82a2 0x16cc33f875e94a3 0x295619484ea94a7 0x116a120c241029d))) (q (q (w 0x22cc2554a579306 0x12aa52dc5a114b3 0x17cc0b34a5d917e 0x13b41a084e694bf) (w 0x283650684aa94c3 0x3b2531c2b71475 0x16c02b4a659186 0x29a6029845c94cf)) (q (w 0x268623f835f1342 0x161a535c05104a5 0x15427a4a6d8aa6 0x44c4ee875e89eb) (w 0x277636187050ebe 0x224413781f305dd 0x168c2d0856f0ada 0xb3c0cf82aa8adb)))))))) (q (q (q (q (q (q (q (w 0x29be25f855a8adf 0x293a19ec33d149d 0x9641784a718652 0x122c243831a94e7) (w 0x14641c3866494eb 0x17dc0cc46658a22 0x48c52b45f78bce 0x22cc2d14a57817a)) (q (w 0x11e416088b3895a 0x1d9420a86e494ef 0x29e607a808700f2 0x24f253dc17109cd) (w 0xc6a513c2f3144e 0x1392213c431084e 0x10e418d4a7d89fa 0xe044234439887e))) (q (q (w 0x29a422b484787d2 0x2a06294831a94ff 0x116a541c2b905e1 0x2a1e1e88a858182) (w 0x1dc2544c2b905e5 0x17c40b3477186be 0xa9c02882aa9517 0x1d7c0f48a88951b)) (q (w 0x2a4610f8256951f 0x4c211cc2390af1 0x27a2549c311062a 0x95214cc2b10532) (w 0x86451a4a9589c2 0x22412a825302da 0x165454a4a97833e 0x2a6603580ec952b)))) (q (q (q (w 0x29e254dc3810635 0x42c3828725017a 0x3dc2db875f022e 0x67c4aa82aa94f3) (w 0xa443af8a351452 0x29e42db82590516 0x19ba53cc7770b2e 0x2dc352466f86a2)) (q (w 0xfdc337844a8d4b 0x29fa337c8f11192 0xe7426f8a9d8cca 0x29fa198c3610662) (w 0xcac2724a9f908e 0x41408d8a029543 0x2a8e1f0887e9407 0x266a552c35b14fd))) (q (q (w 0x145c17a875d152e 0xedc1c181e9151e 0xcac1ae862b073a 0x12ac424868b0ce2) (w 0x1db421384350cfe 0x1dcc2058a390ec6 0xd7418d499b8ebe 0x199c50c84aa952f)) (q (w 0xc8a553c40b0cde 0x1714292863f0616 0x113c00380150617 0x2aa61fc83f70896) (w 0x12a433388f11192 0x14c42998aa7073e 0x1d844cd87650792 0x102c51c87630e86))))) (q (q (q (q (w 0x27724cdc75f0ee6 0x236c42383b7150e 0x12ac33888490c56 0x1db4213867f06b6) (w 0x16bc2058a390ec6 0x19fe2db875f0ee6 0x1b0c21f8a7514ad 0x47c37287050e4a)) (q (w 0x1db450181170216 0x29c06386b293bb 0xc741fb83c508be 0xd8454f86b3873a) (w 0x199c34585e311e2 0x1d944ee84ab0ce2 0x1d7c4cd87670cfe 0x16bc2db85930eee))) (q (q (w 0x28e43b1876d0816 0x21c4a1467f8ed2 0x27760df81a29337 0x17f252bc0870e49) (w 0x293a0fbc1f70bca 0x19041ac45fd8656 0x89c2b84a878c5e 0x28aa113c55b0ac2)) (q (w 0x15241d786330ad2 0x18d431d854502a2 0xda400a83590c8a 0x1d843b5844b089e) (w 0xfe4003830a8a8b 0x2122185c01507ee 0x19fc51c87630bfa 0x103400a8a868ad3)))) (q (q (q (w 0x19bc225844f0822 0x18411e46359192 0x1abc2d182b1127a 0x28d41b3821d0c6a) (w 0x146c0df81a30a5e 0xe7426f85110a32 0x1ddc3b187610ed6 0x25343ad463b8a0a)) (q (w 0xb1c2e3875d04be 0x15ac31c82f51512 0xeac2a886e50ba6 0x12b420884150a92) (w 0x1d0c3b0876b0956 0x24ac33486610c56 0xf2422588c90d5e 0xd7418d83d31432))) (q (q (w 0x16342c8863b06a2 0x1d8c3b684fd09fe 0xf242db875f1472 0xf4e3b985af0eee) (w 0x15ae17a82590b2d 0x16362ce85510ac6 0x188433386af095a 0x6fc29783670c6a)) (q (w 0x141428885190a36 0x29c10682988ba7 0x113c2b0851f0b46 0x232435d8635120a) (w 0x1d843b586670cd2 0x90214cc3c90ec6 0xbcc1fe85610452 0x23ac34882f51512)))))) (q (q (q (q (q (w 0x198432e85ff0c56 0x15141d585510c5e 0x12ac2568411081a 0x28642e984bf0532) (w 0x1d843b5839d063a 0x14141e48a390ec6 0x1632120c7730eee 0x19a435784ad0a92)) (q (w 0x198449588c90c56 0x9041a8844b1432 0x1dcc51c876307a6 0x16bc3bb85b70ebe) (w 0x90634584d70792 0x67c106852f1491 0xae43ae82ab0552 0xd9c28f85a30562))) (q (q (w 0x54208840d150e 0x112c22780a70616 0x23c446486bb120a 0x286425686670cd2) (w 0x1d8c3a187610ed6 0x135c1e487770ee6 0xe7c3b183990a0a 0x1d7c51c82410d16)) (q (w 0x1d9442485af0b6e 0x19fc3b487670ad2 0x21241e88a24802b 0x1c92120ca390ec6) (w 0xfd422f80f1018e 0xd8454e4299878a 0x29e412b8a428617 0x156c2b08563041a)))) (q (q (q (w 0x1b9414c83fd00ce 0x23c435d86b3082a 0x19c4333862b0bc6 0x1d8c1b0839d063a) (w 0x24f450042999472 0x15242a88a7f14ea 0x12fc2718299095a 0x286419383310616)) (q (w 0x1d8c3b68361073a 0x16dc3af87731472 0x9043b285af0eee 0xa6651387768483) (w 0xa642a582ed0b45 0x15aa14cc7771452 0x158c1dd84fd03d2 0xf8c1c0855b0636))) (q (q (w 0xa6422f845d078a 0x19a431586bb120a 0xe7c25686710cce 0x12fc2618a190482) (w 0x5434583610616 0x16bc2db87730ebe 0x1da451c87630eda 0x29d422e40158cfe)) (q (w 0x19c0788a568483 0x232422583c50812 0x12ac33886670bc6 0xd7443386e51406) (w 0x1db419588db06a2 0xa662058a390ec6 0xfe41fb80070645 0x16142a3859c800f))))) (q (q (q (q (w 0xf2455443318aca 0xf4e1928a4e8703 0xe7228fc3e91545 0x217c1984545864e) (w 0x12a4334866b120a 0x1d8c14c85fc8ad3 0x19c07842999472 0xf3439289e30ad7)) (q (w 0x1db41db80230636 0x102430f85ac8b1b 0x27dc4bd82b104a6 0x14a417a891b04b2) (w 0x1d7c2c683c303d2 0x18ac2f185b314a6 0x12a42b486710eee 0x17f42058847068a))) (q (q (w 0x1dcc00a87750eda 0xe7c51c87630656 0xa663b487670532 0x107c203807d0dc9) (w 0x153c17a45d38816 0xa6442445ff8b16 0x1da42e985688533 0xe7c19580150eea)) (q (w 0x1d8c14c836111b6 0x21fa2e9c7731472 0x13c512461f87a2 0x187c24288471146) (w 0x1d8c1b088db0eda 0x174c3bb461f9472 0xa6642482990c3e 0x174e2d98a190ebd)))) (q (q (q (w 0x12ac3b983310eee 0x19bc333869f0d5e 0x187e51c87630792 0x3fc255854913f5) (w 0x8c53a87250e0a 0x15a41d986c314fe 0x28e43b1876d0aca 0xd84534887e8c6b)) (q (w 0x1ddc31a87728c77 0xe74193863b090a 0x1db430f876706c2 0x187e3b28a390ec6) (w 0x9c43ae894d0dc9 0xbd4531825912f6 0x12341dd870503d2 0x1d7c50c863b090a))) (q (q (w 0x1db42b487770b66 0xe043b386710c56 0x12a433388f11192 0x1d0c28284d7073e) (w 0x1dcc51c87630ec2 0x253c42487650c3e 0x543ba87690532 0x17e02f8056802b)) (q (w 0x12aa14cc3491105 0x54345461f90d6 0x7b40f985c6802b 0x167435085848c6b) (w 0x15942b485490a9a 0x19164f687248ad3 0x3c233fc5590489 0xf2433746b380ea))))))) (q (q (q (q (q (q (w 0x21ae1bd89a48cdf 0x19c2451c35d0739 0x1d442c49ed90b6 0x23c4464838093ef) (w 0x15821c0c4ab0cce 0x2dc4f44a01841a 0x12ba501c0a713e6 0xe6c22c4a198826)) (q (w 0x289e230863a944b 0x1da400a84670ece 0x1ddc3458a390ec6 0x28ae31d868a9453) (w 0x28e43b18a270029 0x290e1e7845a946b 0x280a524c57507e1 0x22943ae875b043e))) (q (q (w 0xbca501c0ef112a 0x16b43af81e90562 0x14342ad85630b66 0xc6c1a48aa1097e) (w 0x21c4f183c507c2 0x1b9450187250046 0x236c2fe835d10ce 0x5423087690eda)) (q (w 0x143651c87631452 0x3a42218121116d 0xd142c6802912ae 0x1aec28685af0bfa) (w 0x19c4333862b0bc6 0x5423487050ee6 0x1d9c51c87630eca 0x2852286c7691452)))) (q (q (q (w 0x217c2a6858b04e2 0x1dd43728a030bbe 0xd74392842710ce 0x1b0c46d85fd0046) (w 0x143425789b9073e 0x1d8c3b287730eda 0x1da451487671472 0x12c4f1450d8d16)) (q (w 0x1d94286858d80a6 0x382286ca390ec6 0x1b944f9805b026a 0x8c3928a0301de) (w 0x14362868848916f 0x21244abc40b0bf9 0x1d942868a390ec6 0xa6614c84e48a1b))) (q (q (w 0x98c0a786a50d85 0x114c2b089b904d6 0x24ac347866b1116 0x194c32688eb0c56) (w 0x18b43188151000e 0x1dac31c862f0c06 0xf2451c87630ec2 0x162c0338a3c8c07)) (q (w 0x1aec42f83f90ac2 0x12fc333866b11e2 0xebc27b8883095e 0x16cc3af86030666) (w 0x141423184650eda 0x1dd41a8877309ae 0x28e43b1839d0b5e 0x28a43b3850d0792))))) (q (q (q (q (w 0x12ba301c769002a 0x16bc51446a5942e 0x8c32288b69117 0x18bc31880068c8b) (w 0x12fc5008252916f 0x9642d9888312f6 0x22dc19984f70b16 0xfe4033888b0eea)) (q (w 0x19ac47886bb10be 0x180c1cf84af0cce 0x28a43b0876b0eda 0x1da400a846308ca) (w 0x28e43b3850d0792 0x1b0a301c77309ae 0x178c33589b90c8a 0xc741fb865311d6))) (q (q (w 0x11a438284610c06 0x14341e48769002a 0x28a451c87630ece 0x194434a40158ee6) (w 0x1a2c00a88488c07 0x54445894e802b 0x28d43b4850d07e6 0x14361938a7c802b)) (q (w 0xfe200ac0150d15 0x174c3b146458792 0x28a400a87691472 0x174e1e483f6802b) (w 0x1da6154804701c1 0xac415c875d017e 0x22de1ae868a9117 0x94c00d805101bd)))) (q (q (q (w 0x1b9403d89d500b6 0x1db412c827112f6 0x23924a7c75f027a 0x222c4a788e58aca) (w 0x1dd42dc875f0eee 0xee425e840b0b6a 0x1d8c09e876d1526 0x174a445c0151472)) (q (w 0xd74478839d063a 0x15942c4868b0d3e 0x1b9421789d50eca 0x8c4a787250206) (w 0x16d43ba85b90ebe 0x2a4c1dc84bd0816 0x28e43b1813d0eda 0x28ac3b3494f802a))) (q (q (w 0x28e43b1888b129e 0xc9c424488b8eee 0x1a7c3578330929f 0x5454983b90cde) (w 0x27ce3b68a390ec6 0x1ac415882b913d1 0x294025804d04b2 0x1b9402d800d013a)) (q (w 0xf4c3b289f30832 0x4f451c87630aca 0x16e43af8767002a 0x11842da87750ee6) (w 0x120c24a81310962 0x27a63bb80151116 0x13bc22586a30b0d 0x253c1ce834f06a2)))))) (q (q (q (q (q (w 0x9643b285650792 0x3404e80a500fa 0x1c9408186e500b6 0x4c43b389e90046) (w 0x118424a84830962 0x16d43af87751116 0x2a4c1dc813d0b72 0x1db451c8763002a)) (q (w 0xf24434434f8eee 0x21407a46a380da 0x22de45b88da9117 0x1d8c54983b91356) (w 0x253e00a876d1472 0x220c1ce835d0989 0x25344bd49e9861e 0x2a3c17a875d04b2))) (q (q (w 0x13dc235497b8ebe 0x14c42c2833102a2 0x1a3c482869f0ab6 0xc742e9864d11e2) (w 0x135c2b2836713d2 0x9c443e43318792 0xcc44ea86e50232 0x102c424894f0eca)) (q (w 0x2a4c1dc87610ed6 0x1d7c3b68a390ec6 0x1dd42b287730b72 0x25ea1b3c0150b6a) (w 0xd4422586610c56 0x5454983b9073a 0x1dcc3b68a390ec6 0x11ae3b3875f131e)))) (q (q (q (w 0x1abc3ae82b90ad9 0x198446489bb0c56 0xd44083844b0e4a 0x2124193839d08d6) (w 0xf244f984190dca 0x4c419983d30eca 0xd9c25e8461092a 0xee43a187610ed6)) (q (w 0x1db451c87631526 0x1d7c4c787730d86 0x542da87750b72 0xd3e3bb834f0ece) (w 0x212420c85fd0ec9 0x28e43b185650b12 0x1d7c2da877504e2 0x189442f80150b72))) (q (q (w 0x12ec09c86830dca 0x1dd43b98777069e 0x28aa1a7c0150b6a 0x1d8c00a834f0906) (w 0x19bc3b2434f9472 0x2a4c1dc840b129e 0x21243b68a390ec6 0x29bc3324367802a)) (q (w 0x127c3b2837b0792 0x21241b384bd0bfa 0x168434586af0d76 0xee43b3846f072e) (w 0x1db451c87631526 0x1d7c49e87730e0a 0x1dd42b2834f0b72 0xd3e3bb80150b6a))))) (q (q (q (q (w 0x199409883270985 0x18ec1b0847f073a 0x2a4c1dc834f0d16 0x1db451c8763002a) (w 0xd3e10682508263 0x5600a85b10261 0x272a098c1010d45 0x1a1c1aa436780d6)) (q (w 0xe5e10a892286ab 0x11ae25585c90cd1 0x127e23c811514b5 0x113a1bfc37f003d) (w 0x15242d1456d8162 0x14d43c745c9895a 0x1b9a341c77f0cdf 0x42c08e872700f2))) (q (q (w 0xac415587788d87 0x1e34298878e8e4b 0x1e2c299878e8e87 0x1d8e23383808ebb) (w 0x1d6c3b3c5370f1d 0x1e4c233891a8ed7 0x12ba3b6c5af13a2 0x8aa3b9c27113da)) (q (w 0x5f40d9837307be 0x22ea067c0d1019e 0x42c38387270d86 0x1c920d9c0f7022e) (w 0x101a115c2f31512 0x11743c14373885e 0x2a221efc46108ce 0x19bc45c46c38c42)))) (q (q (q (w 0x14dc45c47258ece 0x9c43c847678a6a 0x1dde0d082ae8eeb 0x21f623388c11511) (w 0x1dfa45dc5370eb5 0x19b43c249238a6a 0x2242336c46908de 0x2a2249ec4f709f2)) (q (w 0x16e43c2494f93f2 0x46408d877b12f7 0x27a61b0878293a3 0x17124f9c5650f21) (w 0x8b42d04a018166 0x285616182f11407 0x7860f081e30b81 0x78e23389e907bd))) (q (q (w 0x3c44a280690845 0x17a431c85bd0caa 0x112c05a83d50c5e 0x1df4483865f08a2) (w 0x1c9439387870e8a 0x128c2dd857b0366 0xeac1d782eb0b32 0xf7e0d088ba87ab)) (q (w 0x18a4544822b0ef2 0xaaa1eac1b307aa 0xac43bc842387be 0x16ec0d9891b0eda) (w 0x17a617585990946 0x1de431583df0455 0xf54256887d0ce2 0x1e3c115c1b30bd2))))))))) (q (q (q (q (q (q (q (q (w 0xd843c1835103c6 0xaac158896483c7 0x10121eac669120a 0x1a43c086e710ce) (w 0x16f4078806700e6 0xf540d0875b03c2 0x1df43c481e3142a 0x18ac1ae87870e8a)) (q (w 0x19a448286710bc6 0x112c1e280b5014e 0xd444f280b70ef2 0xd843c186671192) (w 0x1e3a034c7250e4e 0x1a43bd82d10846 0x2ac05b87070ef2 0x1c9439389e5014e))) (q (q (w 0x23241b0878306a2 0xf7c3c740698cce 0x78e01286c483c3 0xf560f381f50eb6) (w 0x78415582b105e6 0x1dec3c786710c56 0x29c22841e18b66 0x1de4034879303c2)) (q (w 0x1e0c33388c91426 0x1c94393835106c2 0x29c1ea822a80d3 0x1e3c3bd879313ca) (w 0x1a43c885b70b5e 0x1e0c1a886671192 0x2d42e1406986c2 0x12b4465844c83c3)))) (q (q (q (w 0x1254248831a8457 0xacc13482f087ab 0xaac11882ae87bf 0x11363c481628847) (w 0x1e2a2f4c5650ab5 0xd843c6853914a2 0xd242338783073a 0x19bc3bf8345067e)) (q (w 0x8a40db82ca8cab 0xbd417988970066 0x18ac2f185d50c3a 0x119423486710c72) (w 0x26e41d981f508c6 0xd840d986c50f06 0xe74393877b004a 0x1d6c3c687250b66))) (q (q (w 0x1e4c3c785370a62 0x102c3c3877d0caa 0x1dfc1a2833f0666 0x1a425440338cde) (w 0x9436283b30212 0x14dc3b3875b0e4e 0x6dc1ce877e836f 0xd14205877f0f1e)) (q (w 0x131419f80330cde 0x1e2c19f834909ca 0x42403484aa836f 0x22e401287270d8a) (w 0xd1419f840b073a 0x1e34019866f0efe 0x6dc2a0875b0a72 0x9409886c48067))))) (q (q (q (q (w 0x14dc3b3875b0e4e 0xe741b087830f1e 0x1b9c3c087430efe 0xcc3c2843b0856) (w 0x102c19f83450cde 0x6de23489e68067 0xb2e4dc846700d1 0x27543c086a30dcd)) (q (w 0x10ee20587891356 0x29c28782dd0555 0x3bc38382990ef2 0x178c33685af112a) (w 0xb2c33880690f26 0x1e2c21d87851372 0x1c9c20587890a66 0x26f43c1839d0e4a))) (q (q (w 0x1e12034c78f0e86 0x274408486e713aa 0x1c94393878900d2 0x1b14012876a80d3) (w 0x1a618a868300d2 0x1a418d88a30d05 0x1a601987890e86 0xaaa165c0b70cb5)) (q (w 0x4c4373443b8342 0x1b1421284370f02 0x1a420583bd0772 0x1c9c337877f0f12) (w 0x22543bc41318e4a 0x19c448f85e3086f 0x14dc08489b90eb6 0xe0c1db878f0d8a)))) (q (q (q (w 0x102c3c4831b06f2 0x19bc3bf80690066 0xf0a1bcc7250e4e 0xde418a876b004a) (w 0x1a401981310f0a 0x18ea098c66f0efe 0x1dfc3c48069108e 0x4c43c140698cde)) (q (w 0x174a034c74300d2 0x1c9a098c66711e2 0x175608483798e4a 0x21ba30ec4670951) (w 0x26e40f146559206 0x23c433385370eb6 0xcac3c0840b0ba6 0xc743c785330f16))) (q (q (w 0x119c2b441e380d2 0x16cc3c887930cdb 0x78c0d9877b0b6e 0x1b120f1c40b0f1e) (w 0x1d6c48d802503ea 0x1c1c29b81b30592 0x122c3c787930ef6 0x29fc2d785b708c2)) (q (w 0xd84251840b0882 0x78c3c1851f0636 0x1992220c7890066 0xffc261887f11fa) (w 0xd8403484410656 0x78c3c1851f0636 0x1622019c7890066 0x275434f86e704e2)))))) (q (q (q (q (q (w 0x1e242e9833111e2 0xc7420587870efa 0x1e042dc877b0972 0x1e3c299878b0656) (w 0x16c43c9856500d2 0xcc3c285b50f22 0x1a431d878280d3 0xce01987850962)) (q (w 0x267a034c5070b3d 0xcc3a141e387d2 0x4c6098861c8067 0x139a198c06d1261) (w 0xae447243ff82d6 0x12e642f85848883 0xd8a019c0330d05 0xd8e28c851306fa))) (q (q (w 0x187639381050f09 0x1a8e17082df0899 0x1d9e071804501cd 0x7723b5c57d0b39) (w 0x71c00f476d82d6 0x19123c3c0df01c2 0x113245cc66711e2 0xc6a45dc289051a)) (q (w 0x1582465c8dd064e 0x131427648dd8d76 0x240e08a870291fb 0x116a498c48508b5) (w 0x15724a2c31b07d2 0x158c2cb499f842a 0x13bc0b2897493a3 0xba24bac4e509da)))) (q (q (q (w 0x284e0e089e98462 0x117c22e83e31535 0x285e143825287c7 0x9524a2c9a91289) (w 0x6240b84a2982de 0x90a0c4c4e509da 0x4743794a35842a 0x28f62c680f49473)) (q (w 0x293e15b811305e5 0x1442490c9210539 0x3d24eec51913ba 0xd242754a51810e) (w 0x295e19584ec94a7 0x146252dc32b0311 0x256c2af4a6386c2 0x29be10a855e94d3))) (q (q (w 0x29e61a8851b0a2d 0x133c2688aa1103d 0x2a3e19584ea94fb 0x2a4e1a48341080d) (w 0x2a6e31088e30485 0x14ba2d4c5a90471 0x15942c34a9d8392 0x10141948944953f)) (q (w 0x2a8e1e889458812 0x10124e9c4c313a5 0x13b2553c3cd07d2 0x1a842cf4aa98736) (w 0x83c15d829a8d43 0x144c1be85189557 0x2abe03a83f8955b 0x1edc39581090d91))))) (q (q (q (q (w 0x26761af899c9563 0x1e6439780a90e1d 0x1cf4054871c9567 0x11e42554ab58f52) (w 0x2ae603a89ca956f 0x2ab42898a9d0555 0x2aee06482ae953b 0x1a5255ec0c71229)) (q (w 0x66c5464abf917a 0x2b0e39b81629583 0x161a562c4670b9d 0x1eec0b146a18d42) (w 0x2b263468964958f 0xf24565c565091d 0x187e30f8588959b 0x222a567ca610659))) (q (q (w 0xa9a568c25700a2 0x6140ee4ad3846a 0xc742764ad58316 0x2b6616d8a8c95af) (w 0x14ae0ce852b0a25 0x1f9a569c22f15a5 0x1c8256dc3a70766 0x294256ec46708d2)) (q (w 0x16e43cf4adf8172 0x29460628a5095c3 0xaba571c46713cd 0x16545504ae580aa) (w 0xf3418d4ae78bfa 0x1c4c23c880c95d3 0x159436f4add95ba 0x2bb602682a895d7)))) (q (q (q (w 0x1912577c04d0549 0x874152464f8c9e 0x7e40fe8163059a 0x6841b142a583b2) (w 0x2bc60d0851886c7 0x2bce18984d11421 0x2b744a94af5899e 0x117c02a82a892a7)) (q (w 0x16cc3c94af78196 0xefc1e0831a95f3 0x2bf61d284ac95f7 0x50457fc00d0139) (w 0x2c0e061845a9603 0x64c582c3490a05 0x119c39945958b2a 0x14cc4f18738960f))) (q (q (w 0x139a584c73d121e 0x10640b94b0b89fe 0xee423e8a7e82e7 0x2c361b08737137a) (w 0x2c3e20984190de9 0x2c3c37f84151031 0x1fbc20f86f0961f 0x2c4e20f86e29623)) (q (w 0x114a568c08515a1 0x2c443fd4b158792 0x10543ec4b0f961e 0x1a342cf4b118dde) (w 0x2c5e02682508d1b 0xd1c0074b1984aa 0xb8416f8ac29637 0x19143018560963b))))))) (q (q (q (q (q (q (w 0x3e454c46038792 0x118422d89529533 0x191e2fd8646963f 0x101c0518343001d) (w 0x1b0408f87348147 0x6844eb489b9136 0xadc08b88d493af 0x78e21581e29643)) (q (w 0x1402215c3ed0b51 0x9fc45d450189a2 0x226e44d8ab08b53 0x2a1a19ec3450679) (w 0x132c44848bb860a 0x24f6264893c9123 0x1c82279c4c909e5 0x58a543c81b01fe))) (q (q (w 0x118422d4ab18f46 0x9f413b81629647 0xcb42628a60964b 0x29dc3fe48fd91fa) (w 0x1312593c7110fde 0x8c41294b29833a 0x2cb605c888a9657 0x140a597c1110e15)) (q (w 0x2c92598c4e714c2 0x9ca599c4cf1652 0x210a139c5e50c1e 0x222a278c83709e2) (w 0x2592307c08514d6 0x1fc07a4a6b91a2 0x2cde0b68b18966b 0x1f7259cc1a30a25)))) (q (q (q (w 0x25c21d4c6d30752 0xb044b24b3b8b66 0x144c556852e967b 0x2d064158162967f) (w 0x1fba567cacf09d9 0x2cc25a1c7ff0c8a 0x15943fe4b45898a 0x2d262dc8816968f)) (q (w 0x16825a5c1a11519 0x58a468ca2f11a2 0xaa25a6c2cf059a 0x20c1294b4f8096) (w 0x2d4e1e4855a96a3 0x2c925aac4951355 0x133c0b14b57899e 0x86610c816296b3))) (q (q (w 0x21021f2c3e50af1 0xfac2b94b5b8aca 0xaac16c821887d7 0x12c1574b5d855e) (w 0x102419f89a496bf 0x10643224b61880a 0x2cfc0e2851296c7 0x2d9e044825296cb)) (q (w 0x8625b4c16f04a1 0x2dae129825502da 0x6845b6c1fd0ed9 0x2dc60458a2896df) (w 0x2d62346c68d0ab9 0xaa25b9cad315aa 0x14d44934b7585ae 0x1bdc0b149278a6e))))) (q (q (q (q (w 0xf1453482a096ef 0x115e22e8457014e 0x58a534c82302c5 0x2a43894b798fc2) (w 0x65c0ee4b7b816e 0x1ac3784b7d82ca 0x2dc3814b7f80ea 0x1b43cd4b818162)) (q (w 0x1e025c1c6e90e52 0x2e165bf86e700da 0x2e1e08081050da5 0x58a5c4c41f0951) (w 0x207c0b14b8b9022 0x16c42da8572971b 0x2e4603a8246971f 0x23da5c9c0a91531))) (q (q (w 0x79c1794b9580ea 0x98408182f0972f 0xa7400981989733 0xe2c2974b9b8536) (w 0x2e763288b428717 0x29ba0f2c1e510b9 0x111c2d04a6f8792 0x1a3c482829d0abe)) (q (w 0x25bc5cd44478c2a 0x14c42a581ed0b3e 0x7a43e04b9f8572 0x92c0ee41e99322) (w 0x11bc4684991854e 0x13420248d18592 0x5744d64ba180aa 0x1fec5878772935b)))) (q (q (q (w 0x161a3b9c6f10fde 0x11c431b4ba3968e 0x292e1388a4a974b 0x14445d3c3610fd9) (w 0x167c2d0851b08ce 0xb0c4c34ba98aca 0x2eae5a5879a930f 0x1b3a5d6c2b10572)) (q (w 0x42c08f87310042 0x2ec629987f8975f 0x2a32576caed01e9 0x6842898b3f0392) (w 0x16cc5d187fa9767 0x11d423886389747 0x171c1378586976b 0x167c10985470a42))) (q (q (w 0x1894482844710be 0x84e2b282b90c46 0x23e4223c16f1631 0x1fb4109889f04b2) (w 0x12fc3a687f10616 0x1fdc2cc82eb0fea 0x1fec5d881510cf6 0x14d43ec879b0b6a)) (q (w 0x65c59f42138ff2 0x2e6c14d81a9176f 0x2eee29b87649773 0x2eea109c7f90426) (w 0x12fc1098bbd9766 0x84e3fc87f70b32 0xc2c2d084670fd9 0x2ee42cc84bf0aae)))))) (q (q (q (q (q (w 0x1fe429a85370fb2 0x17ec3fb8599097e 0x155e5d881510cf6 0x2e924f8c41d13e1) (w 0x24142ab4ba588ea 0x1fbc310862310ee 0x14dc3fc45578572 0x2a245d78bbf8eca)) (q (w 0x1e6c10987ef0aae 0x166425f8bb28427 0x84e5df82130fee 0x42c37889170e61) (w 0x22825dfc0f7023a 0x18d42b2826b14da 0x155c2da87f90ff6 0x54433d874d0fe2))) (q (q (w 0x188c48282131762 0x1d922abc62510be 0x1e6c3fc8bb303ce 0x166425f855714db) (w 0x2e7a2abc2130fee 0x2ebc178822d044a 0x1fe40f386350eca 0x1d343f885b50fde)) (q (w 0x1e02112c2b90bf6 0x2aac273820d1132 0x242c2e8816b1772 0x161c0cb819d0d52) (w 0x12fc28d85530a26 0x17ec3fb85990fea 0x1d945d881510cf6 0x1e0244cc2230ff2)))) (q (q (q (w 0x17444578bb9041e 0x228435086b909de 0x18d42b2826b1132 0x12fc3a687f10ff2) (w 0x17ec3fb85990fea 0x155c11287fb0572 0x2ec40a8867b0426 0x79c3fc42258eca)) (q (w 0x12fc5368213044a 0x84e10987f70b32 0x84c112c5310ff1 0x24604884208427) (w 0x2fc210c21d0551 0x1a8658b8a288aaf 0x22bc0b78b310326 0x2ec43fa84bf1133))) (q (q (w 0xdd431b4a6d8b5e 0x12bc256841b083a 0x54c0b34b9f8a92 0x85451a80051736) (w 0x54e43b88e312ee 0x29b447c8781039e 0x84c3fe85af05d6 0x54433d85fb0bea)) (q (w 0x23e417a86211762 0x2ebc2d782eb14da 0x84c3fe85b10fde 0x2f060b28a349737) (w 0xacc2e381771662 0x18844718b9b056a 0x12fc3a687f105ea 0x16c43f78baf0fea))))) (q (q (q (q (w 0xbac53688f90f02 0x19ec10987fd0b5e 0x59a5cdcbb102a2 0x22741228005800a) (w 0x83c178862111c6 0x2e6c0f986350566 0x1fc40a8867b0bea 0x1fec3fc8bb10e9a)) (q (w 0x16c43f78baf039e 0xbac53688f90f02 0x14c410987fd0b5e 0x1fe45dd879b0ff2) (w 0x144c2d28a8c841f 0x1ff425f85f58342 0x83c3fc8bbb0426 0x83e3fc85310fee))) (q (q (w 0x9c36781090e61 0x28d43c04213804a 0x1fba536c16502de 0x14dc3b28b9b8426) (w 0x1fe42dc85350fb2 0x1fb25e1c20f0f66 0x1cc43328a7f112a 0x16cc27680270736)) (q (w 0x2f1625f8bb10fea 0x238c4268bc314da 0x14d43ec85310fee 0x1ecc3fc85370eca) (w 0x29b65d887f5041e 0x171c15f82151771 0x5bc3c0826504ba 0x1ecc2dc8b9a9773)))) (q (q (q (w 0x2f125cdc765041e 0x17ec5368b9b1772 0x5443b287d90cf6 0x14c429b85350fee) (w 0x1d343f8884d10ee 0x1fe45d887f5097e 0x16cc3fe85b70ff6 0x12a22fdc20f0f66)) (q (w 0x151c5d2876b8ed6 0x19e454f84f70a9a 0x139a536c53102a2 0x29b254fc4ef1782) (w 0x1fbc5d887f10f92 0x16dc3fd87f90b72 0x83c3d985b30ffa 0x17ec357869f0cce))) (q (q (w 0x2e7c1d9855494db 0x13bc01282130d9e 0x12fc3f887c909ce 0x16e43f78bb10fea) (w 0x1a2433385b70ff6 0x14d43ec85370eca 0xebc2aa4b9b8ff2 0x168c2cf8ba50afe)) (q (w 0x171a1d7c2bf0a42 0x1d92290c26504ba 0x1fd429b8b9b02de 0x14843c087f91762) (w 0x54433c867b075e 0x2ec43a687f10f92 0x16cc3fe85b90fde 0x1ecc2db87fb0ff2)))))))) (q (q (q (q (q (q (q (w 0x17ec3578689041e 0xebe3fc853114da 0x16cc25f8bbd0fed 0x1e6c10787b30ff2) (w 0x2e8a112c225075e 0x9436743af8b6e 0x5f42e381ef0aff 0x1a7c35788a1075e)) (q (w 0x19ec5d9879b0bf6 0x1fdc0a887650fb2 0x152c2a785370a6a 0x12fc3a687f10a62) (w 0x1fe42d987fd1762 0x83c3d985b70ff6 0x164458c41ef844a 0x1fd4457820f82de))) (q (q (w 0x14c43fb42258a66 0x17ee29987f4875f 0x2e9a112c2251132 0x146c2a4851110fa) (w 0x1fb2344c5350fb2 0x1a242d184670616 0x1ff43cd85350fb2 0x2eb41798623120a)) (q (w 0x2ebc2d787fd1766 0x1a261d785b50fde 0x224428981971555 0x13dc27c851b07b6) (w 0x161c2cf85a10b12 0x21dc482885f168e 0xbbc31086230c4a 0x1f245d98bad0f36)))) (q (q (q (w 0x1a243fd87810e9a 0x54a450c3af0b32 0x158c23085ad0562 0x161c25685f30bf2) (w 0x14cc2a38549173e 0x6843cd81538a36 0x1fc43e4851b0a26 0x189442f8621039e)) (q (w 0x2ebc17a8629117a 0x1fdc3fe85b10fde 0x15fe1d9857e8ac7 0x2a7c29a87d90aaa) (w 0x189c2e6862111c6 0x14cc3fa8baf05ea 0x17cc2fa879a8be7 0x158c3fb85b10fde))) (q (q (w 0x23e445085310ffa 0x8943c086890ff6 0x30c35542258f66 0x17ce05c89148ac7) (w 0x156a112c2251775 0x11842cd887f078a 0x152443e84ad0fda 0x22f429a87d903de)) (q (w 0x1fb22cdca890c52 0x17d623084670c76 0x188c482859b0b46 0x1aec3cd82b91512) (w 0x1dda2fcc5350fb2 0x1a2610f8a910096 0x167a2fccbaf0bf1 0x1aae482885f146e))))) (q (q (q (q (w 0x228617786230c4a 0x1574106825104b2 0x1fbc2da87fb168e 0x7bc3fe82b90bf2) (w 0x14cc3fa816f0d76 0xa0c5ac45f98f36 0xa6c106825104f2 0x28de0d482b5035e)) (q (w 0x12b434083750a4d 0x1a82293c549173e 0x18ac340c2f504b2 0x1dcc51b85270ce2) (w 0x1e6c3f887c90a92 0x1fbc5d787fb0d12 0x1fdc29987f502de 0x83403d82568a4f))) (q (q (w 0x1dcc257857d0aba 0x1fec0b781ef0aaa 0x189c2e687ef175e 0x15fc3408629117a) (w 0x16bc3f78baf0a4e 0x1a242fc85990b62 0x14d43fa87d902de 0x1fdc35d88770a66)) (q (w 0x161c1eb893c8a4f 0x241442f89650b3e 0xf5e17786230c4a 0x1fb2293c5270ec9) (w 0x168c230846710fe 0x166c5448623120a 0x1fec2da87ef175e 0x15842ae83c5168e)))) (q (q (q (w 0x1f640f782b9042a 0x21ba2cdc7fd0a6a 0x11c45e80a10816 0x82c3bb8629031a) (w 0x2e1405382f316e6 0xecc15881c100ce 0x1b3c54680f101de 0x77401380250e62)) (q (w 0x68429a87d9044a 0x1c422fcc7b3175e 0x119c23c87ed0ac6 0xac4546456388c2) (w 0x19c431582f30d03 0x2ebc2b1857f095a 0x68429a87d90f66 0xa9c15888a08d43))) (q (q (w 0x23e45a3855d041a 0x1a843f785b50ff6 0x1ff42cd879b0342 0x1e0435d87b303de) (w 0x12bc2be85548b37 0x1a860cb82a08afb 0x54c2ae857f0af9 0x7bc3f887c9042a)) (q (w 0x14d43ec87650d76 0x16bc3fd85b10fde 0xb6c16b890a82a7 0x5ac44e820d054e) (w 0x1e6c0d085f902ca 0x217c2e688bd02a6 0xbd431286270c52 0x1fbc3fd88f9175e)))))) (q (q (q (q (q (w 0x1fd42cd85b10b5e 0x1fdc471884d0a66 0x89429387810eca 0x2d1c4cf41538f66) (w 0xa9c15883d68a4f 0x156c2ae820d0422 0x7bc3a687c9168e 0x14dc0a942118ffa)) (q (w 0xf5e28284c482a7 0x1d920a9c22502a6 0x14cc29b87f5088e 0x16d42cdc8f90afb) (w 0x18843d9889f04b2 0x2eea2fcc7fd02a6 0x2a242fc87ef175e 0x1ff40a986210f66))) (q (q (w 0x158c2bf84ac8bf3 0x1d9429a87d9177e 0x5bc34445638a6e 0xf6c04882448aff) (w 0x171c2ce820d0cae 0x151c27b860d054e 0xac416182c709f2 0xbd42c385890d2e)) (q (w 0x1e0447c821105de 0x16d43fd8b470afe 0x1d940d085630fde 0x1fc429985370fea) (w 0x199c31087b30e9a 0x1ff40a986af0d3e 0x2463fb85f90f36 0x2ebc17a82590b35)))) (q (q (q (w 0x18843d985370eca 0x16bc2d887ef02a6 0x24611283d70122 0x54e29a80250fb1) (w 0x79c3b281f50d9e 0xcb2048c7b30122 0x84653084ed004a 0x5045d482b10601)) (q (w 0x96437887f70fb2 0x28d430d85310a6a 0x1aec306869f0d5e 0x7bc5a385270d2e) (w 0x16dc3fd85b90fde 0x1e0404885b30ffa 0x59404885b71132 0x2ecc1d742118422))) (q (q (w 0x2442d982110f36 0xb0e23384ac844b 0xc2c34a8ac50fd9 0x84c3fe81ef0a4e) (w 0x16cc163c5350fb2 0x16dc44c87810ff6 0x1fd411286cf0766 0x2442dc87ef0a66)) (q (w 0x14c43fb8bb30f36 0xeba112c0910b66 0x7f459881d716ca 0x16dc29987f5044a) (w 0x2a32112c0910b66 0xf5e0d08b6f169a 0x2c6227bc5350fb1 0x118422b44f9964a))))) (q (q (q (q (w 0x22f444a84ad0fda 0x85434b86950bc6 0x1cc427c87810a4e 0x67428780270426) (w 0x7bc3f981dd032e 0x1fec5a385b90fde 0x115e3cd85b30b6e 0x10742c188910aa9)) (q (w 0x84c25684af08e2 0x22f451a826504ba 0x1a4c34a860d0b9a 0x5bc3c085270d2e) (w 0x1d343e4845702ca 0x1fec2d987fd03de 0x1fcc1eb879b0b6e 0x13dc2dc87ef0766))) (q (q (w 0x89404881530d9e 0x2afc2ae4153875e 0x22f42fa84ac89ef 0x1e0410985270d2a) (w 0x1fbc1d981ef0afa 0x16e429a87d90ffa 0xbf42db87fb0b66 0x2eac04882010d9e)) (q (w 0xebc0a9809105f2 0xb1a0a9c2250986 0x8443c086cf0766 0x1fec2dc87ef1132) (w 0x77c1eb879b0b6e 0x2442d987f302a6 0xc0412c8a348423 0x1a3409b860d0562)))) (q (q (q (w 0x149c10a8b0f0d2e 0x84c3c08b270d4a 0x1f6422b816502de 0x152c2a8854f0a6a) (w 0x1ff42dc87ef03de 0x1fcc0ef83d70f36 0x16cc2db87fb168e 0xebc0a980910422)) (q (w 0x188a048cbbb0bf6 0x9641a74153945a 0x2443fc41ef82de 0x846287845e8123) (w 0x85a109c16b1615 0x2e940aa42178bce 0xb1e23f8aa4844b 0x16f2161c3b30585))) (q (q (w 0x271c14e434f80e2 0x15b21d7c2c10152 0xf642b843d788d2 0x115e2f785c087b3) (w 0x11fe31088771249 0x54224fc2c1093d 0xf642b044f98c5a 0x18b434d81510aba)) (q (w 0x1cc21ecc5c10b8e 0x71428b4527970a 0xf9c14e41bb8376 0x1884426887710b2) (w 0x2820e2c0b705e6 0x5a458c43e7801a 0x158e1a3809c8aab 0x15c623389bf1129))))))) (q (q (q (q (q (q (w 0x20c22bec5650e41 0x166e4498583928e 0x202a2dec2630e0d 0xba22e6c84308ce) (w 0x17d615482af037a 0xff22fcc5650d61 0x18e230dc303060e 0x189e208840d075a)) (q (w 0x97c32bc1f105e9 0x1d44f58a0a8d13 0x1a4e23385a08d1b 0x1aca296c52d0a2d) (w 0xe8c32c469b937e 0x202232cc31f0822 0x14c43f346a58a62 0x15a439e46cf8a76))) (q (q (w 0x1d361a6800e8de3 0x2b6c36683a50db5 0x284429f881e8ecb 0x133c18984d10fc2) (w 0xecc209883e8ee7 0x13aa3c0c4ad0956 0x119c32747fd89fe 0x25e43ba86e69123)) (q (w 0x25e44c986ea8eeb 0x2e1403786e29143 0x1b407848f987e6 0x1ab423489be927b) (w 0x2a0454b85108d5b 0xb6c16b8b8a928f 0xc8e31e832292f3 0x1aca31ec5370e79)))) (q (q (q (w 0x14dc3f3499391da 0x98c362499f8a86 0x119c36849eb8dba 0x2c1c3a04a118dbe) (w 0x1c741648840945b 0x1c740558808946f 0x11dc239863894db 0x1a6c01944738b8a)) (q (w 0x75415044778816 0x744179469b8492 0x213430a8621053e 0x2dc44a81d18bba) (w 0x13242c24a818572 0x1d43c14a97899a 0x171c31347ed8fda 0x16841b8869c8c4f))) (q (q (w 0x74c30443718b3a 0x221c51b41d38bbe 0x119c420459d85e2 0x1a7600d80de8c13) (w 0x1afa443c3ed01c1 0x162a54fc117023e 0x1c7a552c2630826 0x98c3f445bd8b7a)) (q (w 0x98c5a04aab8efe 0x45c3874abf889a 0x8541e48560958b 0x1f4c46b4adb897e) (w 0x259246bc755104a 0x201a583c8770d5e 0x37a585c83d08ce 0x2482592c2e5038e))))) (q (q (q (q (w 0x242413a4921842a 0x2c9e07f870a9213 0xf2432280eb089d 0x3fc08486be81d7) (w 0x2a1e5438740968f 0x240e5a389030d81 0x277a5a3c4d302c5 0x134c59c4b9b81fe)) (q (w 0x2e8e08486d4973f 0x1a6a5d3c0fb0e29 0x17742ef86150b96 0x1ab607f86ac8d37) (w 0x1f022b8c1090ae1 0x1baa5d4c6fd023a 0x1b8a5d5c10b020a 0x1b825d6c10b023a))) (q (q (w 0x1c0a5d7c10501fe 0x2ebe5d786e30222 0x27625d8c82702c5 0x1fa24ecc93d074a) (w 0x58a5dcc6ef083e 0x1b540b14bbb9006 0x210423c871c8dab 0x2efe1018bb0977b)) (q (w 0x2f06084811b0dc5 0x2f0436081050d79 0x1bf4088871c9783 0x2ee05d82aa9787) (w 0x26fe23389bf10b1 0xc025e2c5b71681 0x28aa5e3c13b0406 0x28ae4cf8461039e)))) (q (q (q (w 0x12ac33885e31279 0x1cfa49ec63d1456 0x24f408285b70de2 0x276442046f19456) (w 0x210249ec1050fd6 0x1bc637889d98a6e 0x28ae17082df1775 0x26fe3cc89bf0fb5)) (q (w 0x1bc423385371011 0x24f42a189be9793 0x1b420a81050de2 0x1d545e48380927b) (w 0x41442088090fa6 0x24f41c684150de2 0x1bc629b853d0a82 0x24f632288ed10b1))) (q (q (w 0x2d3a378c5b30de1 0x2d6410c8b6b059a 0xb3c57b49bf899e 0x2bda4dfc361137e) (w 0xc2c26189bf05ee 0x73c4cf868b06c2 0x1f3c3b146f18de2 0x1d8e40288370ea2)) (q (w 0x21044dfc8911011 0x1bc45e5c5371793 0x16cc0368415020a 0x2f3659b84c28de3) (w 0x73c4cf830b0d15 0x2f2c378827d179a 0x16cc0368415020a 0x2f2e05b89e68de3)))))) (q (q (w 0x20325e3c2e1178d 0x101a5e6c7ad016e 0xc542214bcf8532 0x17ee2fd87f897a3) (w 0x2f3e1958a7d179d 0x29f414c8a711105 0x242441c4d70656 0x2f563788bd38112)) (q (w 0x26f440480b715c5 0xf1420383e110ca 0x1ea442b89e30656 0x128c29b899f1082) (w 0x1bc40488105011e 0x571cbd50b6e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950939722104838),(2,10847144907794660253719),(3,846849518089030855946956030024),(8,515043509127709532471063355532),(10,1425454),(25,14564114486),(47,7859258829188887683222),(52,14020088509751536091179),(72,1753174),(81,534855083523247076908274466960),(93,846779545692659869),(103,212523165492200682788326650029407069528578917757329434),(117,856757873737670986537629917215),(152,37782510941183411804045382),(167,1378133375436881971),(168,194620672491619),(169,1445724207648178236),(170,14905419600110310195234),(179,10847144907794660253702),(185,4464634531228745654297),(196,1040455772025569454),(204,10994736874783114616842),(210,1053945129088696474),(217,819708462857895969),(219,29319808829438021958082586),(221,129206173704365),(226,3732416480631746550397719739105311),(232,86742825904327641916506138),(233,10588683330128273858582),(240,122407096840658888262115334),(241,8412728729038447386839),(242,19647110815760756311769105),(244,864786795630829615),(247,1040432130981044275),(251,2271877479334687806636249575604240),(263,1121524415823536303),(264,8670992152169519866010),(265,1121523315976298665),(267,2271899778577775211286597128749090),(268,8412557571359201657000),(274,20771215915288153484462606280588328994),(275,112443752373287389384835154),(277,240188176272891670371462545434),(284,138554908508349),(288,8412701696994047139994),(313,2028399433919380983149711151349784),(332,9150625517433354133702),(338,8412584595155854942362),(353,106390084321065885076029457),(355,123709756661965),(357,29319808829436374502596625),(361,1139516821147566234),(389,1135036313882026191),(390,14794739153262386675778),(401,14462706763836066160646),(407,1035946125889749142),(408,3247018808625517027353),(414,14430118089),(423,117570471175457090184601610),(426,309517351944682983435171766298),(428,12175328513094859710474),(433,8670987648019868377263),(434,1053962723422486682),(435,2066283061724913590297),(440,517249969260297448407461202620828797698114),(441,1013428126947156118),(444,12214255646),(447,111611974123661),(448,144296673199045706213600313230392679481376),(453,138554371309709),(459,2213875031462281166870),(468,8265069165717538734161),(471,4611951758295341195293),(476,1026944424327389391),(485,68916704768358342830153928),(489,118761685901513),(490,1026944424931295389),(491,12765583798204147130397),(492,503638508511075218679651362702857299361826),(495,11806208973589042167833),(497,8412701700842472407194),(498,138554908500148),(499,65289410679054060817121425),(501,138555110105305),(511,1044962122311000233),(513,8412683686993852940441),(519,122408203798455938494070850),(528,103366643851418),(529,102816485294234),(531,1121521666105204940),(533,16443482301),(539,86445059110946569529327647),(540,1121521666105114777),(541,1058449279075868826),(544,37783396371375504717447200),(547,127005942538415),(550,819754099772031030),(555,10884029392041627942946),(565,37783396411922746716946464),(569,2028481148842970340611067096416262),(571,65590940765836210233147423),(575,1445688469694636058),(578,1139536064883155144),(580,1139539913039519898),(583,4612208486017445355549),(585,1139536065151606984),(588,1139536064882999453),(591,37783211944479808651763729),(601,68010157995616555272192150),(604,1896081971361939544),(608,14430150809),(609,1884387),(610,1917155),(632,9298276032309361516649),(633,2454431560583041301546289728946210),(634,128657021952174),(635,194071587733554),(636,213862125977699),(637,2271889873848535090615370251567138),(640,128108541313191),(641,136355079848104),(646,1121523315976560841),(650,8670987641972487217325),(654,14020088508102268911676),(655,1058466323519676623),(656,123617129618052973334986786),(658,32039412254177977467748358),(659,7896026205551489368087),(661,1139539913509036205),(662,1058458625931321514),(663,138554371571884),(674,1040445877025063113),(682,101167352111273),(683,103366643851421),(689,65289705903524282327285908),(692,4612231016111217016920),(693,157240296472607),(694,12765561280206010277917),(695,1058452027854921882),(696,37782510941183409924595729),(697,138555110105300),(698,138555110105268),(699,136355885252788),(700,138554908508340),(702,1134992876125462556),(703,1058472918575931567),(705,15705358442),(710,127008023109787),(714,15638143161),(717,1917158),(718,96723363430780763346690080),(724,869296444452053046),(725,9335110971469111836861),(734,9150404801458388541468),(735,1666400589724663858),(736,14315123789751604543522),(737,1823994135250550790),(738,1842008533760032774),(739,15089887040847405711394),(740,940940819941210074808477777952),(741,3449143),(742,9298276025712023183453),(743,1932097572630560800),(744,3547451),(745,1540281106246066246),(746,819708462119526417),(747,3514649),(748,3416349),(749,3121439),(752,37783396384886302861164573),(753,3547423),(754,14499591230488700059682),(755,14647165183078376472610),(756,1666400589724794962),(757,14610325767817192390702),(758,120960977158295),(759,3186983),(761,87971601817753),(762,76169411027718040785748122),(763,2150183021712667094620374800023562),(764,37783396389389903294038048),(765,15436791894),(766,127008090284239),(767,931027628072796158036596424736),(769,3615971714397513334806),(770,1445687919737495574),(772,1134968685258842203),(774,3547447),(775,101167351988383),(777,19647258443769736931311642),(778,3416379),(781,188022327369750),(782,8264961087019103297561),(783,36574286124867380446691360),(787,136129065463174158265326177157794008154129),(789,3547457),(790,3187043),(791,14315123807345938333762),(792,3187015),(793,14647165200672710262850),(794,123616834470152191827386402),(795,14942313105852063088706),(796,15052993570294320398402),(797,129207382008015),(798,10603585566),(800,3187019),(801,3285347),(802,1540281106246066198),(803,2711851),(804,3383631),(805,4464503924087350042641),(807,29319845736440270485192726),(808,3514711),(810,12654903332112488210463),(811,11806208971938969419793),(812,3579060206902842753046),(813,3579064710499651502097),(815,3514715),(818,1135036313882042570),(822,4612231016111217008728),(823,12214460470),(825,11585118278274758623261),(826,11806208973589243494429),(827,2271899778577775247328590166507564),(830,1666395640714379335),(831,11437508292489815449622),(832,12550750269),(833,13825916982),(834,1950094376806252576),(835,190767415156762),(836,11806208971389213605905),(837,1917102),(838,26296202859679909463449626),(839,3416435),(840,3449203),(841,14020088509750865256508),(845,86742604520875811462660118),(846,66498483964537087903039633),(848,1414224295198343194),(849,7121294492848293650486),(850,14630608986),(853,1042471548207216034318083653688),(854,29319808829440772280672285),(856,37783211921949166198521888),(857,1288077325875019807),(861,3383667),(865,15200680102428179562528),(871,1687659),(874,810742502202146832),(888,477900169350012179683788185625),(914,12215115830),(929,15704965174),(934,128104380104841),(942,15436529718),(945,41875347361207587306885706380728713248),(946,113259362132049),(947,990895282853224588),(948,8117414171977224265882),(949,7708187196958688130282974519984208),(950,1040428282691272873),(951,9298217483321558556876),(952,1139539913509396685),(953,15369683150),(954,1116992773347090489),(955,1058448728716075162),(960,106394622148047674540294161),(963,66498447071048940483936400),(1009,15436726385),(1014,8043744286519219970071),(1022,1121523314097201318),(1058,15435964432),(1059,125359158403281),(1060,1884334),(1061,1425511),(1062,3383583),(1063,2629919),(1064,1445673074652561430),(1065,9150621011629736509529),(1066,9150593972441799458873),(1067,1117015863091658841),(1068,10551947470165694996502),(1069,1950094376537817120),(1070,2398328957551801262102),(1071,3449209),(1072,36573843362462369216593952),(1073,8264979067335235330075),(1074,9150593986187708997784),(1075,1026940026482163865),(1076,3247018815222586794006),(1077,1026942225639629000),(1078,36574286124865180886564896),(1079,12986944725439260139551),(1080,8486484160886587252763),(1081,2892063),(1082,3088695),(1083,3383611),(1084,2892091),(1085,711647912471961630),(1086,309514329630138468605683433504),(1087,1058466873409683663),(1088,100615380738099),(1089,1117019716349255887),(1090,1026937277300465809),(1091,74054565611136138632970388),(1092,981870488190722141),(1093,100616052662426),(1094,702623118883528763),(1095,8670739917045080899614),(1096,37782510941183411803652118),(1097,1884267),(1098,1288079525166710815),(1099,10551974509357860085791),(1100,1117019716348993711),(1101,1008911880251637793),(1102,11437526296992653131814),(1103,11806479192865622130736),(1104,1116998270905163831),(1105,1058460275534569670),(1106,1288082823433150489),(1107,2629947),(1108,309514328670813196232205615135),(1109,725165861937872960),(1110,7490080713748104462364),(1111,1044962122311065775),(1112,2398346971950310744086),(1113,37782916796576829731733536),(1114,1139513522008596634),(1115,8523364150336800006318),(1116,1589820702147141654),(1117,262473514573395310948597170186),(1118,3514721),(1119,2892097),(1120,1445708812874547232),(1121,1292586425543950368),(1122,3121473),(1123,176473763995674),(1124,3383643),(1125,626467483757186866425871523994),(1126,2842939),(1127,2580767),(1128,37783211917454912755327005),(1129,8265136760946588352608),(1130,29319845686888028388589600),(1131,33853022344527157685223464),(1132,8412728729038447321295),(1133,1040449725382910154),(1134,227055728476210),(1135,1008893734148489262),(1136,1035928531555958934),(1137,3383607),(1138,37783396371375504784556064),(1139,2629943),(1140,2810167),(1141,3449175),(1142,2810143),(1143,26599578080272879938953242),(1144,3383639),(1145,3088727),(1146,2547999),(1147,1292563332980850710),(1148,6715326495140123959319),(1149,1040432131183337622),(1150,1053969320760688806),(1151,1396148323769171990),(1152,9150593984536427307062),(1153,711654512695975969),(1154,3416445),(1155,3514655),(1156,2434136759790973803798492227059736),(1157,963869287847886934),(1158,1135006073687965820),(1159,13825720350),(1160,113262583488576),(1161,13825998912),(1162,87971601793177),(1163,102815075917977),(1164,1139516821147631770),(1165,29319845722916825407553568),(1166,1058448728581857446),(1167,1062978718233223343),(1168,2213875032013177929754),(1169,113261912399926),(1170,1414163272303042586),(1171,87421375881240),(1172,120408805474463),(1173,3416411),(1174,2842967),(1175,1558296054712688666),(1176,9335079442422691332250),(1177,15704768542),(1178,1044962120432017583),(1179,1035947767908458579),(1180,1134992872366907451),(1181,8486340029205837258813),(1182,27506309415035391927640086),(1183,113262583988288),(1184,8265123215508995563547),(1185,118761685950614),(1186,69823878784448976383066262),(1187,76473229087284912872612040),(1188,8486340030308973068315),(1189,102816686727318),(1190,102816686727321),(1191,309517654212968340240143351840),(1192,128657894260832),(1193,1135030266030686301),(1194,129206173802669),(1195,127008023109721),(1196,11806208971939372072977),(1197,3039547),(1198,3039553),(1199,716158662750707862),(1200,968361341596418201),(1201,1116998273120780461),(1202,1711436585998450748),(1203,37783211921949165929889821),(1204,227808473500905415388657041430),(1205,3039543),(1206,102816753819802),(1207,3121467),(1208,1135043456143368222),(1209,119308287082633),(1210,571996609764109550677930729494),(1211,1396148323836420118),(1212,9335061411529963667552),(1213,106115086680118),(1214,7084261359569871495198),(1215,1666385743700254775),(1216,120410953302203),(1217,116009215451290),(1218,120960977617083),(1219,123617277192009961460531234),(1220,1013416029702013078),(1221,1135020363916157006),(1222,1058466323049865370),(1223,95667175825457),(1224,56826413437437686773571754),(1225,1544782504635138079),(1226,68917073721256414755258518),(1227,1013428127551529110),(1228,1013429223841546390),(1229,118761685950623),(1230,1058469622188712090),(1231,1687599),(1232,129207717552333),(1233,7084252354570109820987),(1234,1026942225639637192),(1235,118211594494102),(1236,120410617782426),(1237,1026944424662982860),(1238,1116998273120706712),(1239,1026944424931451080),(1240,13872496542762007986201),(1241,102815746965555),(1242,136902083346496),(1243,119311374598343),(1244,12987016787981636993041),(1245,123707608785049),(1246,1058466322915647686),(1247,539779640192796327076872585238),(1248,15235342503),(1249,101167352160406),(1250,2842911),(1251,173175229112346),(1252,1121520016703504534),(1253,2066283061724913590294),(1254,11806479192865420607517),(1255,986391685037965471),(1256,1121523865061097589),(1257,1139539913777733837),(1258,1026944424662892697),(1259,1103511113872875695),(1260,16912449583),(1261,3579064711049474465818),(1262,1058470170803519662),(1263,10551803340134145040406),(1264,123153624793184),(1265,1040449725517127830),(1266,12765709902292852490266),(1267,29319845736440270149648410),(1268,9298023808193931870364),(1269,9150404794861318774800),(1270,1589806406348177440),(1271,29319698112917294823981078),(1272,12987052816778052313120),(1273,1116992771535577142),(1274,2398328957551801262106),(1275,86441553801713007995387935),(1276,1445724207111176252),(1277,1589839395724034140),(1278,87421510402081),(1279,113813010128967),(1280,123615100291544634567647238),(1281,14020088496554242416693),(1282,194065950040090),(1283,3579082725447983947802),(1284,1562802403186180128),(1285,10551929453568162258970),(1286,29319845722928921511723030),(1287,116010826260658),(1288,9298140877039728304144),(1289,9298023808193931911324),(1290,114859759342597481028821024),(1291,1121496924475826326),(1292,12987052816778589241376),(1293,13652184952591946137650),(1294,11437373169657520209951),(1295,1697892797673570336),(1296,8670983144970466771151),(1297,869297544366366874),(1298,8117553796213210931354),(1299,129207314800733),(1300,1040432681274695830),(1301,8043649714780571410522),(1302,9298140884736309698590),(1303,12765709898993713274909),(1304,27808651554922487624187926),(1305,3039579),(1306,1396148323836420134),(1307,1134992875521056829),(1308,8043465016613079097377),(1309,29319845722916825407553565),(1310,8523364149783889698966),(1311,12986944727638820380743),(1312,127008760471591),(1313,120960977641626),(1314,972895731106177177),(1315,203424885522482),(1316,623996741318188052621787824276),(1317,11806461196059701379097),(1318,118761685827735),(1319,11806208973588706598929),(1320,118210050654367),(1321,1040450824424702118),(1322,1044962121573015718),(1323,1040455773166624934),(1324,1715924790516842528),(1325,8523413693780991590574),(1326,1445708812874612768),(1327,14905428604010761609222),(1328,127008761258150),(1329,1058470171944542378),(1330,29319845686869884500394006),(1331,7748434238013682426006),(1332,1053941280395296874),(1333,1562817798295224380),(1334,981870488190181403),(1335,13651113082135461191735),(1336,127008090284233),(1337,1441253589946695712),(1338,1026942225773822109),(1339,37782916796570231252451357),(1340,129204025663563),(1341,8560329705972183711912),(1342,125908511481958),(1343,14765744330),(1344,37782289463144991374442527),(1345,11806479192865622130720),(1346,120960977617053),(1347,9298167906338033598497),(1348,11806479192865622065184),(1349,14462706746241732370438),(1350,12617998506),(1351,1044962121573064870),(1352,102816619479190),(1353,128107534688406),(1354,75264229494205337832972438),(1355,206716307021912),(1356,10551785325185745502233),(1357,1445686270402904102),(1358,9298217483319410770074),(1359,702640713217089569),(1360,1044962122311327951),(1361,8523422703179806228630),(1362,113643491624268673533354039),(1363,121510465020054),(1364,1040455772629721254),(1365,9150512902143969075257),(1366,129207784546474),(1367,12617969311018801094687),(1368,837768498281513018),(1369,7600896314770914394139),(1370,837756402579406875),(1371,12987070831177165439005),(1372,3209985700644520198175),(1373,986391134678106271),(1374,120407261962393),(1375,74960116241692341310070841),(1376,103366643802285),(1377,810742502202261534),(1378,7600761173241754034209),(1379,864790096045736000),(1380,1670904189352116284),(1381,4612231004015582208029),(1382,4612231004015917752349),(1383,1040455773099507878),(1384,100616455323807),(1385,102816753819818),(1386,101716571013289),(1387,127008760971335),(1388,139100771688618),(1389,13651612981694099316791),(1390,1135026963334570077),(1391,118208238706845),(1392,106115355115578),(1393,343043676614396672595351010374849113874457),(1394,116011027480730),(1395,9187519004480523329721),(1396,1026938926702100680),(1397,1134986279055695888),(1398,846779545021571226),(1399,846779545692618903),(1400,1058470170803527855),(1401,1040457423172321486),(1402,127008962691278),(1403,120410080772283),(1404,106115086909494),(1405,1026944424327389329),(1406,12987016787981905813536),(1407,65289410570967669760229521),(1408,65289410719586457463455889),(1409,990912328639144093),(1410,136355079987368),(1411,1418702610219368508),(1412,968389379210002462),(1413,9298212975316300472413),(1414,71032693923594764448677918),(1415,1117015867252736089),(1416,7896134288640320413774),(1417,5829855740962542395422),(1418,1558295504688332826),(1419,101167352037527),(1420,12349530278),(1421,114910240571529),(1422,7121294485151041167390),(1423,9298167934925336166493),(1424,29319845686888028321480733),(1425,120410617364573),(1426,41875144472763757057525538908229812372),(1427,7084252339176946802719),(1428,124806315221163),(1429,851281496925184150),(1430,100616052662429),(1431,7084252339176946802713),(1432,1117019716348870822),(1433,8375691105909326864555),(1434,824246703410593945),(1435,127005942538409),(1436,8707921672960638042284),(1437,1116998821064122398),(1438,14020088512499308519453),(1439,1135036313881641130),(1440,1116991675178483832),(1441,103371422700298189270614038),(1442,1117021365951856806),(1443,130304208896168),(1444,12952928352),(1445,129205234262191),(1446,1026926830597660840),(1447,103366643826839),(1448,968375087236792473),(1449,1666395640378908759),(1450,8412728729038313152669),(1451,1022423230701822124),(1452,124806650757288),(1453,138546586230896),(1454,68915671624569631903293594),(1455,102816283967639),(1456,8412710711340798935190),(1457,12618117932005862875158),(1458,1135036313881682090),(1459,118209849516210),(1460,1040432681274720431),(1461,69823878640316744065187990),(1462,1040437628540108969),(1463,8671010152272834715817),(1464,8523364137141049614495),(1465,8375664084311025746090),(1466,1139513522210095258),(1467,810742502202212376),(1468,927840490828922958),(1469,981870484633411611),(1470,96768767647783),(1471,963853886832238615),(1472,711654509138894875),(1473,7896044219949998620695),(1474,963870386016215063),(1475,1008885483583037465),(1476,12987052816778924785689),(1477,1008905284121591904),(1478,1035926881885814886),(1479,16443515092),(1480,11437373169657520111647),(1481,10551803352778528759833),(1482,10588822941716789379103),(1483,11806425149670160719904),(1484,11806208974138932191257),(1485,10551974491763392094230),(1486,129665559276916373820473366),(1487,8671001163215454716076),(1488,14497276083),(1489,1031403486014873631),(1490,122408351372412926619615298),(1491,8264843959342521901073),(1492,864774698855833633),(1493,864774697848676383),(1494,711652310518341665),(1495,711654513232846881),(1496,98967590600816),(1497,1135036313881764015),(1498,123315045737123898500644930),(1499,1135036313881641003),(1500,9150512885652569923662),(1501,981883686357368922),(1502,1134992875521319005),(1503,7121253957702868148336),(1504,711652313672720417),(1505,702645112270495777),(1506,869293695673106552),(1507,869295894763380881),(1508,623987670389508225898324951062),(1509,240188176272918693067731763231),(1510,9298140900131283918875),(1511,74961924229800789823111270),(1512,9150593986187239162008),(1513,12282159190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506467,get4 s2506467 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506467 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2a5e7c4d7179d 0x73c42481cf15c6 0x2f5626884e495c7 0xbdc1ce850f1519) (w 0x13141f0894b10ca 0xcac5e789e3080e 0x16dc4cf8bd30122 0x2b8c378808f0946)) (q (w 0x2b8e299881e8de3 0x1bc60e786f11091 0x101a5e7c1cf1091 0x14dc41f4bd38656) (w 0x102419f844297af 0x16cc3784443880a 0x14cc39c46f18c7a 0x2ddc16f8bae97b3))) (q (q (w 0x1ea41d7871c96ef 0x14dc37e4bdb9082 0x2d645a38b3897bb 0x202259cc2df05c2) (w 0x1b6c0dd857106c2 0x39a104c1cf0412 0x9ca01bc461006e 0x16142c482bf0302)) (q (w 0x19ac482885f12ca 0x18c01b84ab0cd2 0x2d6c1048bbf0446 0x1ea43aa8825107e) (w 0xc0429b899f1082 0x4dc0e78b371672 0xbac37885b717ba 0x1ec4e14037847e)))) (q (q (q (w 0x14dc36d8bbf0303 0x2ce418080370212 0x2f7459b81cf026e 0xb0423540378de2) (w 0x1c7407f820988f2 0x14dc42087a9107e 0x73c34585b7006e 0x28e04180a2806f)) (q (w 0x2d42139c6f117b9 0x2f5c20980911742 0x16dc01b82730816 0x15c60e7868a806f) (w 0x277201bc037179d 0xebc38c49c386c2 0x18f24eec7a5106e 0x9fc5ee4037806e))) (q (q (w 0x25342d986f1006e 0x58a01bc27304fe 0x4dc18042738e2e 0x14dc38e46f185a2) (w 0x1bf420a87f8929b 0x1afc1d9871c9673 0x1b8420a8710968f 0xdc0928b2c96a3)) (q (w 0x2d6c24f86da97bf 0x14dc42087a90e3a 0x2f5e2db849f97ae 0x2c3c0458ba104a5) (w 0x16dc2518bd70816 0x183a5ebcbdf006e 0x2f5e5eb8037025e 0xdc5eb812b0c1d))))) (q (q (q (q (w 0x2f7e2c6802c97af 0x3d25f0c2ff17ad 0x127a045c08b17be 0x73c0458b0f165a) (w 0xa0413f80370946 0x73c4248be117ae 0xa06011899e8117 0xe2a045c0370116)) (q (w 0x73c0f441cb8396 0xe2e16a855683d3 0x23e224fc1210be5 0x8145df4557847e) (w 0x2d3e0268b4e91f3 0x19da595c2351655 0x132c10b46778996 0x79608381e4842f))) (q (q (w 0xaa25dfc0ff075d 0x22c17d8bd7843e 0x2f7e01b808b018a 0x20fc3fc8b5b1361) (w 0xf240484be18dfa 0x2f7c062888a97c7 0x58a01bc08b006e 0x16cc01b408b837e)) (q (w 0x6de05881b6806f 0x6fe1298055065d 0xa6a5efc5d10539 0x13642ad4be5835e) (w 0x1aec42f85d30b0a 0xf2435786b511e2 0x161629b8b4889b3 0x2f9e39e80f90e39)))) (q (q (q (w 0x2fa616782cd1681 0x16125f5c2df1715 0x186c3e44037806e 0x186e0b4891c8b0b) (w 0x217c2c5856509e1 0x26e41d9866b10da 0x24760b78b3089e3 0x2fb629a85330ec5)) (q (w 0x210438e8b3d0f51 0x12ac334890517da 0x1b45e4466992a6 0x4945f6873d0dfa) (w 0x17ec58780f70cd2 0x205c29988129793 0x1e6c209879e97df 0x19a633485fa8f37))) (q (q (w 0x17ee33484130bf5 0x1ffc3cf8acd0e29 0x17ee2fd881b0fde 0x1f8c419853f0fcd) (w 0x2f243f7c30b0cd3 0x2cfa566c4c30a0a 0x20da5e4c2cf0342 0x2ec25f8c83d0a72)) (q (w 0x2e9c39a4bf38a66 0x12aa5d3c9030da6 0x2fde4048bf588ce 0x2fe63d385390f49) (w 0x1c525f3cbe70df9 0x2a414e4bfb81f2 0x2cf25ffc2c117fb 0x9f42aa4b3d88de)))))) (q (q (q (q (q (w 0x2f665ec873c9803 0x300e3d485330f49 0x2e2a602c1970535 0x301e4858b410826) (w 0x21fa604c5e301e1 0x3ba605c3c508c2 0x28144dc4c0d8bc6 0x1ce440989490dae)) (q (w 0x104c40b4c0f8a66 0x1eaa608c83f0ff2 0x2dec399479b8f36 0x87c5b34c139702) (w 0xde01b8014982b 0x26e260bc537102d 0x2d3c1294c198212 0xbfe17d82ff043e))) (q (q (w 0x2f240d08b650601 0xdc26182ff0b36 0x2d2c2cd42ff8b66 0xbfe01b82ff05ee) (w 0x209c5a5c5311045 0x2d5c0cd899096cb 0x226422382fd05ee 0x166a17fc03705fe)) (q (w 0x9540ebc1d7167e 0x130c2d9803703f2 0x75c1284991809a 0x16cc01b81f91322) (w 0x4dc2fd41d78986 0x20d24c8c0f7159a 0x2644566c83f0a66 0x166c44986690616)))) (q (q (q (w 0x264626185b30b72 0x3940ce81cb0a25 0x110c18c8aa702c6 0x14cc5ed4145828a) (w 0x51409b81cb93ba 0x11c028821b1612 0x19a4013804d00aa 0x16e42d989910b36)) (q (w 0x30040eb830101ee 0x834261803705fe 0x4bc0e58bd8828b 0x3dc10681450276) (w 0xbfc2d981d70602 0xc045b389908277 0x4ee09d82ff03ae 0x210423383c91795))) (q (q (w 0x2f645f685fb1456 0x224c334860f0616 0x16e42098c030b36 0x30042d9809105f6) (w 0x1b520a2cacd0986 0x2e9c08482e105be 0x30040a2860f17b2 0x4ec17d82ff0b72)) (q (w 0x2e8c0b14145806e 0x20120e5c169163a 0x144230846708b6 0x20dc5b3856900aa) (w 0x75e0a285b30a66 0x28c221c5330df1 0xbec0eb840b083e 0xdc09d81451802))))) (q (q (q (q (w 0x75e17081628147 0x2d9c106823117b6 0x16cc05188270e7a 0x4ec17d81450c1e) (w 0x2b3401b82ff1802 0x20c0e582548147 0x2e9c5e082e105be 0x16e40a2860f0146)) (q (w 0x28e09d82fb006e 0x2d6c40484d90d25 0xe345f687631082 0x166c44986690616) (w 0x2b3426182b10826 0x516048813b0b66 0x6fa0e5cbf31719 0x28c0a28089004a))) (q (q (w 0x14c441d40a3806e 0x2ddc0c081ca828b 0x1c64299871c837f 0x3fc0df82e10397) (w 0xbec3078bd9020a 0xdc60080a30276 0x4ee29988168147 0x28e05185b917dd)) (q (w 0x28e0518447006d 0x13c20dfc535107d 0x14cc37c86d70236 0x1dbc45e8bf685f7) (w 0x162428a811b0d4e 0x2d6c36d8bb10dfa 0xbee26182fb1082 0xbfe429853310ad)))) (q (q (q (w 0x19a417f802505f5 0x96401b85b30b36 0x28c13e827f04ee 0x77213fcacd0b72) (w 0x9fc0b7891d1666 0x28c13e82fd006e 0xbee2dc8bef04ff 0x5bc48e8b2903b9)) (q (w 0x9f413f8b8b05f6 0xdc051827705fa 0x2eb439540378b72 0x46c36440a39756) (w 0xbee091888a84ff 0x136610f808911c1 0x13c601b84a30b75 0x1a4a28ac129122d))) (q (q (w 0x95a2fdc46714b2 0x11a432746a780aa 0x238601081488ec7 0x11741e284611419) (w 0x24ec48d491d88be 0x1baa49dc461091a 0x4d404d499184fe 0x101404849dd80b6)) (q (w 0x1caa506c40b0826 0xf145064a59964e 0x2cce09a80dc964f 0x6845abc21f055d) (w 0x225c4398c1896ef 0x2e8e2998805108a 0x29fc2468025181d 0x9c39c8ba306c2))))))) (q (q (q (q (q (q (w 0x14cc3de86690946 0x2f262cd8b771806 0x19ac315885f0bfd 0x153443045ff8ce2) (w 0x17fe2ff84af0aa2 0x130426183d3128d 0x102c20982ff0122 0x19a4299881f1792)) (q (w 0x13c425180370b36 0x24dc4f342ff9092 0x1fd640287f50826 0x101412c840b0bfd) (w 0x1c6423487f5182a 0x2fc29987bd100a 0x14c02580a70196 0x1ce2430c2ff006e))) (q (q (w 0x11a438c80b91746 0x283405388050fea 0x1ef417f80530096 0xdc43085330f4a) (w 0x24ec0fa88448f4b 0x1e942cd866910fe 0xbfc029804b141a 0xdc27885330f7a)) (q (w 0x9642ff47a590c2 0x14cc3de87a516ce 0x1440258053141a 0x1c0a17fc2ff006e) (w 0x1e9652c81170216 0x1fd63d8810b0e5d 0x1ce2430c48d08b5 0x283249bc7bd0216)))) (q (q (q (w 0x14cc49b493b8d4e 0x27c4b9809a928f 0x45c596871892e7 0xbfc07b85330f7a) (w 0xbfc01b8947006e 0x2124013866885ff 0x13ce15a84f2928f 0x29664248b770b35)) (q (w 0x12ac33885e3112d 0x292c1ef84f29747 0x213442f86210b16 0x119423188970bbe) (w 0x1f0437e82711746 0x20243e98755006e 0xd444ff44f38f52 0x199c22983f7095e))) (q (q (w 0x177c426892b11d6 0xf2444bc8950bba 0x2e8e05b86690ff2 0x130443383d30635) (w 0x13cc5d183d393a6 0x1cf441988271012 0x19a417f87a9128e 0x2812279c4f10b36)) (q (w 0x118424684ab156a 0x19a4279836108ba 0x251c39e8a590b36 0x30424e9c4f105fe) (w 0x19a44e9885707a6 0x209c27884a30b36 0x101460843d385fe 0xac453944f18816))))) (q (q (q (q (w 0x1fe43158a8d182a 0x166c1e486710342 0x202444489e70956 0x13cc05380bf0196) (w 0x128c025805309e2 0x212401b87c107a6 0x281425544f385fe 0x166c334887f08c2)) (q (w 0x12c02984f109e6 0xbfc4a3873d0946 0x1cf21e9c3d3014e 0x45c085871d165a) (w 0xbfc3e083d301ee 0x2cd217fcacd006e 0x104c04843d38242 0x9be137865689e3))) (q (q (w 0x282279c055141d 0x1ec232bc33f0686 0x1af24e9c7bd0a7e 0x11624f3c11f023a) (w 0x454364445986b6 0x1eea502ca9f0e16 0x20ea3ddc7370216 0x220414e4a0f8a72)) (q (w 0x2206314861905e2 0x29661b083e31379 0x2e7a539c1030ddd 0x265254fc4cf02be) (w 0x290a4cac99715d2 0xdf453f4a43818e 0xa665ea829886fb 0x156a574c3d11309)))) (q (q (q (w 0x256c4924b9f92ba 0x2e8e315889e92b7 0x25da293c5570a4d 0x2e04389455790ea) (w 0x2f2608986bc90eb 0x1afa5e5c4190ddd 0x1b825eac10f0232 0x46437e4bc99792)) (q (w 0xb242fc4bdb8db6 0x2fb6413831a8bf3 0x1dea5e4cbd51791 0x14d441c48a19142) (w 0x1afa5fbc6cf17e7 0x113a600c10701fa 0x21644e28c0f816e 0x1bd45c387349837))) (q (q (w 0x1fd43ee4b879782 0x205408587be8feb 0x1ccc08587b49783 0x2f065e0873a983b) (w 0x307e39980fd0e25 0x1c2c37580f90e55 0x308e08186e09843 0x1bea51cca390f69)) (q (w 0x25d2612c7bf023a 0x1ac428497584ce 0xc4424e4b999732 0x464369449d861e) (w 0x1efa4f3c9e70dea 0x1ffa613c7b10a76 0xe9c5034c1d983a 0x1b3c5fb87e49853)))))) (q (q (q (q (q (w 0x30b60fa86d69857 0x2022611c0fd1845 0x1b32617c7db074a 0x30c63d8872f020e) (w 0x133c0ad84d114f5 0x309661288149867 0x1edc38a80fd0e69 0x1f404e47a58f4a)) (q (w 0x26443db4c3580b6 0x2b143d8499193ce 0x223644687c0958b 0x2ea261bc77505e9) (w 0x43c3814c39874a 0x30866108c230dc6 0x308e39080fd0f89 0x20e439e8a6d06a9))) (q (q (w 0x1ff60b587fc86ab 0x1b0261dc68105e1 0x1f7261ec7030226 0x45c40b4ac5958a) (w 0x42c3934c3f8e3a 0x238407a4c418f0a 0x30066008c3c91c3 0x19ca4c5c98b0fd1)) (q (w 0x29c24b7cb3d12de 0xa7259ec3d516aa 0xe3c5034b07960e 0x281c3438450940f) (w 0x30f60448256940f 0x95c12c820d0c25 0x1c9a309c16f1452 0xff2293cb850a4e)))) (q (q (q (w 0x2ae439748ed91da 0x15b23ecc7d90efe 0x24ac227456d919a 0x109c2fe4b858bba) (w 0x12ba621c8db076e 0x111c00a4c45917e 0xbc4624c259188f 0x2ca45674b97972e)) (q (w 0x293a594c1fb03ba 0x2d9a527c0a9118e 0x2244a14b678436 0x101411983e49287) (w 0x3ba119c5af04a6 0x62c2aa43e58152 0x31361e889e29897 0x165a627cc4512b1))) (q (q (w 0x140412a42338466 0xa1c20382330682 0x211c0524233886a 0x211c020434181be) (w 0x36c0204501813a 0x314e2d7857698a3 0x2e4262ac12b01e9 0x26f262bc5df0b96)) (q (w 0x1f0a62cc345067e 0x26d620c8415136a 0x2d7a62dc6450f69 0x23cc4d84b5f843e) (w 0x237646e866691e7 0x23ce5b1856511e5 0x13b24d8c28504a5 0x2a43464c5d82de))))) (q (q (q (q (w 0x318610a868c98bf 0x318e0e081c70081 0x114a4adc95b14dd 0xa2c0b149c5938a) (w 0x9c4c7428b8522 0x319e10a87a898cb 0x31a60dc81af053d 0xa823bac7751141)) (q (w 0x271444a48a1842a 0x233c14f4c6b816e 0xc6c2428a42853f 0x1bd44a08b989487) (w 0x2e624a0c7b70f0a 0x68461d4b998206 0x31b655587b09877 0xdac1ac86470331))) (q (q (w 0x303c22981ad002e 0x174432f82a1053a 0x2dc2b086970d2a 0x191e07e870e8333) (w 0x52637c4c306c5 0x125434e4c719876 0x31d616882aa98e7 0xb3e0cd82cf1519)) (q (w 0x26f20bac17503b9 0x12b263bc31b064e 0x11a422843b38766 0x31ee5b784c298f3) (w 0x18020bfc17f09f5 0xb540b144fb8c86 0x1604537460185b2 0x183403a8aaf12ee)))) (q (q (q (w 0x197434888eb0cc2 0x104431c46438792 0x22e42574c7d881a 0x2c463c48b9882a) (w 0xe161c280de98f3 0x31fe1d683b10c5d 0x205a640c0fd0ce9 0x5bc2d785b105fe)) (q (w 0x2ec411a82529907 0x8660b488270432 0x6f426185130b35 0x7260b782190392) (w 0xa9c028821997ae 0x259a0e4c1c90336 0x1f0441f8c8596b6 0x9e413b827b17ce))) (q (q (w 0x252c38e884104b2 0x2ec4065880908de 0x320c42081690392 0x86405f871d018a) (w 0x2b540e08bb08393 0xda10cc23503ba 0xa0c5d840378b6e 0x724548428384f2)) (q (w 0xcc24a5c0850393 0x30f418e87f90832 0x1cf4081859b09d6 0x64c3e0861b1296) (w 0x93c5d8827d0316 0xa0c37e81c9049a 0x2d142cd427d907e 0x2172198c1dd0342)))))))) (q (q (q (q (q (q (q (w 0x40c033833103be 0x96404286fd0e7a 0x56414181c9049e 0x9de13e82770f82) (w 0x9dc13d82851761 0x9f642882f084ef 0x9dc0cd8219054d 0x8660e4824f049a)) (q (w 0x2c5a126cb5f0391 0x9340e4821903b6 0x86629988048393 0x1c6a126cc1f0f69) (w 0x275425e424f8a62 0xfec3f6873284ef 0x98c3ca43318ba6 0x3f438f461b8f56))) (q (q (w 0x2dc3d448058f86 0x2eac3db48519012 0x2c5e3bb80149297 0x185448280690535) (w 0x16242ac83f880d3 0x2a642ef885f11d6 0x2a6620c806b0d1a 0x2e4c5a2c8cf17fd)) (q (w 0x23a44bb4b5f842a 0x106403783fb1727 0x25dc4738a829757 0xd161a283c297cf) (w 0x217257fc13515fd 0x2ea5ffc26100d6 0x1db463740bb85ba 0x307e0d081ff004a)))) (q (q (q (w 0xd9e130810306cd 0x26c04f834b1349 0x269605f80dc8697 0x31be03a88ed0d65) (w 0x252a1aac3551011 0x1bd439a894b8206 0x316c3d940a38146 0x320e59c881698b7)) (q (w 0xbca643c5370029 0x1cd2644c7c1146e 0x1eec4084c8b945a 0x1d941d488168f77) (w 0x1d964cf80148753 0x2022646c1a10a25 0x1f8418d4c8f8c9e 0x1c72648c3c1077a))) (q (q (w 0xd563f3884106aa 0x6160c2896d02c5 0xfea649cc831239 0x2a4264ac41500de) (w 0x2d144ef4c9782da 0x303c2ac869293bf 0x24ac482829d0ab3 0x225405b85dd0c2a)) (q (w 0x29cc397469388ce 0x2d1620984aa94e7 0x1e92045c4d30115 0x178c0794c9990c2) (w 0xa341804c9b8ca6 0x3ec3644c9d840a 0x3ee600870b0e56 0x252a5fbc38d17ed))))) (q (q (q (q (w 0xefc648494b811e 0x32760a08c9c9923 0xbea0c0c2790301 0x4f463942798172) (w 0xdf61c3837c85f7 0x30a25ffc10317fd 0x5342fb4c298212 0x17de07e8a4e829b)) (q (w 0x2eaa0bfc4c902fd 0xfcc19844c984ce 0x293e2bd82fe8663 0x2a72119c0830465) (w 0x2f44af4bab8342 0x31ce013801492bf 0x327e16d82d716b1 0x1c9a650c1470149))) (q (q (w 0x22fc5a2497d92fa 0x32962d888109947 0x11aa653c8e71139 0x44623c841f0222) (w 0x16fa654c06d0de5 0x1ccc39f8cab8792 0x2ebc5fd86f4995b 0x2fee0558a06975f)) (q (w 0x1e0a343c687089d 0x382657c6f300d6 0x3c6504b25964a 0xffc0c7876c9943) (w 0x1d0443e872a9963 0x5d2659c7330e52 0x25f439f4cb5833a 0x186e30d8778996f)))) (q (q (q (w 0x1e3c3e08263107d 0x32ee1318a829973 0x1cac39e81f50d81 0x2772659ccb3197b) (w 0x219c61a4cbf80fa 0x330e23387ea9983 0x24e438482c90f59 0x330e66187da9273)) (q (w 0x22ea4a7c2b9129d 0x2bc4425436986d2 0x22c28c4cc586ba 0x14c43e0408b8a22) (w 0x23341504cc78f7e 0x33261e4821508a6 0x23a612488e907f9 0x1584665c20d11f5))) (q (q (w 0x1ef2666c4bf0986 0x2102667c7c10a66 0x14cc41b4cd18b66 0x12a266ac84119a7) (w 0x1b4a61cc4ab1872 0x281438a87b70226 0x335e21a8404940b 0x12ac25783a31769)) (q (w 0x4c0d5814c99b3 0x33a009c29d0536 0x9448740cf8672 0x337602d89a499b7) (w 0x1cac3818c211399 0x337e39586e304e2 0x14240a884fb029d 0x32b4565844b0ab6)))))) (q (q (q (q (q (w 0x53e39f87330792 0x1cc40418bd3121d 0x8fc26b826b029e 0x259435786bb1192) (w 0xdc39582c90e7e 0xbbc2a7873c89f7 0x10bc398454f8b0e 0x153c13584fb029e)) (q (w 0x232435d885f19be 0x1ae435786b50c56 0x8fc26b897112ca 0x1c0c01b872b0592) (w 0x11842da873f0e82 0x1cdc1ea8493135e 0x9ae4668924829f 0x5227dc21512dd))) (q (q (w 0x337e29b854f99b6 0x1cac65b89671802 0x1cf42da85b912e2 0x1c0c249874108c2) (w 0x53e0a7873707aa 0x2f62670c3c902e5 0x14cc616414f829e 0x1ea429887a6985b)) (q (w 0x2ac5c0870899c7 0x125c38b84929703 0x2dec5c0879c8927 0x2dee5c280ec8e2f) (w 0x2e0638782b70f61 0x1ed2450c6151141 0x1b12379c6f304c2 0x1b425c2c77b020e)))) (q (q (q (w 0xfc2672c7b5020e 0xfc6032809d009e 0x339e39e80fd0e39 0x1c2a674c40b17e9) (w 0x99c1388707006e 0x29ce53987b099d7 0x21ba676c1bf0fd1 0x177c47583fb0722)) (q (w 0x12aa437c84d0cce 0xbcc17884ad019e 0x21342ec86210cce 0x1b82067c2b70bba) (w 0x45c3754ceb99d6 0x1c52677c6e10dea 0x316418d4cf1821e 0x178c452451f8a3e))) (q (q (w 0x12bc2a6858a99e7 0x1dd467986710d52 0x1f0437587c30ef6 0x128c4a587c3083e) (w 0xe6c28c494b8dd6 0xabc02a8409065e 0x130c3de85390f7e 0x24fc57289e299e7)) (q (w 0x9c489493f99e6 0x309a49fc93f15cb 0x1f02613c0270342 0x309c00a8cf38a6e) (w 0x150c00a493f927e 0x1d360ca874c984f 0x1f0436d81070e79 0x2e165c2872699eb))))) (q (q (q (q (w 0x303e1e48643181d 0xa6267bc56514dd 0x2a1267cc4e50b1e 0x1caa67dc3cf14ea) (w 0x2e44c1494b9296 0x33f605b84529307 0x5267fc9b90f81 0x14e437c4d018a7a)) (q (w 0x14e44094d038df6 0x2d4c3f84d05902a 0x1fc626684c71002 0x1b7a5a9c41307ed) (w 0x32ae36886dd1956 0x1cca683c5790b2d 0x213c42c4ce599ca 0x33fc3644d099506))) (q (q (w 0x32c5ab4cff8f6e 0x325e64b84c296af 0x342e027804b1319 0x321a686c5350e1d) (w 0x30043878d0f804a 0x3446012870e9803 0x344e29b8535002a 0x24e468acac10029)) (q (w 0x345e178859d0562 0x1c6268cc5311159 0x14dc299801502de 0x94638e82511a37) (w 0x9440268d1b04a9 0x21dc14d42518e3a 0x29fc29a88ac84ab 0x111438e8d1d88c2)))) (q (q (q (w 0x188c48282b90b92 0x14c45448629117a 0x1c7439085b70e16 0x347e2d785b50e2a) (w 0x21dc68f87171249 0x9443838a890c42 0x16bc39082b9052e 0x1c5e07485b70e16)) (q (w 0x5438e85351a21 0x1c740fa86bf03ce 0x1c5e38b85b70e16 0x7d400a80210d7d) (w 0x16dc385871d03ce 0x1c4a0f3c7170e06 0x14c416183b31a3a 0x14dc00a80210d7e))) (q (q (w 0x22f438e85b50e2a 0x16bc3908a890c52 0x1c7268ec5b70e16 0x79c68e4d1f8a6a) (w 0x34320f3c7170e06 0x1c5e3d28a050046 0x16dc38e85b503ce 0x47448b8cee83cf)) (q (w 0x2c7c52e4cef81ee 0xac45a8804f05e2 0x16bc5768a5101ea 0x1c543858cef018a) (w 0x1c3a52ec5b50b6e 0x14d400a8aed804e 0x321a686c71d0a6e 0x14c4158871b0876))))))) (q (q (q (q (q (q (w 0x7d4338862b05e6 0x16dc385871d0d7e 0x12404f8b508d7f 0x2c7c2058ae9009e) (w 0x12b4257846115ba 0x16bc0a38b470d7e 0x16dc2da87a50e2a 0x2d46689871c8d7f)) (q (w 0x79c3848d0d0d7e 0x1ddc4f4843a8d7f 0x2d1a689c24f13d3 0x16d438a83a51a22) (w 0x278c04843a58e3a 0x14cc03a870f0e32 0xe943838a650a6a 0x16d438a8537002a))) (q (q (w 0x14c4a982510e3a 0x1afc05380cb0096 0x16d468687030f4a 0x79c38485b70b5e) (w 0x1c6c298871c83cf 0x22f457e8aec84a3 0x1c542d78d170c52 0x16dc385871d0b6a)) (q (w 0x1c5467781e704b2 0xe962db870b0b6a 0xa44010814914b9 0x9642db85b504e6) (w 0x684127427383ce 0x9cc35fcad3049f 0xe960f3871d074a 0x1afe0f386bf0e39)))) (q (q (q (w 0x2554482851d0e35 0x345c56086230562 0x1c2c2d787210e3a 0xe943d281e704b2) (w 0x2a321d2c5b70b6a 0xe94174824f849e 0x1c742db85af0d7e 0x17221d2c71d190e)) (q (w 0x188c3148905117a 0x1c742da871505e2 0x24e40f382590e42 0x16bc1d285b70e16) (w 0x16dc38e85b50e2e 0x118453f8adc874b 0x16bc2da8715074a 0x254c50489e4874b))) (q (q (w 0x16d438a80cb0e26 0xe941a885af0e42 0x14745a88b468a3b 0x345a28ec5b50e2a) (w 0x16bc38e8d13118e 0x147412c85b70e16 0x1c74643870303ce 0x279429a8d188a3b)) (q (w 0x16d438a86211192 0xd442d787210e3a 0x9cc00a46bf874a 0x16bc35f859d1a2e) (w 0x79c12c85b70e16 0x3144b642738a3a 0x9ce0f3851d04e6 0x16d438a8cef0f49))))) (q (q (q (q (w 0x17d228ec5b70e16 0x29c4b685af043e 0x16dc0f3851d04e6 0x28745d080908d7f) (w 0x164c12c862111c6 0x25b42d785f5041a 0x79c28e8273014e 0x1c1c68687030b6e)) (q (w 0xac412742738d7e 0x9cc2ce82f1002a 0x1c2c2d7871d0a3a 0x93e0f382590b6e) (w 0x14c445684670b91 0x18a448288bd0a6a 0x16d438a82f10c46 0x79c12c87210e3a))) (q (q (w 0x16dc3858939074a 0x16d438b824f0b5e 0x31ba0f3c5b70e3a 0x3d43d2424f863a) (w 0x64c598427381ee 0x654281419389ce 0x178c359434d869a 0x118453f8952874b)) (q (w 0x1c642fe870e8a07 0x1c7428ec5330a6a 0x1c7c20980910b3b 0x1aaa2e4c40b03ce) (w 0x2a3431186250562 0x16fa355c1a11876 0x2f9c31083f50d76 0x1aac3848a83042a)))) (q (q (q (w 0x14dc38285310e36 0x15f438587070b7a 0x167438887210e3a 0x172438a85b90b62) (w 0xfd60f3871f0816 0x184c4c6802710e9 0x1c2449c86a700a2 0x1c3c3828a9104ae)) (q (w 0x14dc68d871b0e32 0x1ec29885330a6a 0x1b8438e870b07ea 0x16c42ce87110832) (w 0x102c2e487150b72 0x1c121fac1e70e3e 0x14dc3878c01004e 0xfd61fa871d0a6a))) (q (q (w 0x1c54209851d0121 0xfd438585b90e3a 0xfd620581e70e3e 0x1242fa896d013d) (w 0x25b42fa451d80a6 0x15c02e85f48b3b 0x154c2cf405d8a3a 0x347c38742ef85de)) (q (w 0x1c8449c88e48a3b 0x17264a687048aa7 0x17fc38a85b10aa5 0x154e1fa81e70e3e) (w 0x15f429886ab0e35 0x17fc38a85b10e42 0x154c1fa81e70e3e 0x72a2a9c70b0e3a)))))) (q (q (q (q (q (w 0x33ac2de807b1452 0x79c38f855304b2 0x3ea0e5c5c90e16 0x72e68681cb16a2) (w 0x1c6c4a983610a05 0x14d429885690e1e 0x1c7c2dc87150e3a 0x16cc39083f503ce)) (q (w 0xee463b41cb8396 0x12fc2ad83c51442 0x25a20f3c2c70616 0x154445942c784b2) (w 0x20462a43f58a96 0x75e16f81d68aa7 0x23ca2bec16f159d 0x49c59645bd84e2))) (q (q (w 0x17d60968b348b93 0x2b7a355c65f0895 0x16dc41d46bf824a 0x210a382c41f0dc3) (w 0x14c441f47098b66 0x7740b788348e23 0x104c55b47138a72 0x21d60618a228e2f)) (q (w 0x474138841f189d 0x91e1338246883f 0x28a2456c22f11f5 0x5bc548407f80fe) (w 0x63c0c184ea9167 0x13ae1da88a28307 0x2da415381c116e5 0x31aa153c16f03ba)))) (q (q (q (w 0x40468587b50792 0x7ec1a886c90056 0x326a0ddc72b0376 0x23ce3da8c5b016e) (w 0x1064479898d1225 0x6ec563827b0f86 0x1ec39587b30dd6 0x12c042804f0112)) (q (w 0x1e540b781dd15aa 0x19c5b480370afe 0x84456741bb91f6 0x13c0b78c3d131a) (w 0x6ee47d81bb0096 0x23cc01b89b50f65 0x19c2bf87950376 0x214395816f187a))) (q (q (w 0xdc47d807b0dd6 0x1cac03688f28377 0x14d43d88027131a 0x1e5402880550f82) (w 0xdc2bf87b30376 0x84601b87b3136a 0x1ed4479c3c90331 0x1ec4013898d0e56)) (q (w 0x1f040c984bf0a6a 0x14402a8b19050e 0x8343ca850502de 0xdc3af857f0376) (w 0x1d7c10886eb0f66 0x278c4894211806e 0x6ec108804d0d4e 0x6ee01b875f02de))))) (q (q (q (q (w 0x333c108c037198e 0x14d437e457f8a6e 0x110a3d9c6ef0ebf 0x1bdc4d5835d11b6) (w 0x131444144438dde 0x1bbc681842d129b 0x25a422186fc92d3 0x109437b86ef0772)) (q (w 0x26cc12444258ebe 0x1be42fe86ee8887 0x1bf237bc5330a6a 0x109437b4969924e) (w 0x2f7437244258dfa 0x119431746e58042 0x1b945d6462f88c6 0x1f72372c9e70dea))) (q (q (w 0x206237bc72f13b6 0x1cbe39f86dd0212 0x26ce37e806f0f1d 0x205c4d98889191d) (w 0x28260358424936b 0x2dfa510c48108b5 0x2fa45464a099412 0x1c4441d4a5d96de)) (q (w 0x1c4252eca5d0e23 0x20d252eca5d0342 0x14cc41f4a65941e 0x3fc2dc8818956f) (w 0x58a402c71f100a 0x210c4aa876d05ae 0xbcc517835103be 0x2a3415883c9162a)))) (q (q (q (w 0x18843e187111056 0x17744268a5d1256 0x23ec3fd87911416 0x201455b88350b1a) (w 0x32c39f871f1016 0x12c02880c5017e 0x3c439f4a2f814e 0x5942214a5d804e)) (q (w 0x22c42e581df03ba 0x297439f85df145e 0x1f0c1588791004e 0x1c4c41d444397d2) (w 0x28bc4588b7703be 0x1f0c22180270e7e 0x28bc15582b117d2 0x77c34088b08887))) (q (q (w 0x77415287c3020e 0x9c39f882b145e 0x1fea152c0250dba 0xabc03a805513c6) (w 0x19c5668a290f22 0x9c39f8ad5054a 0x331450742a5945e 0x1fec37f80a110ce)) (q (w 0x11c415807500d6 0x40404d86fe8d03 0x182c4838a5d01ee 0x13402386810492) (w 0x1cfc56a82af041a 0x59401286dd004e 0x5ac2618835030e 0xa940b48791145e))))))))) (q (q (q (q (q (q (q (q (w 0x110c03a87fa82d3 0x1cfc0ba880513c6 0x1e4401381c105b2 0x87c02680551682) (w 0x28bc54682af0846 0xb6c5a0416982d2 0x33b2152c4230556 0x1c44221c1a102d2)) (q (w 0x1bfe50684aa8d03 0x3ea1f5c3eb0479 0x14d400a87b1004a 0x1ec2389c7c10a6e) (w 0xe9433846478c8e 0x1fee0338a28874b 0x1ca2402c6e50dd5 0x20d63958741113e))) (q (q (w 0x1af636081030d79 0x1af408c81070dc5 0x227e0cf8a8c8d7b 0xa7605b82b90539) (w 0x5f410a825b0025 0x28be43780f0941f 0x3c252ec06d082a 0x1cfa55bc3a71186)) (q (w 0x27ac3644add9626 0x6ae0d582f293d7 0xf9a576c88d0f51 0x2b8c18d43e7887e) (w 0x19a4045835d17da 0x47413f408b8b36 0x8c05c8a0484ff 0x205a21fc0f701ea)))) (q (q (q (w 0x31ec5ac4ae38a6a 0x6840628423059e 0x3141698bb31627 0x2cc62cd82d38342) (w 0x131459888831855 0x1282169c5b705a6 0x26a42598aa70b4e 0x205a259cae901aa)) (q (w 0x77c17983a9188a 0x2704205899903ba 0x12cc1b18409080a 0x9c1698535127e) (w 0xac40108a5101ee 0x3141578055151a 0x2ec0e5493f810e 0x77c48d8cc308d2))) (q (q (w 0x12ec20581dd11be 0x130c204840509c6 0x1ec425983630fb6 0x9c16981cf127e) (w 0x2a341588a5101ee 0x21c06282af00aa 0x11a60138c2a85a7 0x68423442d385a6)) (q (w 0x98c2fc42d385a6 0x17e60638aa28967 0x2b7a2b6c56d0ce5 0x14c20248df81ee) (w 0x2f544b4842f127f 0x3d401088df140a 0x283a4ccc0f7010e 0xf4436783d71002))))) (q (q (q (q (w 0x2a8e21a8405078a 0x2aac414853b141d 0x232417882631546 0x19c4333862b0ba2) (w 0x1ffc209880a9547 0x18603080e4954f 0x3ca072c6a5100d 0x47437246a591ee)) (q (w 0x23de29a87988dcb 0x3fc39d4aab8f52 0xc3c5e84ae98e36 0x2cd62d9877a9663) (w 0x2cd22eac5d50f09 0x2cd639285b11882 0x1c943c280ff0e4d 0xde25a0c7070b72))) (q (q (w 0x1c1c5a0877b01fa 0x2d1e01980a49683 0x2d1a5a8c2fb13a9 0x2d1e5a0805b01ee) (w 0x11360c582350899 0x1e45bfc05b0139 0x2eb65a0803301ee 0x19406c8afb0979)) (q (w 0x2dc535844e80cb 0x2443bc83c90572 0x120c3c1807d169e 0x2bec25e846101b6) (w 0x16a43bd8b350f26 0x19404e87910032 0x36607b87891682 0x124425e83bd1245)))) (q (q (q (w 0x31042da878f01b2 0x16a43bd8bad0e4e 0x2d1c5a080f70032 0x12c06f40d98066) (w 0x12465a080f70922 0x36424880791881 0x372248cb47012a 0x3dc14686a30096)) (q (w 0x1022d4c0951682 0x2bec5998963089a 0x1e4620804b0b6a 0x2545a080f70f12) (w 0x3642d4877b0922 0xcc07b8b7f168e 0x16c06e40959682 0x1dea06ccb4101ee))) (q (q (w 0x2d0406c86a30366 0x232407540d98f0a 0x24042c4869f11e2 0x118420285650122) (w 0x39c3c182590132 0x14c06086a30602 0x31043bd805b0096 0x1e4406c80b90e4e)) (q (w 0x2d0459a879301ee 0x25401a80390016 0x1dec2f98c40806b 0x2d0407b80350b6e) (w 0xf5401984bc806b 0x3dc3c4803b006a 0xd604a800d1682 0x9da01dc2350525)))))) (q (q (q (q (q (w 0x341ea801b007e 0x1b142dc85d4807f 0x1c945c24095806a 0x27201ac035012a) (w 0x19600d89d500ca 0x1c943bd81030e4d 0x187401a86e70b72 0xd601a86e70e4a)) (q (w 0x2560338bd30a4d 0x156c25f8bb3086d 0x79c04887830792 0x16d43c989f30bfa) (w 0x1e2442686bb0b62 0xcc3928727006a 0x1d6c3a186830eba 0x167a06cc78f0a6e))) (q (q (w 0xae454480eb8a96 0x4e4026809e8367 0x9643ba877700b6 0x6cc3bc8c3b017e) (w 0x16d43c9877b13e6 0xcc01a85b10b72 0x1e3c29b875b0e86 0x36606c86af0c42)) (q (w 0x19d20d9c4930b59 0x287c2c341e788fe 0x148c2d1427784c6 0x91400282428527) (w 0x90e2d987a4800b 0x201219fc33f14a5 0x4745a144378b66 0x10644f0444d98b6)))) (q (q (q (w 0x24421b8599082a 0x2b8c3ee4419892e 0x279c249c0230923 0x152e05185238f6e) (w 0x112c1c780230f61 0x9fc51c84a90792 0x24ac333854b023a 0x1064226864d11e2)) (q (w 0x11842468091086e 0x9fe24b85b30146 0x10fc3d885351751 0x309a20cc0a3023a) (w 0x1064291444d8042 0x28c21b827f00ce 0x28a13fc4970b66 0x9fc24b80f715be))) (q (q (w 0x474678427f8b66 0x47459787b6823b 0x9fc2d8811d900a 0xf24518427f8b66) (w 0x90e2d882428833 0x88221bca211931 0x28fc2e942318462 0x197446488eb0cce)) (q (w 0xe3c1c98130892f 0x4c61e484970896 0x4c2291cac919ed 0x125c227454b88ce) (w 0x6dc38e44978792 0x9ac1eb41b78f52 0x1ea438e878f15da 0xf5e58887dc84d7))))) (q (q (q (q (w 0x2dda2d4c5cd1031 0x16bc44c84c5018a 0x17560138ace8b9b 0x23841968b730cad) (w 0x1340238c9f0306 0x10ec0ee80bb004e 0x175426281a10eee 0x542d885b3018a)) (q (w 0x2ec408b85fe8c3b 0x25e46038ac7157e 0x2a3421182a50396 0x16cc2d785b10176) (w 0x18740b581db018a 0x124205dc0150b9a 0xa9631488bd0956 0x1bea2e6c26305e1))) (q (q (w 0x205230ec6fd0a62 0x195e298883d07ea 0x2dbc0b584c50ba9 0x58c5ac8af28bab) (w 0x175616680270baa 0x2a3232ecb130989 0x175432e8acf03b6 0x68447e45d5804e)) (q (w 0x16ec1888d068cbb 0x60c09389b7065a 0x1345ac80f5031e 0x2dcc3bb842313d2) (w 0x9c56784c5018a 0x19742ea80bb03ba 0x31421140bb804e 0x5ac0ed8af502c6)))) (q (q (q (w 0x5405dc0270176 0x24e44d187c48307 0xcb6237892e8623 0x32922eac53b1045) (w 0x328c2e6465d8946 0xadc0d9882e8d47 0x135418982b10572 0x22bc40f41b389a6)) (q (w 0x133c29b8533002a 0x2e3226ac82709a2 0x1d6e45786e78a66 0x209a417cc8d0029) (w 0x2dc1cb48e18a66 0x133c64687a30366 0x242c03a880309a6 0xe5e0ad816102be))) (q (q (w 0x2d92491c531104d 0x56c5638aa1072e 0x13543c4815f02c2 0x133c26884e702ca) (w 0x6cc05b8920872f 0x134c2678c8d0f46 0x16d455f49219006 0x258e0af815b02c2)) (q (w 0x238440f83971865 0x17521cbc4d50ee6 0x29f461987e11242 0x258c1cb88e1103e) (w 0x57c0b0815b158e 0x207a1cbc4d50f12 0x134426788e109ce 0xe5e1cb81650bab))))))) (q (q (q (q (q (q (w 0x2b1a490c42f1489 0x29ec0af81611332 0x133c26888e1103e 0xe5c39b815b09aa) (w 0x25e4013877292f3 0x207c53d83970e6e 0x135426784d111c2 0x239c2e6477382b6)) (q (w 0x6ce3d181b3146a 0x2b1c4b187890176 0x16d4415815f02c2 0x17540b283970e6e) (w 0x238440f8a7b039e 0x56c26a84cf09a2 0xb4c0d949798ee6 0x59453d877312f2))) (q (q (w 0x1cdc47085d5103e 0x258c2da882b072e 0x134426784d50f12 0x57c0b0815b158e) (w 0xe5e2418b028367 0x14c43f0876f1045 0xc5c26788270a6a 0x6ce0d9865d09ab)) (q (w 0x56c26781610eb5 0x175641384d102be 0x197613184130bfd 0x29f43adc5350fc1) (w 0x1dce3f988270a66 0x2b1c32e85af1055 0x20440af816102b6 0x1b523f9c8270366)))) (q (q (q (w 0x1fcc08f87bb0042 0x56c56385d50f12 0x6cc408815f02c2 0x6ce4138c870ee6) (w 0x5840ad86e7104d 0x9c39b45d582be 0x242c1e488e900ea 0x14d440187e114fa)) (q (w 0x22bc3c4821509aa 0x13940b2831d153e 0x209c26884cf09ce 0x57c0ad81b30f46) (w 0x2d2c2ea84d702c2 0x32345a541b3904e 0x6cc41384d3099e 0x16cc0d9c827190e))) (q (q (w 0x13562db81b289a7 0xc641898aa10115 0x5840ad84cf09a2 0x22c60385688117) (w 0x133c3b7880308ce 0x209c48684a3062e 0x208c0ad816102be 0x134c26a882b1246)) (q (w 0x6ca045c8270eb6 0x22e04588110b72 0x20fa0adc63d0029 0x2dc4e2415f8b6a) (w 0x50c25e416190b2 0x42c3e04143877a 0xc4e4c782f28367 0xc4618889390f29))))) (q (q (q (q (w 0xfe210cc2191011 0x9c34543178caa 0x133e1af8a7e8633 0x219a18dc08b0635) (w 0x22c24244d18116 0x100e0458402890b 0x26aa1dcc08b0771 0x22c1e544d38116)) (q (w 0x135604589d48797 0x109a0b1c08b02c5 0x22c42344278116 0x19560458a748bab) (w 0x126221cc08b0871 0x22c1f144998116 0x1b9e045893087c7 0x232a39bc08b1289))) (q (q (w 0x22c57d475b8116 0x1dce04588d88edf 0x2d723c4c08b10d5 0x22c5a647a38116) (w 0x1f860458b608f77 0x9023f9c08b16d5 0x22c4ca42418116 0x20460458a589007)) (q (w 0x2d5240fc08b135d 0x22c1ea48238116 0xa2e045828a87ab 0x1402413c08b1885) (w 0x22c1a045018116 0x20ae0458a428683 0xd2a300c08b0c01 0x22c442434b8116)))) (q (q (q (w 0x6160458184908f 0x33ea0ebc08b03ad 0x22c28f48678116 0x21ae0458b3c8a3f) (w 0x2d422fcc08b0bf1 0x22c01f48858116 0x1960458064807f 0x78a465c08b1981)) (q (w 0x1bc123408b8116 0x2054298881683c7 0xbbe1778586848f 0xac439588d98d3e) (w 0x156c21d8c750d76 0x6845d984bf017e 0x5449985650b32 0x1ad4312873d0a6e))) (q (q (w 0x20d415c80ea91c3 0x1ad431285990e56 0x23842dc80eb8e52 0x1ad639e85650792) (w 0x17f466d842f0d79 0x16e439580eb1876 0x322c38186b50e62 0x15942cc844508de)) (q (w 0x14cc39c8933121e 0x189439e8537002a 0x3ac31d873281d7 0x3ae499890f08c2) (w 0x3841c48201003d 0xac402d80dd0602 0x674150829b014e 0x7a222c137032e)))))) (q (q (q (q (q (w 0x18c06e80e10712 0x8040fc8ac3163a 0x2c7235ac13703fa 0x25ca41ac3010eda) (w 0x1ad456180630096 0x20d40fe820103f2 0x2cec2ae46b5826e 0x12fc2db86670d76)) (q (w 0x1c9c39482150a32 0x2d1241ac361006e 0x29fc2308835174e 0x16dc39f80250122) (w 0x342c62685b90e6a 0x26f241ac02706c2 0x195404e8327068e 0x29fc41a813700b6))) (q (q (w 0x342c28b837d0a3e 0x2e1c2e7434786c2 0x2c34305839f0e6a 0x99c18e8245137a) (w 0xd1c37180950992 0x29fc2308729042a 0x145c1be851f0122 0x941b08d0b189a)) (q (w 0x9c39f80370e4e 0x1eec57b43478b6e 0xd1e1b0834716de 0x173e3958cbd05e5) (w 0x1b8e3e480750b09 0x17a618383090bd1 0x38241ac4270bf9 0x2a22470c6550182)))) (q (q (q (w 0x23a615c8a83141e 0x242e183830912fd 0x248e183830519f9 0x1a8628c80a70d41) (w 0x24c63e985370ec1 0x24e6183830316a5 0x1f3a4a2c5af1765 0x242a4b1c7d30a66)) (q (w 0x24b458a490b8d2a 0x1cb43e587c90dc6 0xc1406280cb0b1a 0x1ddc05385350f8e) (w 0x1a544b18561041a 0x14c43e883070612 0x24c448587970fa6 0x1b8c013872c860b))) (q (q (w 0x1b8e18286511262 0x1f34275c4eb09a5 0x9439686cb1832 0x22f449887d3004e) (w 0x17f4205832b060a 0x1cb2365c9630dc6 0x1f343768027114a 0x131414c842d086a)) (q (w 0x1b8c2fe832b0d96 0xc14483893112c6 0xa6429a87c68533 0x118425442998fa6) (w 0x10b629b87d2860b 0x1f4a365c0271261 0x1b2c3e386e38a6a 0xa1c51489308d97))))) (q (q (q (q (w 0x19c20a87d50dda 0x1f242c283f71272 0xa643be83070606 0x1bb615b8bfc8607) (w 0xf2e1af83cb08b5 0x17562fe85d511b5 0x2242c582591451 0x17f4547840b09de)) (q (w 0x22454a44ef82de 0x2a3c27787d50f93 0x1b8c3e38a570bfa 0x1aec328869f0606) (w 0xc2410685610d2a 0x1d840b787cd060e 0xa643be8963085a 0x194c04483028613))) (q (q (w 0xc2447d80671812 0x1ebc365872d0216 0xa643be87cd006e 0xc0e4b1842d0ec2) (w 0x1cb4386812715a1 0x1df418389231596 0x1a5432f83030532 0x19c66543078bd2)) (q (w 0x263418387ca8613 0x22cc02a80510f2e 0x5bc2c2806711f6 0x1f443e387cf09de) (w 0x14d429986510d3e 0x17a434a86bb0a62 0x16c43e987d50fae 0xc0c14c877d0b6a)))) (q (q (q (w 0x2d407742999262 0xc1e16a84208607 0x4600881c1040d 0x5fa103c1c90f51) (w 0x10862c585890ace 0x1f12216c76f0979 0x16e440d45858b72 0x40c2c245e98f8a)) (q (w 0x32e22c2c1051036 0xf3402f46cb8b5e 0x1f744f1881280bf 0x1b8e40b85350a66) (w 0x32d2386c8f50d65 0xa7c076472d82ae 0x1b24080872a853f 0x32ca35ec6bd0dd6))) (q (q (w 0x2dc14f476190f6 0x119c4fd8bf4853f 0x47c4f683b28efb 0x15a444184f08f2f) (w 0x1ebe262859b1856 0xd262fe83491541 0x19d22c2c5850e81 0x4644ac47c7821e)) (q (w 0x20fc65d87a88233 0x1f2e42087c10f1e 0x211c25781e913d9 0x10a44518817073e) (w 0xcac205842f09a2 0x1d437e809117a6 0x1e3c175806700d6 0x3c40e9885c8f9b)))))))) (q (q (q (q (q (q (q (w 0x1e3c0e7868b0f9a 0x74e5e782eb1972 0x2f6c08180230e79 0xa142aa47cd8dfa) (w 0x1ce45df87188aab 0x12ba38cc813106e 0xe4464a47cf882a 0x243a3e8c5df11d6)) (q (w 0x324a3e9c4af074a 0x1f5640b83f31366 0x1f5e12288f501d9 0x11842408b45102d) (w 0x242e5498a5491eb 0x248e2fe84351105 0x4e461a8191013d 0x227a0c8c05b085e))) (q (q (w 0x307c015489f85b2 0x24c61af8980925b 0x19c44c7826110b5 0x3054254891f0f1e) (w 0xe7c1c186fd0dca 0x102c21a8593104e 0x1f042fe835d11b6 0x16d440b84670b6e)) (q (w 0x24c440485af1082 0x3bc2ed85a28707 0x210439e8ce7146e 0x28541bb82168953) (w 0x28dc3aa84a901a2 0x5f42ee89050bb2 0x322438e8841139a 0x1cf4077884d0c42)))) (q (q (q (w 0x322425481b505d6 0xbac077884d0c42 0x210423780d18e7a 0x5f6404871d0a0a) (w 0x3fc10bc5b1102d 0x521bbc71d0e7a 0x31342cd44a991f6 0x2bb45cc45d99856)) (q (w 0x2d7c66845db8f82 0x1ea438e873d0bb6 0x21045df8b488bb7 0x85438e873d0b66) (w 0x31c06580c10f52 0x1fe466b8cb88dcb 0x241c3108a0b1902 0x339c376861910ee))) (q (q (w 0x176c37e86e50f82 0x1cf4029804b014e 0x854060871d018e 0x1b963c780cb0f52) (w 0xf92413ca0b0ff1 0x1ea439e80a703a2 0x339c0658aed0e3a 0x5406080c70f82)) (q (w 0x205c06780ee83a3 0x21fc23085b1019f 0x130c2cd86690616 0x1d5401b87c119ce) (w 0x1cf402980a7104a 0x1c7406587a9018e 0xa8242dc2990182 0x146628c8197138e))))) (q (q (q (q (w 0x19a4185836106ee 0x1cf406080a70b36 0x32c3d48215018e 0xdde261885b0f1e) (w 0x14402588fb0dc9 0x1a6c50546e586ee 0x1e3c3fc821500ea 0x7444cf8037189a)) (q (w 0x12c05386e5002a 0x32c3d480c70e7a 0x2d243e041d186ee 0x1c7439e8ce701fe) (w 0x31c06081d106ef 0x1a6e0e481a483a3 0x205c13381050c3d 0x102c218808b107e))) (q (q (w 0x215c30f408b88c2 0x205a372c83f102e 0x1cf41bb81050906 0x216c1d28b4490b7) (w 0x210242dc73d08c2 0x2184576487f90c2 0x1e3c3e087cb0d46 0x20fc5a286710c56)) (q (w 0x1fe452e86fc8d47 0x19a23e5c8170216 0xddc5768ab50c26 0x24c601b87c10f52) (w 0xa0c40b8b2905fd 0xd2c241824b050e 0x11c09a8b250916 0x218410d8037009a)))) (q (q (q (w 0x24c4015805503a2 0x772125c765009a 0x5bc56781df0a1e 0xd9423086691642) (w 0xea4016845f08b6 0x17d4094871d102e 0x1f04125892907a6 0x1ea402a81d1006e)) (q (w 0x11842d786a28497 0x1744009448b88b6 0x2c8429d867103e2 0xea42458bbd095a) (w 0x4b43e08aed102e 0x1f9c3d4882518aa 0x1c7407b86db039e 0x205c2308c288917))) (q (q (w 0xebc4208a2108b6 0x1c74245873d156a 0x3dc36d87e70f52 0x7ac0f88224875f) (w 0xae44588659156e 0x21043e0881700ea 0x218409b81390e7a 0x25cc07b83af0242)) (q (w 0x74441287550db6 0xa643c787e70f52 0x4d44ef871c844b 0xddc4ef43af81ee) (w 0x34470848b8e3a 0x11c10683af0136 0x1a8a1d7c73d009a 0x205c230834b0282)))))) (q (q (q (q (q (w 0x26a422d83e706ee 0x210437388610b62 0x8439e8075075e 0x11c10681d1044a) (w 0x1e3c3d48055009a 0x8bc11181590462 0x1fe412587650442 0x88e2db883e8283)) (q (w 0x2e245f08a21102d 0x182c47188bd0d3e 0x99c26482450722 0x116c23085b7107e) (w 0x1bf43fc87e70f52 0x205c6418c38844b 0x11843e3871d0906 0x238c22d88bd0c42))) (q (q (w 0x1f0413082450c16 0x7443c789b3044a 0x1f9c3d48055041a 0x8960a086fd0ff2) (w 0x210464182a51505 0x7ec2d785b51322 0x2b540ee8bb1052a 0x2b3c12c84610a1e)) (q (w 0x28a40b7845f08b6 0x1f043f38bf70cd2 0x15402681d1006e 0x89410d81410f52) (w 0x1cdc19741418eca 0x89602a804d0437 0x1340e8821b0281 0x1f8422d414180aa)))) (q (q (q (w 0x1540e8804d1352 0x8c64c6859a8437 0x64a122c1d100aa 0x28a4457816f0b22) (w 0xa964c6868b0497 0xcbe43085b315d9 0xd2a1d7c53d1071 0x20fc42d86fd026e)) (q (w 0x1954241850d102e 0x122c39e43e78ff2 0x1f0408586a28917 0x120c1f3850d102e) (w 0x26a43d4848b0caa 0x1cf403a845b08c2 0xf9e3fc82a50f1e 0x2ad43e08cb904f9))) (q (q (w 0x16bc2d9832f086e 0x1d41f3884110c2 0xebc00a80270e7a 0xa943c78221045e) (w 0x134023820d048a 0x7440a0898d098a 0x50610d87f900aa 0x1a2a110c6551449)) (q (w 0x9160e8822f931a 0xa962cd816b1551 0x2ec2197c76d0b35 0x117c12282cf054a) (w 0x26342628141043a 0x23d2152c05503a2 0x269c41f87f9074a 0x1e3c37384370b5e))))) (q (q (q (q (w 0xc9420143af8e7a 0x1b9430f8c1107cf 0x1c741cb8655102e 0x11840e889a90966) (w 0x100e131857b130a 0xddc0858397102d 0x2d6c20144378e7a 0x84c2cd44039082)) (q (w 0x2ec41d78403107e 0x131410e878f130a 0x9c21b821f131a 0xa943e0804d03a2) (w 0x2821d7c0550282 0x13943c4800f0b22 0x20fc1b3850d0dfa 0x100c012839b02ea))) (q (q (w 0x2b040cd8ad90382 0x1cf421b83af02ae 0x134023820d004e 0x87c3c7845f130a) (w 0x7444c684c50282 0x5d615287c100aa 0xa9607b80f5086d 0x1544c681750d15)) (q (w 0x6843b2417583a2 0x74402a8365075f 0x1d9463d85128807 0x15bc5d8852f0806) (w 0x1541b289a9043a 0x2a6c178440383a2 0x12841f4859704b2 0x20fc0b284e10b6a)))) (q (q (q (w 0x1c7450984b303ba 0x21043c78461041a 0x12ce26182b10f82 0x2ec1a587cb0e79) (w 0xe5c44f80d516e6 0x10ec5d984c30966 0x1f0415289a9039e 0x87c4c280470eca)) (q (w 0x86c20183650fce 0x13402a814102ea 0x5d41b283af03a2 0x3560a081d100aa) (w 0x3543b285a70875 0x1540ba8365130a 0x2c5a06ac14103a2 0x1f0210dcbf70a86))) (q (q (w 0x1cf41bb810b10ea 0xebe40b86b3054b 0x100e39e839d0772 0x130c18585391071) (w 0xc7420144b39066 0x117c1e283cf07fa 0x1d4328890703a2 0x76c53044038e7a)) (q (w 0x13961ad83cf0636 0x1cf41cb83770d65 0xe5e39e8907075e 0x66c0c1840309ca) (w 0x73c3bb82af098a 0x3543c787f903a2 0x1fe40ba8396875f 0xebc0c443978f1e))))))) (q (q (q (q (q (w 0xc742868c11171e 0xf3c55783fd0636 0xd842628397078a 0x1cf403a865106b6) (w 0x100a0c4c7f90f1e 0x7440c4845f00aa 0x205a0c4c78f0ff2 0xd6e1cf83b9095a)) (q (w 0x304426f828b0b2d 0x207c33289b30816 0xc9c3ad83fd07ee 0x6f41ad839d063a) (w 0x3d455d81a501ee 0x154230842b004e 0x2bdc1e2804f079e 0x1fe40e8845f08ba))) (q (q (w 0xa2e0c488bd0ca2 0x6221cbc02709e9 0x5d40d24189804e 0x74414583610312) (w 0xd6c4fe80288313 0x74419389bd0776 0xb042e88c04834b 0xdf442086970a2e)) (q (w 0xc6c24285610e3a 0x270c0d284bf0482 0x13c1e284610f52 0x6960e88455079e) (w 0x8c2145c21f0d35 0xe6c62e423183a2 0x131422f8231048a 0x2372118c1d1131a)))) (q (q (q (w 0x270c1e281a5097e 0x744345863b131a 0x20ca0d2c7a9042a 0x12fc26d816509d2) (w 0x2842b082490e9a 0xc74205868f0b96 0x31bc43485dd0bbe 0x2d22050c0750d66)) (q (w 0x284122ccf50212 0xf443fc8049078a 0x1b6c02780270e7a 0x20fc2da8c828143) (w 0x1bf4080864b10d2 0x91455c43af8ff2 0x1b6c1d780a104b2 0x9c39e8075078a))) (q (q (w 0x28601283d10ff2 0x20fa122c24b0b35 0x2ad4067424b96b6 0x118424684810e3a) (w 0x20e431d83610cca 0x1f0467a84c31126 0xdc47d81c9040e 0x1cf402a88250eaa)) (q (w 0xa64012804f004e 0x7443bb859a819f 0x1ea410a80a0875f 0xdda050c0cf0f1e) (w 0x31ba1dcccf510ea 0x13140ed83b915ae 0x2843bb83af055e 0x1cf401280cf0f1e))))) (w 0x1541e281d1004e 0xa4050c3d10ff2 0x19f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950939722104838),(2,767611684168065468537604784168),(3,846849518089030855946956030024),(8,34563984847754646280370220166768894092),(9,52174349017582079009859655311515041832),(10,1425454),(25,14564114486),(26,12214255649),(27,1581239),(29,9150449855604658192552),(31,68007981018575742002372745),(46,41875063343124737692696056433512489110),(47,7933059316282608001174),(48,8117414168678488031372),(50,557121380504172481232485064840),(52,126035128903319903525101618),(63,8523224525002308313241),(69,36724365768592464933563436876993650713),(72,1753174),(74,69823436008529866393845783),(80,986404330763837552),(81,1008911880251703329),(93,69823362131477731657113646),(103,8080624277616216637552),(104,5111558456324874640076766598922266),(106,134155116896368),(108,123707273224246),(114,15705260122),(117,126943040793679835678834718),(125,864778000343892001),(136,4612231007312640450585),(140,11806208971939372015633),(142,1008911880117485601),(152,37782510945688660766023759),(157,15033229408),(160,120409006956656),(161,8302025743848468324497),(162,136355146301553),(166,262473513392659557448776220682),(167,1013431425616298014),(168,194620672491619),(169,1445724207648178236),(170,14905419600110310195234),(173,11678236702),(175,15100477552),(176,27506087995559712257204246),(177,12081004712),(179,10847144907794660253702),(180,9150517408498885935224),(185,4464634531228745654297),(186,120410416242800),(190,5111749117830972118311611035549722),(191,277330306866150144393750085666),(192,12282405017),(193,8523359635189951356974),(194,842274846687944858),(196,1062222377253576809115333083248),(200,8302003200008452776086),(201,1117019716349010086),(204,2150178081740865013046400839434271),(210,69823546688996508747825207),(213,11806208974138261200928),(217,864752707616120863),(219,460560846853634004508767567904),(221,1058472918306521134),(223,16643981391),(226,3732416480631746550397719739105311),(228,102816619552880),(229,1277980),(232,14698111088),(233,614080828111832955135581224991),(235,106115557032093),(240,122407096840658888262115334),(241,11437526309087280939033),(242,2398328957001978265617),(243,160950341171361687690084065306),(244,105562780344367),(247,1040432130981044275),(251,2271877479334687806636249575604240),(259,100617058910266),(260,37783396411920545747304477),(263,1121524415823536303),(264,127005874454574),(265,1121523315976298665),(267,16979460192),(268,15436824666),(269,102816283836495),(272,66196437188766992711262362),(273,12952993904),(274,986406529720017050),(275,112443752373287389384835154),(277,240188176272891670371462545434),(279,986403781008015514),(280,986403781008089200),(281,1121522765482352793),(284,138554908508349),(288,986399382491603098),(289,139098825392161),(290,1053966569900990614),(291,15705309280),(293,138555109056624),(294,8043645194137707954209),(295,7342195999587650764831),(296,15704752156),(298,1860019635412680746),(309,3894683212607615563933250237382682),(311,11806461178465904492561),(313,8265006121922577219617),(315,36574286156377732552253472),(316,100615985537169),(318,19647258430245742634549270),(319,139103053217825),(320,10671497263),(321,833266547921461360),(325,1053945129424076912),(329,14020088496555383291949),(332,67),(334,94905288935630121780789279),(335,27505276271257128777539606),(338,66195588507912117294997537),(339,69823841746828046554751146),(353,106390084321065885076029457),(355,458065623187141105205698052118),(357,29319808829436374502596625),(359,106115422871725),(361,118210050777247),(375,63145956778113885530151118148204986424),(381,8301958157414907936913),(383,136354878382177),(385,1288079523354763275),(386,1585388571379564624),(387,102816485187738),(388,1040432130980995095),(389,1135036313882026191),(390,14794739153262386675778),(392,1135012671697158205),(393,11806699912678475268128),(395,240186967199498103152007438358),(396,15705170079),(397,14228750536),(401,14462706763836066160646),(406,12765709898994048802842),(407,1053939081573384361),(408,103371201177208931308200006),(414,14430118089),(415,127008157278374),(416,4239479217460481894408915371786376),(418,1008925627570028688),(419,581901642010817729559694491678),(420,1040455773166624969),(421,66800678634040638034854036),(422,16644907145),(423,117570471175457090184601610),(426,623992510003987358888370241568),(428,12175328513094859710474),(429,106393294486940749314883616),(433,8670987648019868377263),(434,1053962723422486682),(435,292764215704543257),(436,262473514573408822846990909450),(440,517249969260297448407461202620828797698114),(441,1013428126947156118),(443,86871888494625),(444,12214255646),(446,15906595021),(447,111611974123661),(448,144296673199045706213600313230392679481376),(449,616565172479385886150687678576),(450,66498631741153310279942292),(453,12550840477),(459,1053958325174493343),(466,1589818500908843039),(468,123159127916625),(473,12987016787981905428497),(485,581898317464849825275187888282),(489,824246153520562329),(490,123709890822301),(491,8265105228602035347534),(492,503638508511075218679651362702857299361826),(495,11806208973589042167833),(497,986403230916870298),(498,1288061931168718877),(499,7933045821430000328857),(501,623996741207381471445099364500),(504,604181238061297173290005241992),(506,37783101264017565484982304),(511,1044962122311000233),(519,122408203798455938494070850),(524,3394610785512998518806),(527,36573585072016539659739153),(528,62476170250782487533876831007606669346),(529,102816485294234),(530,123709487775768),(531,136903762043084),(533,16443482301),(534,8302025743848803926161),(539,66196437098671904580444193),(540,136903761952921),(541,1058449279075868826),(543,8265073695708532621345),(544,37783396371375504717447200),(545,1117021912754937976),(546,52176965678715278363013741429708513330),(547,127005942538415),(550,10671497295),(555,10884029392041627942946),(556,8117553796213210980506),(564,15704907935),(565,37783396411922746716946464),(569,2028481148842970340611067096416262),(571,65590940765836210233147423),(575,1445688469694636058),(578,139103053766856),(580,1139539913039519898),(581,47758325821940379813298198),(583,4612208486017445355549),(584,15034073184),(585,123155973808224),(587,29319845736440270485577754),(588,139103053611165),(590,1135030266232520905),(591,10671595673),(596,1040432131183132718),(601,1135033564633096304),(604,1896081971361939544),(608,14430150809),(609,1884387),(610,1917155),(612,4464503917492159569945),(615,129207382008013),(616,119311441690777),(617,123709622509772),(618,123709622419609),(620,1035946124346056878),(629,8670983143871089336518),(631,113647550407924927855714425),(632,117655865139289),(633,14161477815),(634,128657021952174),(635,194071587733554),(636,213862125977699),(637,4612231004014038671389),(640,4482848325663525781442146834940040),(641,1135030264956944477),(646,1121523315976560841),(650,102815008759953),(652,581900130225687301397571428378),(654,13825703964),(655,1058466323519627468),(656,123617129618052973334986786),(657,309521583221999196218746953783),(658,32039412254177977467748358),(659,963870386419859479),(661,1139539913509036205),(662,1058458625931321514),(663,138554371571884),(674,1040445877025063113),(677,4612122917624928198735),(679,86871149756446),(681,968380033428308121),(682,136901480013993),(683,1697889498870243350),(684,63145347823020697107979014712485896223),(689,65289705903524282327285908),(692,4612231016111217016920),(693,157240296472607),(694,37782326473739374294351901),(696,1916975),(697,138555110105300),(698,138555110105268),(699,136355885252788),(700,138554908508340),(702,8523413693231168676015),(703,105565398114368),(705,15705358442),(706,1134993975837728793),(710,127008023109787),(714,15638143161),(717,1917158),(718,76169411027720789564817562),(724,9298276029017134923869),(725,9335110971469111836861),(734,37783396384898398629863446),(735,1666400589724663858),(736,14315123789751604543522),(737,1823994135250550790),(738,1842008533760032774),(739,15089887040847405711394),(740,123707340349597),(741,3449143),(742,11806461178467179749408),(743,96721149830542548432846878),(744,3547451),(745,1540281106246066246),(746,1040453024387555530),(747,3514649),(748,128657559052438),(749,56220880485830667054301209),(752,37783396384886302861164573),(753,3547423),(754,14499591230488700059682),(755,14647165183078376472610),(756,138546787385408),(757,14610325767817192390702),(758,120960977158295),(759,3186983),(761,87971601817753),(762,1013410532143874201),(763,2398342468350616248337),(764,1040451924875534486),(765,37783211944481459865616416),(766,127008090284239),(767,36574175444400737622622240),(768,103916399558813),(769,3615971714397513334806),(770,1445687919737495574),(772,1134968685258842203),(774,3547447),(775,101167351988383),(777,4685689757393953241241532473016346),(778,3416379),(781,9150449853955188408377),(782,15704719384),(783,36574286124867380446691360),(787,136129065463174158265326177157794008154129),(789,3547457),(790,3187043),(791,117269494288334069109948482),(792,3187015),(793,14647165200672710262850),(794,123616834470152191827386402),(795,14942313105852063088706),(796,15052993570294320398402),(797,129207382008015),(798,10603585566),(800,3187019),(801,104878779373510317423648799),(802,1540281106246066198),(803,7600923335263932129311),(804,3383631),(807,29319845736440270485192726),(808,3514711),(810,121510733349021),(811,623992510224929416717212721184),(812,3579060206902842753046),(813,3579064710499651502097),(814,36574175444400187866800160),(815,3514715),(818,1135036313882042570),(820,1884366),(822,4612231016111217008728),(823,12214460470),(825,11585118278274758623261),(826,11806208973589243494429),(827,277331515939597768003812868140),(830,1666395640714379335),(831,11437508292489815449622),(832,136351992635512),(833,13825916982),(834,1950094376806252576),(835,3394610782210772688922),(836,11806208971389213605905),(837,1917102),(838,26296202859679909463449626),(839,3416435),(840,3449203),(841,37782510941168016761815071),(845,8633918500243649020016),(846,66498483964537087903039633),(848,94909347827387610566189106),(850,2029367048982220718102),(851,116010759012502),(853,1932094823784398922),(854,29319808829440772280672285),(856,37783211921949166198521888),(857,1288077325875019807),(858,4685714518915744853115475097493534),(861,3383667),(862,864778000075456545),(863,118210453299357),(865,15200680102428179562528),(869,1139516271055732793),(871,1687659),(874,810742502202146832),(880,128655813443690),(881,1008924528125067360),(883,1139531116342476954),(886,11584848044704326213661),(888,7121285486749087408281),(889,8043645190834743615543),(891,554659403109128004602431799322),(895,106393220434204796455190560),(898,8633945479504779223065),(900,136352394870904),(902,1400667316559282207),(904,16644915320),(905,864778000343236641),(907,106390084357094681826557981),(908,623991301299312499258460430386),(914,12215115830),(918,8671005642625155195053),(919,9150593953747551846433),(923,8523382168583801094294),(929,15704965174),(941,76473081472792229632860314),(942,15436529718),(943,10201194520),(944,5111707020012651614580096152895518),(945,29319808829440770737152022),(946,1687726),(947,990895282853224588),(948,8117414171977224265882),(949,7708187196958688130282974519984208),(950,1040428282691272873),(951,123709286916241),(952,1139539913509396685),(953,1013431426891784399),(954,1116998272919207993),(955,1058448728716075162),(958,37783211994024354503131168),(960,106394622148047674540294161),(963,66498447071048940483936400),(964,121510599155912),(971,34155733486830477442940945),(973,9150593984536695742522),(977,6899906535768945041562),(978,1008911880251736097),(983,74962034455349986360827996),(985,13825671192),(989,106115557187752),(995,11806208973589243469849),(996,75264229494205337833234615),(997,67707741789491502785241119),(998,932328693266128929),(999,12986944724889504055321),(1000,86744006617557646042390553),(1001,510079052334516166011826659360),(1002,4543802030012650370544106719600672),(1003,16926990841650492131721238),(1004,529900603209179365515435851808),(1008,995413729243398294),(1009,15436726385),(1014,8043744286519219970071),(1015,1135036314150519003),(1016,203424282624101),(1017,8523238036351483216022),(1018,8265069192108837552161),(1021,1040432681274695703),(1022,1121523314097250473),(1025,1013428127551553686),(1026,1008911879848075288),(1032,8670956116774760267930),(1039,123709890977992),(1041,1013431426757615773),(1043,86446091813342930662580250),(1045,1139531115939823775),(1047,1062978719843835950),(1050,1121523315238363340),(1058,15435964432),(1059,116562259992721),(1060,1884334),(1061,1425511),(1062,3383583),(1063,2629919),(1064,981886980864598043),(1065,9150621011629736509529),(1066,9150593972441799458873),(1067,1117015863091658841),(1068,10551947470165694996502),(1070,2398328957551801262102),(1071,3449209),(1072,1139531116342124698),(1073,8264979067335235330075),(1074,9150593986187708997784),(1075,120410819068061),(1076,3247018815222586794006),(1077,1040455223813529757),(1078,36574286124865180886564896),(1079,710606902247952746125117874198),(1080,8486484160886587252763),(1081,2892063),(1082,986394433817034909),(1083,3383611),(1084,2892091),(1085,711647912471961630),(1086,309514329630138468605683433504),(1087,8080619746528529973360),(1088,1059731987518848873676346228762),(1089,1117019716349255887),(1090,68010083947400695183999121),(1091,74054565611136138632970388),(1092,981870488190722141),(1093,100616052662426),(1094,864776897878794299),(1095,8670739917045080899614),(1096,37782510941183411803652118),(1097,1884267),(1098,1288079525166710815),(1099,34395742009997939151490658874259922970),(1100,1117019716348993711),(1101,1008911880251637793),(1102,11437526296992653131814),(1103,129205167038621),(1104,1878033483897847834),(1105,1058460275534569670),(1106,1288082823433150489),(1107,2629947),(1108,309514328670813196232205615135),(1109,725165861937872960),(1110,8523229028602338467990),(1111,1044962122311065775),(1112,2398346971950310744086),(1113,1040434330542137494),(1114,1139513522008596634),(1115,8523364150336800006318),(1116,29319808824933322819051542),(1117,262473514573395310948597170186),(1118,3514721),(1119,2892097),(1120,1445708812874547232),(1121,1292586425543950368),(1122,3121473),(1123,176473763995674),(1124,3383643),(1125,7933018773990558343304),(1126,2842939),(1127,2580767),(1128,37783211917454912755327005),(1129,8265136760946588352608),(1130,29319845686888028388589600),(1131,33853022344527157685223464),(1132,68462949890891963628448042178331508792),(1133,1040449725382910154),(1135,118208171581473),(1136,8080574727575089422484),(1137,3383607),(1138,37783396371375504784556064),(1139,2629943),(1140,53175488817529231585871839403002150944),(1141,3449175),(1142,1292580927314640918),(1143,26599578080272879938953242),(1144,3383639),(1145,2150178081741049480487137934950431),(1146,871586260369445574250269958176),(1147,113262180835386),(1148,869293696008462448),(1149,1040432131183337622),(1150,1053969320760688806),(1151,1396148323769171990),(1152,9150593984536427307062),(1153,711654512695975969),(1154,3416445),(1155,3514655),(1156,2434136759790973803798492227059736),(1157,1040449724912812182),(1158,1135006073687965820),(1159,13825720350),(1160,113262583488576),(1161,13825998912),(1162,87971601793177),(1163,102815075917977),(1164,1139516821147631770),(1165,29319845722916825407553568),(1166,542278793642921171429886263318),(1167,1062978718233223343),(1168,1013428127752511641),(1169,1040455773166624921),(1170,1414163272303042586),(1171,87421375881240),(1173,3416411),(1174,71032435610619940699447454),(1175,1558296054712688666),(1177,15704768542),(1178,1044962120432017583),(1179,8486367051903113371681),(1181,6752256010987332444249),(1182,27506309415035391927640086),(1183,118761685475478),(1184,37222805922695227471906260298668179487),(1185,118761685950647),(1186,1121525514999652527),(1187,1884319),(1188,8486340030308973068315),(1189,74960485185573317100970048),(1190,1117021365952241871),(1191,37782916774043986778521632),(1192,128657894260832),(1193,1135030266030686301),(1194,129206173802669),(1195,127008023109721),(1196,11806208971939372072977),(1197,35062206468091818094813210),(1198,3039553),(1199,986375740105891990),(1200,968361341596418201),(1202,1711436585998450748),(1203,37783211921949165929889821),(1204,10671554584),(1205,3039543),(1206,102816753819802),(1207,4612231004014038630429),(1208,1135043456143368222),(1209,55616786528941771532173456),(1210,571996609764109550677863374870),(1211,1396148323836420118),(1213,106115086680118),(1214,7084369466306188484638),(1217,116009215451293),(1218,120960977617083),(1219,123617277192009961460531234),(1220,1013416029702013078),(1221,1135043459364593742),(1222,1058466323049865370),(1223,95667175825457),(1224,1008911879848984609),(1225,1544782504635138079),(1227,1013428127551529110),(1229,118761685950623),(1230,1058469622188712090),(1231,1687599),(1232,129207717552333),(1234,6936818032816577216652),(1236,120410617782426),(1238,1116998273120706712),(1240,1121496924475957398),(1241,819738702582046743),(1242,4543799548086983461989387053228064),(1244,12987016787981636993041),(1245,123707608785049),(1246,1058466322915647686),(1247,539779640192796327076872585238),(1248,15235342503),(1249,8670987648569691291822),(1251,173175229112346),(1252,1121520016703504534),(1253,2066283061724913590294),(1255,986391685037965471),(1256,1121523865061097589),(1257,126457663193152),(1259,1103511113872875695),(1260,16912449583),(1261,3579064711049474465818),(1262,6789108968389319205000),(1263,37781108803955435071840278),(1265,1040449725517127830),(1266,12765709902292852490266),(1268,623992811276126011666770133146),(1269,9150449851753615007760),(1271,29319698112917294823981078),(1272,12987052816778052313120),(1274,2398328957551801262106),(1275,86441553801713007995387935),(1276,1445724207111176252),(1278,87421510402081),(1279,113813010128967),(1280,123615100291544634567647238),(1281,14020088496554242416693),(1282,1008911880117420065),(1283,29319845736435318991872026),(1284,1013393482733314071),(1285,10551929453568162258970),(1286,945838393240854617),(1287,52174349017583590204059190791487496238),(1288,9298140877039728304144),(1289,9298023808193931911324),(1291,1121496924475826326),(1292,12987052816778589241376),(1293,13652184952591946137650),(1294,11437373169657520209951),(1296,1139534415481421978),(1297,869297544366366874),(1299,129207314800733),(1300,1040432681274695830),(1301,8043649714780571410522),(1302,9298140884736309698590),(1303,240186967199484584104573526038),(1305,3039579),(1306,1396148323836420134),(1307,1134992875521056829),(1309,29319845722916825407553565),(1310,8523364149783889698966),(1312,127008760471591),(1315,203424885522482),(1316,623996741318188052621787824276),(1317,11806461196059701379097),(1318,118761685827735),(1319,126456119107681),(1320,118210050654367),(1323,1040455773166624934),(1325,8523413693780991590574),(1327,14905428604010761609222),(1328,127008761258150),(1329,1058470171944542378),(1330,136355147202680),(1331,7748434238013682426006),(1332,1053941280395296874),(1334,981870488190181403),(1335,13651113082135461191735),(1336,127008090284233),(1337,7600923336368410181665),(1339,37782916796570231252451357),(1340,129204025663563),(1343,14765744330),(1344,37782289463144991374442527),(1345,11806479192865622130720),(1346,120960977617053),(1347,9298167906338033598497),(1348,11806479192865622065184),(1349,14462706746241732370438),(1350,12617998506),(1351,1044962121573064870),(1352,102816619479190),(1355,206716307021912),(1356,2454386980535678538050598802243609),(1358,9298217483319410770074),(1361,2164044604621735610521396770630932654875012678843390754845),(1362,113643491624268673533354039),(1363,9150593986729276547159),(1365,13825949754),(1366,129207784546474),(1367,12617969311018801094687),(1368,837768498281513018),(1369,7600896314770914394139),(1370,837756402579406875),(1371,29319845682366284872990737),(1372,3209985700644520198175),(1374,120407261962393),(1376,103366643802285),(1377,810742502202261534),(1378,8265069192108703334433),(1382,16644882552),(1383,1040455773099507878),(1384,100616455323807),(1385,102816753819818),(1386,101716571013289),(1388,139100771688618),(1389,13651612981694099316791),(1390,9150296712870456139806),(1391,118208238706845),(1392,106115355115578),(1393,15033172047),(1394,105564861620288),(1395,9187519004480523329721),(1396,8633787881006215995425),(1397,1134986279055695888),(1398,864793393506418749),(1399,846779545692618903),(1400,1058470170803527855),(1404,106115086909494),(1406,12987016787981905813536),(1407,65289410557456870878118033),(1408,65289410719586457463455889),(1410,136355079987368),(1411,37783396389387154447810586),(1412,968389379210002462),(1413,9298212975316300472413),(1415,1117015867252736089),(1418,1558295504688332826),(1419,1058448728715903022),(1420,12349530278),(1421,114910240571529),(1422,7121294485151041167390),(1423,9298167934925336166493),(1424,29319845686888028321480733),(1425,120410617364573),(1427,675606471069343827),(1428,69823362217046124644319377),(1429,103916131229846),(1430,100616052662429),(1432,1117015867454496920),(1433,56825306493165181198278796),(1435,127005942538409),(1436,963853890657984601),(1439,1135036313881641130),(1442,12987052816778924843040),(1444,12952928352),(1447,12617998487),(1451,120409074098346),(1452,124806650757288),(1453,138546586230896),(1457,12618117932005862875158),(1459,118209849516213),(1460,1040432681274720431),(1462,1040437628540108969),(1463,8671010152272834715817),(1464,8523364137141049614495),(1465,8375664084311025746090),(1466,1139513522210095258),(1468,927840490828922958),(1469,27808651527870649867649046),(1470,96768767647783),(1472,7600923335263932358715),(1473,7896044219949998620695),(1475,1008893188151312417),(1477,1008905284121591904),(1480,11437373169657520111647),(1481,1544767111539646486),(1482,10588822941716789379103),(1483,96722588789153246367678496),(1484,2398346975798534291481),(1485,10551974491763392094230),(1486,129665559276916373820473366),(1487,176479401689170),(1488,14497276083),(1489,15975443353523980795952),(1490,122408351372412926619615298),(1491,1008893188419747873),(1492,864774698855833633),(1493,9298217483319410811034),(1495,8264852999535111446559),(1496,98967590600816),(1497,1135036313881764015),(1498,123315045737123898500644930),(1499,1135036313881641003),(1500,9150512885652569923662),(1501,981883686357368922),(1502,1134992875521319005),(1503,4612122900030191558685),(1504,8634085138376321482785),(1505,702645112270495777),(1506,869293695673106552),(1507,869295894763380881),(1508,702645114417717281),(1509,7600743172038122463310),(1510,9298140900131283918875),(1511,1884207),(1513,1040450275608486038),(1515,103366643867802),(1516,15436333086),(1517,684626315714240545),(1519,1950091627960090650),(1520,113648325319798657569914936),(1521,14362042451),(1522,11585046203638290464813),(1523,37781330205429911982964758),(1525,67706967192906584519057504),(1527,15436873824),(1528,138554170458236),(1529,15704342607),(1530,12987070831177367224352),(1532,128658297012282),(1533,29319845736435318991872029),(1535,292764215570325529),(1537,15436562490),(1540,238046415151126),(1541,1058466322847604819),(1542,238046415151130),(1543,36573400654127493898756127),(1544,1117015867252408409),(1545,981871590654828571),(1546,118210050850999),(1547,15033172015),(1548,12987016787981636984849),(1549,27808651527885493341773846),(1550,8265123235304366096417),(1552,864778000343957537),(1553,9298023790048297885727),(1554,8634085138375918829601),(1555,1425487),(1557,1917134),(1558,1035907086716248113),(1559,981897974974726225),(1560,7600923336367873310753),(1562,7969961801733878521992),(1563,96723215973969593341706272),(1567,1008892085954682913),(1571,127005942538286),(1572,127005874397230),(1573,100617193644201),(1574,1040451924875927702),(1576,547232368480420023590592848008),(1577,139104664322228),(1578,869282149592932502),(1579,10588822942266880737311),(1580,1058466323519627465),(1583,215419400557778545337688121373),(1584,26296313544650700127199258),(1585,7674696810111240904840),(1586,932332543704309809),(1587,102262098026547),(1588,1414190210337841178),(1590,9150512907648506642489),(1591,3210102802481504583711),(1592,96722736381093845670412320),(1593,13892837422),(1596,12765583798203610259485),(1598,123314123386405015691821122),(1599,117269494288329120636485649),(1601,1008923974476628057),(1602,5111476741704180820285379183902749),(1603,1425521),(1604,96723363592960381469196320),(1605,9298167939323516395550),(1608,1013426478417846350),(1611,1022419932032606358),(1614,869298093518168209),(1615,1139535512979595432),(1616,304928893974004401313958241800725153874064),(1619,11843354666614263267366),(1620,8043465012764586795031),(1621,916151800548384049512738865168),(1622,916150590515489564037988368414),(1623,8043600154838469697559),(1624,1040455770481967273),(1627,9150449851754554531870),(1628,1116998272918880313),(1629,96718677800160054364004384),(1630,864777999537807390),(1631,7932928700348474990728),(1633,9298140911124588765262),(1635,15705047104),(1636,27506272463000450896314394),(1638,13651613032277540520018),(1639,15436611648),(1640,12953026672),(1641,138553901154417),(1642,16913318012),(1644,8276094665860160089353458796740640),(1645,96217871818782),(1646,6936818032816577257612),(1647,86871150305310),(1648,4464634533428104454169),(1649,15704997946),(1650,8043645194136902647841),(1651,711654510548230177),(1652,12987485177736650776608),(1654,16644685944),(1657,12885426223),(1658,864777999538323489),(1659,111830250545357214578073655),(1660,127008761389254),(1663,106393737132202688451706912),(1664,1425515),(1666,128658297323616),(1668,309512515282083774287235506198),(1669,129207314800791),(1671,13892722801),(1674,103366643785774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506467 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6243f9818504ad 0x13c18986291092 0x255415880a107a2 0x273c0e8839706c2) (w 0x1f521d7c055019e 0x1f0401b8c551312 0x33c1cb8361075e 0xf443fc804f03a2)) (q (w 0x26f4127873c872f 0x1e3c27a802306ee 0x1fe41e2803710ea 0x93c4de43af908e) (w 0xee61e284f5049f 0x2ec464b85ab0cc9 0xd845ab863b037a 0x74434d8bd71656))) (q (q (w 0x50a1fbc055009e 0x205c24182fb09aa 0xee415283770f9a 0xebc3e080230e7a) (w 0x1241e781d1108e 0x2841e887f900aa 0xe5a152c3f70f1e 0x74415280cf13fa)) (q (w 0x7444fe40cf809e 0x6942a08832854b 0x33c0508015072f 0x256445f835a875f) (w 0x94c2718259137a 0x11843c782a504ae 0x18ec1d780290986 0x13c3e0868b1386)))) (q (q (q (w 0x28400a8055079e 0x130a152c6db019e 0x33c05089c3034a 0xdc1cb878e834b) (w 0x33c0508015054a 0xd6e050868a854b 0x1f041bb8ab501a1 0x1d6c19380370482)) (q (w 0x8c26184610f1e 0x270c31d81a5137a 0x211c1ad850506c2 0xf3c05080cf054a) (w 0x74411780a183a2 0x13b20d2c027019f 0x59465c850d0442 0x88612489770b36))) (q (q (w 0x263426286170b96 0x85411f81d10142 0x882117c0670f52 0x2844c684c50c0e) (w 0x1ea410a823f03a2 0x16d440b422180ce 0x141c59185a2854b 0x218442087c10572)) (q (w 0x24143d4898d1072 0x854117829b0442 0x218442087c10572 0x8863d481d10142) (w 0x8be035810317cd 0x16c37e835b84c2 0x1ea43e0822100ae 0x21040a081a50e7a))))) (q (q (q (q (w 0x8860e880a110c2 0x4042da8c830125 0x175c34f86db17c2 0x182c47185d9004a) (w 0x33c3d4898d12ee 0x1bf4035805910c2 0x2840a0805700b6 0x1660d2873d03a2)) (q (w 0x164049c2670445 0x74402b805b0dfa 0x16611081410142 0x24e11080930df9) (w 0xb8417c81a7065d 0x8041bf410183ae 0x40406e83010386 0x964049813708be))) (q (q (w 0x74405080cf131a 0x24e02c80430442 0x20fc6088b5b0b11 0x218403e85b90b6e) (w 0x109a067c1d10142 0x17f4441865508b2 0x1a7c067808d0692 0x24c4bb88e30b36)) (q (w 0x1314110805900ce 0x1ea40e880a1131a 0x176a02cc1a5047e 0x277c668408d956a) (w 0x166c49187f900ea 0x1ea410a898d098a 0x241c41340938e3a 0x1bb42cd86191246)))) (q (q (q (w 0x23437e80930f82 0x16438e8377156a 0x131410a81a50e7a 0x1ea40e880a1131a) (w 0x164118878e80b3 0x35443a40598142 0x121c18387c10af2 0x9c1bb843710c2)) (q (w 0x164050898503a2 0x1640ba88748127 0x26a42dc84a0819f 0x24640508985019e) (w 0x40602c81d102ea 0x44637e81110445 0x84c35b8965107d 0x20e429c88330312))) (q (q (w 0x11844c6828b098a 0x210415880a1130a 0xaa41668bb11232 0x16416781d102ea) (w 0x69403e8110834b 0x11f41f7881700ae 0x246415888410202 0x33c38e81750552)) (q (w 0x1640e880a1130a 0x17f4213888280af 0xbc42cd86290312 0x26a44c6828b098a) (w 0x24c05081d100b2 0x1f82067c0570f82 0xc4650410180fa 0x32242d181b503ee)))))) (q (q (q (q (q (w 0xc6c31486b707de 0x84c01381890caa 0x210408084b30a1a 0x1bf42da85a70872) (w 0x32e412f825b04c2 0xaa415880cf04b2 0x26a426288250eaa 0xa2c3c7898508c2)) (q (w 0x73c0e880a1131a 0x15c3e0809300b2 0x2844c6868b02ea 0x314c2bc403183a2) (w 0x35402a898507da 0x15e0e882a9043a 0x86a02cc42b08b5 0x24e01887e703a2))) (q (q (w 0x24c02a805901a9 0x50402bc1d100ae 0x19a44cf84a880b3 0x28842da8be08127) (w 0x2da412c8c090d52 0x1bf408187f900da 0x19a2036c0370f82 0x13c03640a18062)) (q (w 0x150c00a80a111f6 0x1cf401887e703a2 0x23ec334406d80b2 0x28603d80590062) (w 0x1d9201fc03f00c9 0x196018806d0142 0x71c01f837f08b9 0x4e424180e101be)))) (q (q (q (w 0x16c4420406d80b6 0x1b2067c48b0143 0x74406784830bda 0x2102036c0570f52) (w 0x16c43e08cb9045e 0x1bf43c785b90b6a 0x1e3c10a807500da 0x1cf402b87a900ca)) (q (w 0x1f4445240658ff2 0x1f0401b878f0fa6 0x1bf43e58c83020a 0x205c3fc873d0fce) (w 0x33e46786b280db 0x2a240bd825b0026 0x16bc4208a830572 0xf3c18d4013904a))) (q (q (w 0x35632a845b099e 0x4465cd88cf0dd9 0x1aec12c89d10ab9 0x4c420862117ce) (w 0x1c7406a84fd0b5e 0x16dc3e0810b0222 0x102c6088acf097e 0x1ea410a881703a2)) (q (w 0x19a43fc807500ae 0xc44cf8c2b0d9e 0x42c078401382ca 0xfea0bac07510de) (w 0x1f4c0c4c3911326 0xa245d841a580ea 0xcfc05241a7851a 0x16c06a8137001a))))) (q (q (q (q (w 0x7740ce81a706ee 0x69408486db0402 0x59400981750f82 0x1fe439e87e703a2) (w 0x19a4032806d102e 0xc44cf80151856 0xe44182845a8027 0x5d61fc83fb078a)) (q (w 0x1f04420810b11d1 0x5d460885b70b5e 0x194445e86150c42 0x924305860711c6) (w 0x1d4367899f0026 0x1f9c0e88825042a 0x205c3fc873d0f52 0x4e018805700ca))) (q (q (w 0x69647d8a1705fd 0x4c3c7807b0125 0x164018806500da 0x10c4125808a8027) (w 0x218432a83290802 0x22437e878f011a 0x116c4d487370202 0x74400983d10cd2)) (q (w 0x4e39e80570062 0x19c4d985f90ff1 0x16601886690026 0xccc210812710ad) (w 0x30dc41582f10362 0x21042d78489107e 0x7443aa80f717ce 0xc43f3853f1856)))) (q (q (q (w 0x1f1c38e869f0026 0x1644bb88e30c42 0x1ea43c78261011e 0x2f9c43f406580ae) (w 0x8407a8bdb009e 0x18843e3871d00ca 0x98402c897711c6 0x15c3d481d1011e)) (q (w 0x4c018899f002a 0x181433a40658f1e 0x12b443c8a0e8117 0x32e42d78bbd1642) (w 0x1c743c787c1104a 0x2b42088472811b 0x22f449284af095a 0x1884314807710ee))) (q (q (w 0xea404686750116 0x1c7457687f9102e 0x257c2fc80f7025a 0x1bf403c8abd0042) (w 0x20943aa878f00ca 0x1b3c33480570f52 0x4c018899f002a 0x24a032c2990f82)) (q (w 0xc402b80850282 0x5d43fc408d8026 0x26242fc88171906 0x22f432887e703a2) (w 0x1ea402c89770c16 0x20fc37e826700ae 0xc433480650b6e 0x2b6046878f0026))))))) (q (q (q (q (q (q (w 0x1fe45f0827f11e9 0x2b4027808708b6 0x182c47188bd0d3e 0x1bf402c826712ee) (w 0x1e3c02b87a903a2 0x23403285b7107e 0x1e462a40578026 0x4c046806500ae)) (q (w 0x2c4135405983a2 0x484096871d102e 0x3154032c0f5052e 0x20243fc83c900f2) (w 0x2bc1ac40ad80b2 0x1884464832d0896 0x34042d788411912 0x31fc0138641131e))) (q (q (w 0x10341d483a7075a 0x22243b18781095a 0x48440b86db0e3a 0x245c4dd851501ee) (w 0x20941e480ad0f52 0x31543e080591012 0x40614c87f900f2 0x9c4c785af1911)) (q (w 0x222422583930fce 0x3dc09088171822 0x1ea448b89bb0a2a 0xf24056864507fa) (w 0x199c31588f11192 0x16440481010ce2 0x1fe403c8c550f82 0x28dc1b689f8815b)))) (q (q (q (w 0x16bc29288411912 0x24bc2258c11015e 0x205c38e88890702 0x245c4dd843f0242) (w 0xe343e080790eaa 0x16440487f90792 0x1943d441018532 0xf2429e85410202)) (q (w 0x1e462a80591012 0x1fe43c780ad00ee 0x189a032c8c9002a 0x12ac256825b058a) (w 0x199c4ac83130d12 0x5441287550c42 0x222403282990db6 0x484096871d102e))) (q (q (w 0x8c4c7891501ee 0x1e462a87c100b2 0x1963b287f90f1e 0xd4c2e28c7d0ba5) (w 0x24bc22580af0726 0x199c47888c90792 0x205c1d48889095a 0x3dc090812d0e3a)) (q (w 0x9c01087e701ea 0x1fe4056807700ca 0x16440488250eaa 0x19614c878f00f2) (w 0x22242568aa31641 0x4b438e88170752 0x3d44b0888d01ee 0x9c16980210f52))))) (q (q (q (q (w 0x31543e08059039e 0x1de032878f00f2 0x2f4c42440ad8eca 0x258444440af80f2) (w 0x256431488bd0956 0x10d440b8cb9023e 0x1b6c057840b085e 0x1dc00a80ad0046)) (q (w 0x31543e0805900ca 0x3054576406580f2 0x1f0420580971476 0x1de02c88890e3a) (w 0x1dc5e9823305fd 0x15b44204077902e 0x87c1e487a90b5e 0x1644048a17041a))) (q (q (w 0xac45eb8aec812f 0x1c743e08c111476 0x25c02c88171112 0x9c4c780770ff2) (w 0x4a403c8c550f82 0xf4c444871d1116 0x16403285f5102e 0x2c41068bde80ef)) (q (w 0x81c0d2867115da 0xea401684ad0392 0x205c38e888900ee 0x17d41e980f70252) (w 0x202462a80651116 0x2202032c07900b2 0x45c50684ab117a 0x1f0438e87a91112)))) (q (q (q (w 0x1de41f803715da 0x2024440865f125d 0x2bb43e080590f52 0x29c06280b9006e) (w 0x1b6c0118092812f 0x24843fc80970226 0x205c01b87c10e3a 0x2e40288a1700ee)) (q (w 0x1940538053018a 0x28204bc07900b2 0x1dc40b809708de 0x29c03c8809142e) (w 0x164062805300a2 0x1de03280b90e3a 0x11bc44482171081 0x2e438e80591012))) (q (q (w 0x15b4050409780ca 0x2b610a88090792 0x14c05689210ff1 0x1c7402c80c50f52) (w 0x1dc3c780650172 0xf242b640ad812e 0x1ea402c8809042a 0x45401186da815f)) (q (w 0x2122080c8170e3a 0x1942c68113804e 0x16bc60841418ff2 0x2bc42083c9036e) (w 0x2024080814107e6 0x2e438e8059018a 0x25c03b878f00ca 0x27a057c0ad102e)))))) (q (q (q (q (q (w 0x125c2058c11051e 0x205c053880907e6 0xb0466841018fce 0x454104883e8283) (w 0x1b6c20584351082 0x5401084050b66 0x4ac08087f9133e 0x1ea4029804500f2)) (q (w 0x2e438e8059018a 0x2b440b809700ca 0xe3c2564079815e 0x186432f88bd18f2) (w 0x2bb461f8101924a 0x2bc3f380790f82 0x1e3c04b80ad102e 0x2e43d4871d00ee))) (q (q (w 0x202403280a7018a 0x4c43f3406580b2 0x1b6c420802308ce 0x20245d4811b0b66) (w 0x1de59c87f90dfa 0x26cc35d8ccd0af9 0x1f3c45c866700ce 0x19a400a80210752)) (q (w 0x128c1e486fd133e 0x9c411340798ff2 0x1934315868f05ea 0x1a640a880070ca6) (w 0x31fc31b862d0c62 0x20fa04bc2990762 0x7a404b841f0b5e 0x119c42085b30f82)))) (q (q (q (w 0x15041c0846508c6 0x1b6c01380151a02 0xf2437e88250eaa 0x1e41c687f91672) (w 0x164404806500ee 0x1dc03c80230532 0x1de02c880900ca 0x16c441f8b5b02e5)) (q (w 0x222c03cc78f0b6a 0x1dc40b80b9024e 0x1fe402c88090792 0x5203bc0650dfa) (w 0x2b601080978502 0x31401b81491115 0x205c64181b7136a 0x16440487f90792))) (q (q (w 0x19437e86db021a 0x167412940af8e3a 0x4c601b821f0b62 0x16c4464832d1081) (w 0x5d601383130c42 0xb20d2c0370f82 0x2c40d286690c26 0x1f0409887a915da)) (q (w 0x1644048037010a 0x1bf436d810d0ff2 0x2b4057871d00ca 0xf2403c402d80ee) (w 0x1bf401680788263 0x20243fc83c900ca 0x1dc05680af00b2 0x1e611f8130805b))))) (q (q (q (q (w 0x24c3e08aed02e9 0x31403c878f006e 0xb4053804b00a2 0x2b436d810d015e) (w 0x20243fc80770e3a 0xb603286fd00b2 0xed401388b71091 0x18203bc0871006)) (q (w 0x26b414a837f1656 0x11841cf85af11b6 0x2fd425584af1082 0x5b408c8629117a) (w 0x222c12b82590292 0x163402a84f30816 0x5442489e317a6 0x202401180270db6))) (q (q (w 0x1f0403286fd00b2 0x21c03b843f102e 0xa82030c037005a 0x7ac1ab8449029a) (w 0xbd41ca8ccd03e2 0x174432486bb07be 0x12bc33886670c56 0x1f0441288170752)) (q (w 0x5410387e7006e 0x25bc42040af8db6 0x49c41f85b10e3a 0xc7445780af1392) (w 0x165401080f70816 0x222c202840904b2 0x14402a82071452 0x1b3c0498015041a)))) (q (q (q (w 0x2024030899f0cd2 0x21c03286fd00b2 0x2c40f34061805a 0x1f0438e8aed04c2) (w 0x1ea407b8133024e 0x16c427d8840815f 0x1c7402989c9107e 0x20240578adf01ea)) (q (w 0x21c03286fd00b2 0x1e3c01682d30f52 0x4664cf801500c2 0x406080814115d9) (w 0x1c744448bc3014e 0x1644048adf01ea 0x1ea43f3808700ca 0x1843c7802d05a6))) (q (q (w 0x46440b899f002a 0x222405881008263 0x4063d488090e3a 0x4ce23388c11505) (w 0x1a2400281eb08ad 0x19c4315860d05ea 0x215c43684af0ace 0x4cc42085af107e)) (q (w 0x1f0436d83a904c2 0x3dc08086bf0042 0x85408c88170262 0x14fc00a82d30f52) (w 0x20943aa87e7133e 0x19437e80591012 0x406030878f005a 0xbd438e812318c9)))))))) (q (q (q (q (q (q (q (w 0x98407b81010f8e 0x19437e80610f1e 0x296c1e28a468233 0x1aec013884913c6) (w 0x21c3e081190c42 0x1e3c10a8101005a 0x33a4202411980c2 0x19cc1e28619117a)) (q (w 0x22242d988410ada 0x205c08c86bf0e3a 0x202414b8215015e 0x21c03286fd00b2) (w 0x3dc030878f005a 0xf0c1c18864815f 0xabc28788db067a 0x296c1e6805500ee))) (q (q (w 0x1a2c01185fd13c6 0x19406282d31092 0x404030802d010e 0x9c51e884880c3) (w 0x40403087a9015e 0x2022016c02d010e 0x213c359406180f2 0x2e62057c5cd00ef)) (q (w 0x4063d488510572 0x220408cc9071129 0x1f0440480890263 0xb439e8851006e) (w 0x4c20a0c7a900b2 0x2024016873d10a2 0x1f043d482b900b2 0x6ac0a64131806e)))) (q (q (q (w 0x142c13682690c42 0x58437e884d002e 0x1ec076829f04fa 0x1fe41e4813100ce) (w 0xae454088250282 0x1ea4016873d10a2 0x16440480370f82 0x16d42de883e8263)) (q (w 0x2024033807b0dfa 0x50602c80370f82 0x2a4412982d90309 0x52610f80bf17ae) (w 0x5220a0c1310282 0x4c40a087f90112 0x26463141318142 0x94c04983bd0286))) (q (q (w 0x1d9c02880bf05ca 0xfc2d8805b01be 0x1bf40c080f700f6 0x33d43e0873d0206) (w 0x24e01680370262 0x24c1ea84b115fd 0x1bf403d805b19ea 0xb439e81310206)) (q (w 0x29ba049c0370f82 0x2d6c3d481318d1e 0x2abc41f80bf0c9a 0x1cf4205843d110a) (w 0x16c049878f005a 0x16440483c90b62 0x50e25a8c508283 0x50c25e83f10edd))))) (q (q (q (q (w 0x2ec400580a50316 0x26920a4c13905b2 0x4e402d8b4f007e 0x2fc18385750292) (w 0xfe2da85b100b6 0x1fe423084c10859 0xae410a895b160e 0x202401f87a910a2)) (q (w 0x1e3c016873d00b2 0x20fc5ad88410126 0x1f042d881390b6a 0x5043fc403f8b72) (w 0x3ca01fc03f085e 0x1622079c07510a2 0x3845ad82d11972 0x1a7c07980bf0b62))) (q (q (w 0x2abc32988f10bc6 0x1fe441f84950792 0x102c217843d09aa 0xb439e80591012) (w 0x4e402d80930f1e 0x12541c284bc81e7 0x2b0400f89a48283 0x79435880150562)) (q (w 0x1f0465c8cf516b6 0x1cf42da85b9107e 0x210436d8093005a 0x5043c384610b62) (w 0x2fc01f805b01e6 0x24c3c780750272 0x210200fc02d0e7a 0x1f0465c8cf517ce)))) (q (q (q (w 0x1ea42dc85b50b62 0xb439e8075003e 0x7e01f80930f1e 0x644007834306e5) (w 0x52603e8141986a 0xfc079801f0ff2 0x17f42cd401f8272 0xfe5d087771856)) (q (w 0x208c47282b10ed1 0x1e43fc40f38816 0x1e3c02c806080f3 0x18600f86fd0126) (w 0xfc00a81d3133d 0x3cc016873d0206 0x40c4208101017e 0x1f0465c85b1107e))) (q (q (w 0x1843fc85b90b6a 0x1e3c02c802d0e7a 0x18600f86fd0126 0x210408080bf007d) (w 0x5402c85b10976 0x1f0437e826103ca 0x1e3c00f8a09027e 0x18409e86db0126)) (q (w 0x1f5a01fc02d0e7a 0x1863d48851042a 0x7c37e803f00f1 0x16440480930f1e) (w 0xfe5ad815e803f 0x32e441f8ce71909 0x11bc2dc85b50f82 0x1c7440485b11082)))))) (q (q (q (q (q (w 0xb411f8059003e 0xd54573888280f3 0x5f460a84d9098a 0x16439e8a6d0392) (w 0xb401b87c119ce 0x3ce54087a88127 0x131407982450029 0x2104673873d1012)) (q (w 0x342079c0370f82 0x1cf453680f30a0a 0xb401b87c119ce 0x164404884108de) (w 0x1e3c04980890e3a 0x2342049c01f00f2 0x24c3fc83c9007e 0x1cf438e88091082))) (q (q (w 0x1e3c01b87c100b2 0x16c4016801f00f2 0x32e403a827c803f 0x2a0201fc7c10f1e) (w 0x1f420240938216 0x40614c840e81e7 0x171209cc2990b85 0xa64319413d8532)) (q (w 0x57e14c830c827f 0x18e20bac2990c6d 0xa64001417d8532 0x60614c81e08007) (w 0x28020c2c2990701 0xa6433b41a58532 0x6ae14c8ba4834f 0xd3a0d8c2991769)))) (q (q (q (w 0xa641b841b58532 0x70e14c8c7c836f 0x18ba0e3c29919b1 0xdc2bf41c98532) (w 0x7860748bae83a3 0x2fea0f2c109156d 0x14ac5d541e781fe 0x7860f08940840f)) (q (w 0x2ea07cc0f91531 0x7443e040bb85a6 0x1d44768a0a842f 0x24cc03a87428437) (w 0x1e141d986c48443 0xe7c46142238f1e 0x1b7a113c24f0d66 0x308c08383d5085a))) (q (q (w 0x1c0421785b90f8a 0xc3c3a080f70b0a 0x14d4420422f862a 0x26a119c7eb0463) (w 0x243414480630072 0x1f1407b82050406 0x26604c893e8073 0x16c0eb830101ba)) (q (w 0x211c01c80410016 0x1f1400d831501ee 0x4143808a870216 0x8bc40d81090dbe) (w 0xc6a01cc2330e82 0x10140248aff0982 0xe42688a870407 0x80c611422f8b72))))) (q (q (q (q (w 0x1c042688741045e 0x17a201cc0390b0a 0xe436f81070212 0x19fc2c440398e82) (w 0x14c4420420384c6 0x11fc179422f907a 0x9840358060848b 0x166c4918c2a80c3)) (q (w 0x24403086fd098a 0x1ea410a88510d1a 0x1ea44e38924849f 0x8fc365426990a2) (w 0x9a415c884105d6 0x99c377426b8f52 0x151c3b5426d8fd2 0x16242c384a7094a))) (q (q (w 0x238c45e89050d3e 0x9c651a860b0c0e 0x1bbc0138025170d 0x8401386cc84fb) (w 0x9fc29a86da84ff 0x1ec2140c0210236 0x336c5c3428b804e 0x41404784a30502)) (q (w 0xa5e2d986088503 0x414140809702b5 0xa0400a85370db6 0x127c4b440978236) (w 0x14d4366411b812e 0x46c48781090db6 0x1b6c084873c82b7 0x12c44385728503)))) (q (q (q (w 0xa244b9804d047a 0x2e1c07b82df00c6 0x1b7c5758270847b 0x1b1c0ee825902ca) (w 0x7e4167819d0602 0x1b6401b803505c2 0x16dc39785b30a62 0xa0429b80150212)) (q (w 0x9c6251811b01ee 0xa66144828d0da9 0x284211ec23d0da9 0x15742d084bf0616) (w 0x185c43b86910d5e 0xac457582150536 0x2dbc18081970d8e 0xa6411e81fd0eda))) (q (q (w 0x16cc39786df04e2 0x42436c86d70b6e 0x2e1c01b803501ee 0x14c4299815b0946) (w 0x46c1408537002a 0x12fc1858c8a847b 0x1a44357855d0b42 0x854222861710ee)) (q (w 0xa34180888f0562 0x25c449981fd0eda 0x542d987410b6e 0x1ad40ec830084e3) (w 0x17f43984299963a 0x28b42b4840b0826 0xa24561819d068e 0x1cfc3a082710532))))))) (q (q (q (q (q (q (w 0x24cc39c85b70b66 0x14dc2998015047a 0x46c5c3815b0502 0xdc01a84a301ee) (w 0x56e13f80148237 0x240c36d85370a6a 0x4540e5423d8236 0x5208dc11b047a)) (q (w 0x1f0429b85350516 0x226c07b85f2847b 0x46c04b8805140a 0x8400a42718946) (w 0xa2e138899f0503 0xa2c14cc02304e1 0x6ce0d9873c8583 0x42c39442c58a6a))) (q (q (w 0x42c3e242f98f2a 0x10e405242ff8e82 0x25c43642918522 0x1bf440b826716b6) (w 0x21b2182c78f107e 0xea429a811b1316 0xb34546430784ce 0x6845b782cf16b2)) (q (w 0x3040e5430d9766 0x99c48780f90627 0x15a43a0432f814e 0x140c0e580f90e6a) (w 0xd8402b80c70182 0x15e0538267011e 0x15e02b80c7065d 0x14d43ee8021060d)))) (q (q (q (w 0xe4426440218af6 0x23c3f383050f52 0x155c2c440f98af6 0x3e429a898b0f32) (w 0x3e603782670af6 0x5cc5c3886912e1 0x26341e28025004e 0x16e4186805701f2)) (q (w 0x1bc2bd808f006e 0x29042c540578b66 0x23c4306869f03c6 0x25d418e83fb0ca6) (w 0x99c0378057098a 0x25d41958c2a80af 0x3e626280570122 0x3e40338c4d1855))) (q (q (w 0x147a02bc0570122 0x17e207cc5fd1662 0x14d41254087810e 0x319c3c741739316) (w 0x2dc50387b083c7 0x14d4404424b8572 0x1ac3eb43058fb6 0x119c1188cc2860f)) (q (w 0x99c183430d860a 0xcf64568a28865f 0x1732197c215065d 0x72219fc925114e) (w 0x22f418189f1036a 0x119c3ac882d120e 0x22745be82a0836b 0x52181c60b0c32))))) (q (q (q (q (w 0x2dc3ca4347926a 0x3044c643498f6a 0x1d7c13e434f87a2 0x25c2518537002a) (w 0x1bd213ec0970dfa 0x305c00a4353884a 0x43424986d286ab 0x9f41a988df0e2a)) (q (w 0xd5e27d81ca86a7 0x1f721a9c5b906a5 0x205c29a8359804a 0xd4c13e85b9170e) (w 0x2faa13ec27d06aa 0x204a1a9c301178e 0x150c2a087dd151e 0x9f62dc827c86ab))) (q (q (w 0x9f4005828d197d 0xb7c170890c86db 0x16cc03e803886e3 0x643b3403984fa) (w 0xc041448bbb06e7 0xb841b943779456 0x119c1a982891716 0x9f42dc803906ee)) (q (w 0x304230836d01ee 0x38c00c81628073 0x9f418082890072 0x75c230836d01ee) (w 0xdb40eb403986da 0x23842198b0081c7 0x9f4071807d00b6 0x26428040e381ee)))) (q (q (q (w 0x58c00c87671666 0xc04144807d00b6 0x2661b680f704fa 0x2dc10a8b071789) (w 0x2c7451583711562 0xac417182df05c2 0xd401c80e30132 0x337201cc36d006e)) (q (w 0xb4414481630032 0x3dc13e80390de2 0x1441f5403986da 0x13443b380dd0936) (w 0x32fc04f803d086a 0xf6144806300fa 0xf404cc53711f1 0x80400a80f704fa))) (q (q (w 0xb7c04c403d8072 0xe41008015007a 0x14d41ac80148073 0x16e407f88170a6e) (w 0x5201cc0390396 0x337c39e403d804a 0x3fc38e40398072 0x25ca04cc8170e7a)) (q (w 0xa24071c15900fa 0x2e9c13e80f700c6 0x9f20ebc5b90072 0x46c5f7435380fa) (w 0x61c0ca802b151e 0x9f407b89730136 0x6561a985b90072 0x14c00e84d10809)))))) (q (q (q (q (q (w 0xbdc07080e702c6 0x3dc1a98195051a 0x16e401c8ba704fa 0x634180401d83ae) (w 0xd521acc28d0136 0xd0c203435584e2 0x19542198353013a 0xe45d3827d01ee)) (q (w 0x12721b6c01d0b72 0xa340ca43718b66 0xe413e8371001e 0x6561b6801d0b72) (w 0xa40b1872d0b35 0x1e2414680370baa 0x26c00e809d0866 0xe40eb8353032a))) (q (q (w 0x30aa1b6c0f704fa 0x75c0b181cd033a 0x540b88354839b 0xa341b681cd02e3) (w 0x13441c48037070e 0x26c17b801d013a 0xe407b8353032a 0xa34582827d0b72)) (q (w 0x65404e809b051e 0xbf413e835301ee 0x3dc1a981950136 0x4243a0401d84fa) (w 0x72084c81b0dbe 0x16e401c8ba700b6 0x16e40b8401d84fa 0x165413e828d006e)))) (q (q (q (w 0x14d408a827e8073 0x127c03284910396 0x742dc8039004e 0x14c20280ad04fa) (w 0x9f400e80810aa6 0x11405689728073 0xd62032c5530102 0x294424f804505ce)) (q (w 0x1942a9808102ae 0x9f400e85b30072 0x2b4071403981ee 0x3dc01c8289008a) (w 0x7613e801d0aa6 0xe62278a330b7d 0x2f24364810d0e15 0x38e49b881280cb))) (q (q (w 0x1fd2086c2f90f3d 0x1fd4162801d15c6 0xbfc40d4115803a 0x8c2268ac482e3) (w 0x8e46f801d140a 0x65600e80650849 0x204490805301e9 0x8c46f80f7032a)) (q (w 0x134c4a14023815a 0x29ca040c3bf0ede 0x1e429a8c910982 0x8c00e8081006a) (w 0x30d40c88b1a8103 0x2b621780f700fa 0x646618853519e9 0x20600e80230102))))) (q (q (q (q (w 0x4520cac1b3102d 0x1b8a040c0230102 0x45600e85350366 0x73607185330365) (w 0x38c09d801d0bfa 0x226c1db84d10bfa 0x204011801d0146 0x1af405680fa8277)) (q (w 0x204011801d077a 0xc9452640818276 0x12f41ea80ad932e 0x226c07d842f0277) (w 0x75e00e80f70d7a 0x1c4c13ec0fd0395 0x2b40a783d504ff 0x20400e80f7097a))) (q (q (w 0x150401e428f8046 0xa3c071808103ae 0x38a147c01d0046 0xa3c217801d1096) (w 0x2040eb80250046 0x55c17240e38046 0x1d9c012801102b2 0x4618784950036)) (q (w 0x16c400884d30275 0x75c07180a31842 0x204011801d01ee 0x14c34e40e38cd2) (w 0x16c26084050636 0x145c5e0413b80fa 0x8d40b181bd0a76 0x27c005805301ba)))) (q (q (q (w 0x1f407b8c35080a 0x8c00e87f500b6 0x10d400e85ba813f 0xe1c1bd85d5013e) (w 0xf5424c831b0036 0x2bfa04fc0e30982 0x4543fa41bd8866 0x37c21780530b1a)) (q (w 0xc6c04f801b0276 0x8c00e80f7037a 0x16c07184c100fa 0x226c2178140813f) (w 0x8c00e80f7013e 0x3f40a7409f80fa 0x10bc53881cb097a 0x3dc04f87a50e26))) (q (q (w 0x38c0408023003a 0x21ac13f814e813f 0x7407b84bd14e2 0x38e07180810046) (w 0x29cc08ac535003d 0x16c407184d30022 0x27c0518c210d7a 0x7407b80230102)) (q (w 0x18c16a80dc8023 0x6416c8cdc80c7 0x1e94051801101ee 0x1402040c01d1136) (w 0x58c0058cbf0316 0x1f402d806301be 0x28c00880f7017e 0x20400e889b0f4a))))))))) (q (q (q (q (q (q (q (q (w 0x58c10e805e80c7 0x16c57f800b0636 0x134446580bf00fa 0x226c04080630036) (w 0x7407b80a30f4a 0x341ea405f8022 0x12425e809d00ba 0x10143b7805300aa)) (q (w 0x7407b807d0982 0x17c21785b10022 0x1740a480fa80bb 0x17c00e80f7085e) (w 0x200c43587e280bb 0x1243b782fb097a 0x18e00f8405079a 0xd0c0a181d9005d))) (q (q (w 0xabc25e83d5015a 0xaa4031804f0802 0x3dc00880bf1742 0x17461086bd00be) (w 0x29243b74081803a 0x10c0278081096a 0x4405f838b00c6 0x1af42d880f70b6a)) (q (w 0x17c02e801d1842 0x10c0818b0880c7 0x18c26982fb0092 0x30842128011017e) (w 0x7402e86bd00be 0x1ddc4f1802e8103 0x14cc0408cc70f7a 0xbec02480470086)))) (q (q (q (w 0x2fc00f806309a6 0x7402e8c210d7a 0x32da008c05f0022 0x4200ec9eb020e) (w 0x48c56f40118046 0x45c2f9871a8047 0x128c3df8bc1184a 0x12c1a0402f81ee)) (q (w 0x2c020805b13ba 0xb7c534828d040a 0x10607b802f05c2 0x116c4038b0b0a45) (w 0x26c148883b009e 0x36c06b80d30036 0x29a4146800b0082 0xb7c17087a7107a))) (q (q (w 0x3dc15882d105c6 0xdc3c680110122 0x804345400b805e 0x29a414480418602) (w 0x2c64e80f70032 0x14d43f24019805e 0xdc163878c8087 0x10459980a708c2)) (q (w 0x30439d880700ea 0x1d9c59987a70172 0x2c00c805b19ba 0x1e34008809101ee) (w 0x1bea005c02f006e 0x2e138800b012e 0x1f9200cc4130dc1 0x2ba441c85350632))))) (q (q (q (q (w 0x11a4345400b8016 0x20e44918042805f 0x193a020c583098a 0x2c2d98b0b0032) (w 0x1cec01b878d00ea 0x1043fb8807005e 0x1762d98b0a8087 0x184415f829302bd)) (q (w 0x280a02fc2751212 0x1034208805f0452 0x9245a284ab02f6 0x24142e5866712ee) (w 0x8542ee85df109a 0xbac04786b300bf 0x1d43d385b3107a 0xbc39d80410fee))) (q (q (w 0x208400580370f1a 0x85455c40638ea6 0xdc3c687a70016 0x1043fb802f0e76) (w 0xfec19a84ae8103 0x23e23a81b10386 0x1d4004801907f5 0xdc3c680410fee)) (q (w 0x171a00cc02f0e76 0x69449282bf0576 0x9240bd808f0032 0x18542e588eb0cce) (w 0x1acc2ee85df109a 0x16cc41e80630102 0x20843a987a7042a 0x1043fb80750016)))) (q (q (q (w 0xbc39d80370f1a 0x1da42308b448033 0x16dc16880c31076 0x1043fb800b026e) (w 0x1b82021c0430032 0x199c021871b0e2e 0x1fdc0058a0b109a 0xbc39d80370f1a)) (q (w 0xbe02085b3107a 0x20f42bd87af1071 0x1da2020c6e10b66 0x11e438d813705a2) (w 0xbc053804108c2 0x6600c85b3107a 0xbe00c87050df5 0x20c2020c8a50e75))) (q (q (w 0xbc41c853300ae 0x6437d85b71076 0x10e02e80370f1a 0xdc3c680270081) (w 0x19c42f180190df6 0x1f9400580430956 0x66345802f17e6 0x1efc00585ff1071)) (q (w 0xb3c00a402f8032 0x10e0cd80148083 0x2dc0b083930435 0x15e40587e90792) (w 0x19e202ec7fd0029 0x252c3db406382ea 0x61433e85d28103 0x23c423383c90aca)))))) (q (q (q (q (q (w 0x2765fa86670d76 0x172c475820307f1 0x119c60d409f90be 0x7e439640a38792) (w 0x2bc400a40ad806e 0x30e43187fe8173 0x25dc069c2ed141d 0x36e05389da81af)) (q (w 0x37631a80771511 0x37e60884130289 0x2dc41481c916f5 0x104c20880750792) (w 0x38e0488901154e 0x2a2208bc65d1011 0x18ac30685d101ae 0x48e03a88fe81af))) (q (q (w 0x1e643cd854b0f59 0x1cf20a0c0910f3a 0x1cac39f8cb70bfe 0x52603a893c8287) (w 0xc8a0a7c5390f19 0x15c3d540038006 0xae44ad405780ea 0x1fe143807e82bf)) (q (w 0x1fa20c5c14712e5 0x120cdcafd168a 0x315c35941bd88ae 0x75e54b88288387) (w 0x24920ecc2b7067d 0x1f0c3c888430572 0x80e033861283f3 0x24ea102c0671275)))) (q (q (q (w 0x7bc14e40838106 0x21642ee86151a12 0x28d40bc81bc83df 0x6d4314860b05ea) (w 0xcfc3eb82b50566 0x20b43c9821504c6 0x150c50384670eb2 0xae419f4179816e)) (q (w 0x5e440d8785036b 0x80c0f74179816e 0x2420dec0b70572 0x32ec3f541ef92ae) (w 0x1ec43cc87e90efe 0x1fa40418bb88453 0x9d63428696846b 0x9fe1e480b7112d))) (q (q (w 0x52144c4130291 0x18620deca81037a 0x46605b81f90232 0x215a0fcc0670679) (w 0x14d436d82cb0106 0xb2a041c16f037e 0xa3629a86db1822 0x20e1468083184d)) (q (w 0xa360b7823513b5 0x104c0cc8309062d 0x226404884bf0792 0x1fa44cf8015051a) (w 0x14141d480b70106 0x27d2041c4911856 0x96450689f10842 0x1a9c42f8667056a))))) (q (q (q (q (w 0x177c42686131452 0x2dc26b88950112 0x1fea146c75502de 0x30440368a2f0506) (w 0x20fc14680911652 0x309c074816f0a6a 0x9640448a2880db 0x5bc3f482350bfe)) (q (w 0x664184893c8507 0xa0c04883c90826 0x73c44c84bf0d9e 0x1b43b287e90fce) (w 0x2aac18280830922 0x10740f888d680db 0x4ea041c65b13ea 0x15da09dc13514e2))) (q (q (w 0x6c2d680e70476 0x4ec26884290a52 0x119404186db026a 0x244503846108c6) (w 0xac444682b50566 0xcfc127868d0dfa 0x1e3c65c81e300c2 0x5e429a81bf016e)) (q (w 0x27d200dc4d7037e 0x4ec366806183ea 0x1fac2058a710932 0x17fc3778b810122) (w 0xcbc19f865d036a 0x1f9c3f4877f18da 0x1b455580b70036 0x28200dc3050922)))) (q (q (q (w 0x1faa036c1bd0a6a 0x1b40de80838b62 0x282036c01b1556 0x2aac05b878f036a) (w 0x6fc29a801b00da 0x1dfc0da808281cf 0x2aac05b80e70fd2 0x6e182801b00da)) (q (w 0x1b620585fd0f35 0x17fc041c259088d 0x1e7c29b801500da 0x2f8a073c7ab0f52) (w 0x1aec42f855b09de 0x20c17a86210c4a 0x1b1c3d681f50aca 0x226401285b1097e))) (q (q (w 0x1ea40738537002a 0x39e00d879d0f56 0x1b7209ac0b713e9 0x4d40fa813b804a) (w 0x540b78b1904b2 0xa7a0bcc83f0a6e 0x179c0cb82b30406 0x77c0f581f103ba)) (q (w 0x17ac58c8259026a 0x5bc44c84c50a0a 0x2dc1c684d7039e 0x9fa0dfc8250eaa) (w 0x78e40b80911822 0x3a436d81bf0051 0x211c1a888da8053 0x24ac1e283e108a6))))))) (q (q (q (q (q (q (w 0x17742fe832b0812 0x2dc44a81e30112 0x17f404840298052 0x17fc2058413037f) (w 0x4d40fa86d303c7 0x14dc00a80250106 0x39c00d81790052 0x217410285fe8053)) (q (w 0x1b440fa8b1904b2 0x54012816f1012 0x202c40487ff0a6e 0x282014c01b0052) (w 0x20c09a40a1837a 0x942d886df03ea 0x2840de8537002a 0x20e00d802901ce))) (q (q (w 0x151c5b482590b0d 0x217c2ae859f041a 0x188c31286bb120a 0xae42b28a890c42) (w 0x12fc368880d03ea 0x5444c80250b62 0x20c40588090a6e 0xa600d80e70052)) (q (w 0x27d42f581f10bcd 0xacc01285050db6 0xcfc00a824f056a 0x21440e9883f1972) (w 0x1e3c3d48755104a 0xa400d838d09ae 0x186c2ff879e8107 0x2252050c06d0f56)))) (q (q (q (w 0x8541ec86970bc6 0x39c12f89f481cf 0x7d412282b50566 0x38a073c0b709ae) (w 0xf240a4819909f2 0x1e4410a88190122 0x1664073813a81c7 0x20a43ab87910232)) (q (w 0x28429b80150a62 0x4ee00d80290106 0x17f4048890104fd 0x28413188550066) (w 0x7ae0f785fe82f3 0x18436286d30cba 0x9405080b702f2 0x20c29b80150276))) (q (q (w 0x7aa030c0290036 0x1ffc3c1865d04c6 0x6c030880b1012 0x28243eb40618052) (w 0x1eac2d881188143 0x17f419584ea8233 0x2420b80028277 0x2e4455780b507fa)) (q (w 0x2441e48a0b00ea 0x213447188f10276 0x7d417a8ce30c42 0xe3a3838d09ae) (w 0x5400180250d8d 0x4643bc861b0a6e 0x6c01480610106 0x7d42fb87068007))))) (q (q (q (q (w 0x98c4f580d902f3 0x85405041198232 0x2862fe8033085e 0x318406c81790d89) (w 0x2dc08c80a10122 0x6c04180031a1e 0x25da001c0610052 0x188409d88e30fda)) (q (w 0x20240fa82f501ca 0x9436840838f06 0x98c29b80150106 0x1e7440588090f06) (w 0x6c01480610006 0x205c08a87e68007 0x1fd200dc0030216 0xc07480298a6a))) (q (q (w 0x96417740618036 0x2da4315869f0d5e 0xae410686970d76 0x262c3f581990ab6) (w 0x1fa444c85b1097e 0x14dc29a86cf002a 0x4404883c911ee 0xc14030801b0006)) (q (w 0x262c0af87ea8107 0x23dc05b85350b62 0xd418280110122 0xc00d80610106) (w 0x3a4687889a8037 0x6c001810b102e 0x20e68786c680c3 0x664106807b11f5)))) (q (q (q (w 0x226401284bf0d7a 0x20c29b8531002a 0xe3408380e9003e 0x2441e480610036) (w 0x32aa03dc0030022 0x742d8897712d6 0xd410a80110122 0x20c29b8015004a)) (q (w 0x1ec01a807500f2 0x44083809101d2 0x76030801b0006 0x744048d0f19c9) (w 0xe07480030036 0x6e2fe840b13b5 0x6c268839f1145 0x2442fe832b0037))) (q (q (w 0x1bac29887bf0512 0x1edc0e8877b065e 0x24443ca83490f6a 0x17742c08130803b) (w 0x2440a489f70d1a 0x14c43df813b00c3 0x740e8877b042a 0x1e541a487b51222)) (q (w 0x1ee0018216803b 0x19ea041c0251135 0x18340a88a1d0a42 0x14c434b82bf0332) (w 0x1f142b28cf712b6 0x14dc00a80830b62 0xe3403d8035042a 0x4404883c91222)))))) (q (q (q (q (q (w 0x1e543e187c1003a 0x1d243dc87b50692 0xe26b80e90006 0x761d084750959) (w 0x6ac1d183210729 0x15840a886790272 0x116c22e83c506a2 0x69a03dc50508c2)) (q (w 0x12b41ee81af0746 0x1ec48d85a1129e 0x241445e829b003a 0x2cc43b86490d76) (w 0x18843118629014e 0x8542828a89048a 0xf2c120407b8572 0x28619486550107))) (q (q (w 0xa08cc13d0361 0x2c62098c53500b2 0x8d4048413984b2 0x17fa09ec7e90826) (w 0x1f9c0b7813d0272 0x304041413d8fd2 0x19c387890b091a 0x28d44bb86ed02ca)) (q (w 0x57e10a88e310ee 0x1a3c2b083c51509 0x17bc0a880050c0e 0x2e042e0848d0c5a) (w 0x17340f681f30566 0x2440af862105ea 0x1dfc63682150cba 0x1fa44cf8015027a)))) (q (q (q (w 0x4c43f387df0e96 0x2aac001850509ae 0x226400a41318b76 0x4c6098849082bf) (w 0x23ec35380511319 0x36a028cd0b02de 0x102c2198811073e 0x36e2fe832b11b6)) (q (w 0x1ea207cc36101f2 0x14dc02c41798a6e 0xc0988051002a 0x6c603a8be6835f) (w 0x30422f83c5044d 0x24403a81110e3e 0x85453f84610baa 0xd843d587911032))) (q (q (w 0x27e03a809e83d7 0x1e4c24683e50e0d 0x27c3bc878f0ad2 0x2d14338866b0bc6) (w 0x11842ea80910826 0x14dc0e941ed86c2 0xd840f68a7e83df 0x2f9c469871483db)) (q (w 0x1754048807518be 0x1e1442a821514fe 0x6bc0f581ed0f3e 0x4c6001813106c2) (w 0x4c410b41af9226 0x36e1b080da83d7 0x29c4f789ff11dd 0x2442098075123a))))) (q (q (q (q (w 0x7ac3bd808101b6 0x4c43db87c301d2 0x36e00181af06c2 0x2a4074853501a1) (w 0x23142d040d18396 0x1f9c4c587eb172e 0x120c240831101a2 0x2aac53f800308c2)) (q (w 0x34600180db0a0a 0x2de2098c11501b5 0x312c0fd885d03f2 0x4e40ee802b03be) (w 0x3a444c816f0a1e 0x34409887e7190e 0x2a419f866e81a3 0x8c2098c1cb0622))) (q (q (w 0xf44202413997ce 0x4e40338a09085e 0x36c09880d904c6 0x151c2cf41af8006) (w 0x188c15c890504ee 0x1dfc114898b0fd6 0x2aac2d881af0fce 0x6be0688ced01b6)) (q (w 0x4e20f5c5b101b5 0x4c406c807504c6 0x31b40d887ea8263 0x2aac0f581310efe) (w 0x34467681af0122 0x1dcc2a240d181b6 0xd8453f8131903e 0xc06d80d10273)))) (q (q (q (w 0xc06d81391226 0x1fd40858ae281a3 0xe7206dc0d101d2 0x29fa0d7c3270776) (w 0x6c61b081af0caa 0x226c3d2800301b6 0x1dba06dc0e901a2 0x135425e83c110ce)) (q (w 0x1d7c53941eb8906 0x40c07b819103d6 0x268407480fd0396 0x18ec06d800301a2) (w 0x36c07e81cb0906 0x244c06dc00301a2 0x1c4c00181b10207 0x3a4068889b01b6))) (q (q (w 0x120c31d81028323 0x3440c880e90e26 0x20fa068c0db0006 0x46206dcb450336) (w 0x30aa081c8210ea6 0x106c0e3411981a2 0x7600e89f102fa 0x64626288990d15)) (q (w 0xba03bc07705e5 0xc2017c8150826 0x1c44131802f0a62 0x6443a188830122) (w 0xc08c80d1098a 0x16c4001c0d1198e 0x6460688190805f 0x66e0c880d10e85)))))))) (q (q (q (q (w 0x5120d8c0d119c5 0x8ba0e3ccb904c6 0x1d40d881c717ce 0x131444180910336) (w 0x34401781190322 0xbc0688cc6805f 0x241431088d8805f 0x181c47185650572)) (q (w 0x5146718977045e 0x24403a81c700f2 0x16c40c880350022 0x331c0688003005e) (w 0x77c181400381a2 0xbe44a89f5120e 0x300a03cc14f0f15 0x98c01741198006))) (q (q (w 0x8644248215016e 0x2b345f78a4f0eba 0x1e5a017c0030232 0xf9c242411983ea) (w 0x214c0488a7f07a2 0xc429985ff0cba 0x2b34527875d04c6 0x19a41b084c30ee2)) (q (w 0x166c001802f17de 0x156414e402f8006 0x188c43b88c9120a 0x1a4a0a2c2b90c42) (w 0xae40e2414f8572 0x53e0a782188323 0x300c66a87ef0006 0x2fbc01780030986)))) (q (q (q (w 0xbc5f8819b8006 0x66c532402f8006 0x1a408141b18006 0x188c059833b00e2) (w 0x9dc2208be70d62 0x8541318cbb036a 0x6c42b28a4f00f2 0x66c5fc802f0572)) (q (w 0xc0cd8d050006 0xc2d88cd4805f 0x120c31d4069805e 0x2ce0a982f080f3) (w 0x8640c880251859 0x98c3ae801f0616 0x2b342cc84c304b2 0x40e2cd88490cd2))) (q (q (w 0x198c05b80a908f5 0xcec0d3813f18d2 0x21dc42f85870a8e 0x188431284cb06ea) (w 0x2a0c35880b307b6 0xae444981030882 0x1a456685651806 0xbe001802f0946)) (w 0x532034cc0d0d2d 0xbc01704ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1117019714067316767),(2,767611684168065468537604784168),(3,846849518089030855946956030024),(5,128649974784033),(8,1761313),(9,14698135664),(10,1425454),(11,20106723619275516974105400445011066923),(12,128655813328993),(13,319903810765875705879924188743808089055258),(14,1010265462141227400649450840096),(15,1843312),(16,343041848418842224919302392761304289304601),(17,118208171581585),(20,8265069192108837838881),(22,1302640),(23,9150449853947336458271),(24,14698537072),(25,14564114486),(26,12214255649),(27,1581239),(28,37783396389404198421544986),(29,9150449855604658192552),(30,13892722734),(31,5030513005690957106148773049131034),(32,106115422855214),(33,102815948431406),(40,8671010166567828119727),(43,5030577385829285130367384519180319),(44,1794160),(46,1121523314097201198),(47,26217079552327044783246324607328581343403036573718),(48,4340735264176203892510218258735130),(49,1598832848935682120),(50,7084252369418885275673),(52,203961554690074),(54,74961924220789191112073274),(59,26296534923593984225050655),(60,1058469622188728477),(61,1440709695088756688569878332935977468912063044087326179359),(63,9187518980838338584729),(64,74961665822243225328615488),(65,581898317464849825274986209434),(67,127008291610783),(69,19647221536770239666298902),(70,14698340464),(71,67797768039999964398932169738355474454),(72,1753174),(73,37782510941170765541007391),(74,69823436008529866393845783),(75,6509830169),(76,1008893188419485729),(78,20771641868173960503573341986724528160),(79,127243907022870158676254751),(80,581901642010853765505149542554),(81,309514329630169990502728065046),(86,1058472369222705325),(87,36573216069578322816008223),(89,37783211994006760236449824),(92,1058470170803527726),(93,8523238031402942586926),(97,8265123232001669980187),(103,1418681715068764191),(104,9150643533478849101855),(105,6368939089060496846576744915148846),(106,1058466322378367130),(107,71947000835532541952055006751979995158),(108,123707273224246),(109,106394622638942783038742560),(110,4560672553060346798519302003057408087020535839),(111,74962034901257475687391319),(113,185596095355723900170979238392152324620750110228480031),(114,15705260122),(115,172866049626288401595387354205337172664913037441097745),(117,126943040793679835678834718),(121,118761685926041),(124,41210834807585256278954044720553394207),(125,864778000343892001),(128,14942407690241203429452),(132,9298167906337228292129),(134,8265006138415519318049),(136,29318849468124207614500886),(137,15436734623),(138,1843279),(139,539778430713542864487787716640),(140,4169401060404111015953),(141,106112536551457),(142,1008911880117485601),(145,11437373171306787553311),(152,8523409193480704614602),(153,309514329630138468605683499040),(154,27505460738705563528200223),(156,1058472921126363343),(157,1058472921126330575),(158,5030609572270196117493568246390816),(160,5111781306087596138170010875732026),(161,614076294640216583453972627486),(162,794795287732159825144460042271),(164,27506309415035393471152159),(166,262473513392659557448776220682),(167,569518309140566827072949059615),(168,194620672491619),(170,14905419600110310195234),(173,87416409276432),(175,1117019716348993582),(176,27506087995559712257204246),(177,12081004712),(179,10847144907794660253702),(180,9150517408498885935224),(184,9298167925029865488417),(185,138555109785717),(186,1824012830304206920),(188,12482723887),(190,1837523629186318408),(191,277330306866150144393750085666),(192,14942272545964605792262),(193,8523359635189951356974),(194,17614339990117884059277381986131656736),(196,217903744039531901117022855190),(197,37222278560234260733345524105107112080),(201,1117019716349010086),(202,1008911880251375649),(204,2150178081740865013046400839434271),(210,15089702383366206349318),(213,14942425704640249831496),(215,1040445326933696657),(217,864777997390716961),(219,63140865388219903370051416335550390344),(221,1058472918306521134),(222,571983611118188938019704406047),(223,127008090218582),(225,3209985700643714891807),(228,14315123814493904920648),(229,1277980),(230,8486511185786644996129),(232,12281847872),(233,614080828111832955135581224991),(235,206724829847640),(236,36572404385814731508916250),(240,4543799551110257259754182165364767),(241,571990864525631769989467275296),(242,3579082724898160951313),(243,3579082731498452017181),(244,105562780344367),(247,74961038587844394049863711),(251,2271877479334687806636249575604240),(259,8670987630975357657242),(260,37783396411920545747304477),(263,1121524415823536303),(264,127005874454574),(265,1121523315976298665),(267,12886401088),(268,15436824666),(269,26297162157928485549760538),(272,1053942378966736919),(273,106393737087166692446355488),(274,986406529720017050),(275,39050514736421599592238033223297531935),(277,240188176272891670371462545434),(279,16913350780),(280,16912449615),(281,16913121404),(284,138554908508349),(286,12886204480),(288,986399382491603098),(289,139098825392161),(290,19647258443769187041280026),(291,15705309280),(293,34231515423619814515075923824446013471),(294,8043645194137707954209),(296,15704752156),(298,1860019635412680746),(308,65893319862228857280266271),(309,539798076311401317939133284383),(310,9150512885651294593079),(311,11806461178465904492561),(312,9664471073),(313,8265006121922577219617),(314,1670871199909281824),(315,36574286156377732552253472),(316,100615985537169),(318,85766269313055),(320,10671497262),(324,299610809315886948305078583327),(325,113260368764961),(331,869256307243982939),(332,113810124578849),(334,94905288935630121780789279),(338,16711024736),(339,69823841746828046554751146),(352,10671104033),(353,106390084321065885076029457),(361,118210050777247),(386,14631419994),(387,16926990841650492131721241),(389,1135036313882026191),(390,1135026966690013277),(392,1135012671697158205),(393,14698111004),(396,15705170079),(397,14228750536),(406,12765709898994048802842),(407,36572183006858804033962009),(408,103371201177208931308200006),(414,1040432131384664214),(415,36572404390320531703070746),(418,1008925627570028688),(419,1044962120432017454),(421,66800678634040638034854036),(422,16644907145),(423,1058466323385409693),(427,5755947167477362286647),(429,4611978784842451247129),(433,8670987648019868377263),(434,1053962723422486682),(435,292764215704543257),(436,262473514573408822846990909450),(444,12214255646),(446,15906595021),(453,12550840477),(466,1589818500908843039),(468,123159127916625),(491,8265105228602035347534),(497,986403230916870298),(498,1288061931168718877),(506,37783101264017565484982304),(511,1044962122311000233),(524,3394610785512998518806),(529,102816485294234),(531,136903762043084),(533,16443482301),(541,1058449279075868826),(544,37783396371375504717447200),(545,1117021912754937976),(555,10884029392041627942946),(565,37783396411922746716946464),(571,65590940765836210233147423),(583,4612208486017445355549),(584,15034073184),(591,10671595673),(596,1040432131183132718),(604,1896081971361939544),(609,1884387),(610,1917155),(632,117655865139289),(635,194071587733554),(637,4612231004014038671389),(641,1135030264956944477),(646,1121523315976560841),(652,581900130225687301397571428378),(654,13825703964),(656,123617129618052973334986786),(657,309521583221999196218746953783),(659,963870386419859479),(662,1058458625931321514),(663,138554371571884),(679,86871149756446),(682,136901480013993),(689,65289705903524282327285908),(692,4612231016111217016920),(693,157240296472607),(694,37782326473739374294351901),(696,1916975),(710,127008023109787),(717,1917158),(724,9298276029017134923869),(740,123707340349597),(741,3449143),(742,11806461178467179749408),(743,96721149830542548432846878),(744,3547451),(745,1540281106246066246),(746,1040453024387555530),(752,37783396384886302861164573),(753,3547423),(754,14499591230488700059682),(761,87971601817753),(763,2398342468350616248337),(765,37783211944481459865616416),(766,127008090284239),(767,36574175444400737622622240),(768,103916399558813),(769,3615971714397513334806),(774,3547447),(775,101167351988383),(778,3416379),(782,15704719384),(783,36574286124867380446691360),(789,3547457),(790,3187043),(797,129207382008015),(798,10603585566),(801,104878779373510317423648799),(802,1540281106246066198),(803,7600923335263932129311),(807,29319845736440270485192726),(810,121510733349021),(811,623992510224929416717212721184),(812,3579060206902842753046),(814,36574175444400187866800160),(820,1884366),(822,4612231016111217008728),(832,136351992635512),(833,13825916982),(835,3394610782210772688922),(839,3416435),(840,3449203),(848,94909347827387610566189106),(850,2029367048982220718102),(851,116010759012502),(853,1932094823784398922),(854,29319808829440772280672285),(856,37783211921949166198521888),(857,1288077325875019807),(861,3383667),(862,864778000075456545),(863,118210453299357),(865,15200680102428179562528),(871,1687659),(883,1139531116342476954),(889,8043645190834743615543),(891,554659403109128004602431799322),(895,106393220434204796455190560),(900,136352394870904),(902,1400667316559282207),(904,16644915320),(907,106390084357094681826557981),(908,623991301299312499258460430386),(914,12215115830),(919,9150593953747551846433),(923,8523382168583801094294),(929,15704965174),(942,15436529718),(944,5111707020012651614580096152895518),(950,1040428282691272873),(954,1116998272919207993),(958,37783211994024354503131168),(973,9150593984536695742522),(977,6899906535768945041562),(978,1008911880251736097),(985,13825671192),(989,106115557187752),(996,75264229494205337833234615),(1003,16926990841650492131721238),(1004,529900603209179365515435851808),(1014,8043744286519219970071),(1016,203424282624101),(1047,1062978719843835950),(1050,1121523315238363340),(1058,15435964432),(1060,1884334),(1062,3383583),(1064,981886980864598043),(1067,1117015863091658841),(1068,10551947470165694996502),(1070,2398328957551801262102),(1071,3449209),(1076,3247018815222586794006),(1078,36574286124865180886564896),(1080,8486484160886587252763),(1081,2892063),(1083,3383611),(1085,711647912471961630),(1086,309514329630138468605683433504),(1089,1117019716349255887),(1092,981870488190722141),(1094,864776897878794299),(1096,37782510941183411803652118),(1098,1288079525166710815),(1101,1008911880251637793),(1103,129205167038621),(1104,1878033483897847834),(1105,1058460275534569670),(1108,309514328670813196232205615135),(1109,725165861937872960),(1112,2398346971950310744086),(1113,1040434330542137494),(1114,1139513522008596634),(1117,262473514573395310948597170186),(1118,3514721),(1119,2892097),(1123,176473763995674),(1124,3383643),(1126,2842939),(1127,2580767),(1130,29319845686888028388589600),(1133,1040449725382910154),(1139,2629943),(1141,3449175),(1144,3383639),(1145,2150178081741049480487137934950431),(1150,1053969320760688806),(1152,9150593984536427307062),(1153,711654512695975969),(1154,3416445),(1155,3514655),(1159,13825720350),(1161,13825998912),(1166,542278793642921171429886263318),(1167,1062978718233223343),(1169,1040455773166624921),(1170,1414163272303042586),(1171,87421375881240),(1173,3416411),(1174,71032435610619940699447454),(1175,1558296054712688666),(1177,15704768542),(1186,1121525514999652527),(1187,1884319),(1188,8486340030308973068315),(1190,1117021365952241871),(1191,37782916774043986778521632),(1192,128657894260832),(1193,1135030266030686301),(1194,129206173802669),(1198,3039553),(1203,37783211921949165929889821),(1206,102816753819802),(1208,1135043456143368222),(1213,106115086680118),(1214,7084369466306188484638),(1217,116009215451293),(1219,123617277192009961460531234),(1222,1058466323049865370),(1224,1008911879848984609),(1229,118761685950623),(1230,1058469622188712090),(1231,1687599),(1236,120410617782426),(1240,1121496924475957398),(1241,819738702582046743),(1244,12987016787981636993041),(1245,123707608785049),(1246,1058466322915647686),(1247,539779640192796327076872585238),(1248,15235342503),(1249,8670987648569691291822),(1253,2066283061724913590294),(1257,126457663193152),(1259,1103511113872875695),(1260,16912449583),(1261,3579064711049474465818),(1262,6789108968389319205000),(1265,1040449725517127830),(1266,12765709902292852490266),(1268,623992811276126011666770133146),(1275,86441553801713007995387935),(1278,87421510402081),(1282,1008911880117420065),(1283,29319845736435318991872026),(1285,10551929453568162258970),(1289,9298023808193931911324),(1292,12987052816778589241376),(1293,13652184952591946137650),(1294,11437373169657520209951),(1297,869297544366366874),(1299,129207314800733),(1302,9298140884736309698590),(1305,3039579),(1306,1396148323836420134),(1317,11806461196059701379097),(1319,126456119107681),(1323,1040455773166624934),(1327,14905428604010761609222),(1328,127008761258150),(1329,1058470171944542378),(1330,136355147202680),(1331,7748434238013682426006),(1334,981870488190181403),(1335,13651113082135461191735),(1336,127008090284233),(1339,37782916796570231252451357),(1340,129204025663563),(1343,14765744330),(1344,37782289463144991374442527),(1345,11806479192865622130720),(1348,11806479192865622065184),(1349,14462706746241732370438),(1350,12617998506),(1351,1044962121573064870),(1352,102816619479190),(1358,9298217483319410770074),(1362,113643491624268673533354039),(1363,9150593986729276547159),(1365,13825949754),(1366,129207784546474),(1369,7600896314770914394139),(1372,3209985700644520198175),(1374,120407261962393),(1382,16644882552),(1384,100616455323807),(1385,102816753819818),(1386,101716571013289),(1388,139100771688618),(1389,13651612981694099316791),(1390,9150296712870456139806),(1391,118208238706845),(1392,106115355115578),(1394,105564861620288),(1399,846779545692618903),(1404,106115086909494),(1410,136355079987368),(1411,37783396389387154447810586),(1415,1117015867252736089),(1418,1558295504688332826),(1419,1058448728715903022),(1420,12349530278),(1423,9298167934925336166493),(1424,29319845686888028321480733),(1427,675606471069343827),(1428,69823362217046124644319377),(1430,100616052662429),(1432,1117015867454496920),(1435,127005942538409),(1439,1135036313881641130),(1442,12987052816778924843040),(1444,12952928352),(1452,124806650757288),(1453,138546586230896),(1457,12618117932005862875158),(1459,118209849516213),(1462,1040437628540108969),(1464,8523364137141049614495),(1465,8375664084311025746090),(1466,1139513522210095258),(1469,27808651527870649867649046),(1472,7600923335263932358715),(1473,7896044219949998620695),(1475,1008893188151312417),(1481,1544767111539646486),(1482,10588822941716789379103),(1483,96722588789153246367678496),(1486,129665559276916373820473366),(1487,176479401689170),(1489,15975443353523980795952),(1491,1008893188419747873),(1496,98967590600816),(1497,1135036313881764015),(1499,1135036313881641003),(1500,9150512885652569923662),(1503,4612122900030191558685),(1508,702645114417717281),(1509,7600743172038122463310),(1510,9298140900131283918875),(1511,1884207),(1515,103366643867802),(1516,15436333086),(1522,11585046203638290464813),(1523,37781330205429911982964758),(1527,15436873824),(1530,12987070831177367224352),(1535,292764215570325529),(1537,15436562490),(1540,238046415151126),(1541,1058466322847604819),(1543,36573400654127493898756127),(1544,1117015867252408409),(1545,981871590654828571),(1546,118210050850999),(1547,15033172015),(1548,12987016787981636984849),(1549,27808651527885493341773846),(1550,8265123235304366096417),(1557,1917134),(1559,981897974974726225),(1571,127005942538286),(1572,127005874397230),(1580,1058466323519627465),(1591,3210102802481504583711),(1592,96722736381093845670412320),(1593,13892837422),(1605,9298167939323516395550),(1614,869298093518168209),(1615,1139535512979595432),(1619,11843354666614263267366),(1620,8043465012764586795031),(1622,916150590515489564037988368414),(1623,8043600154838469697559),(1624,1040455770481967273),(1627,9150449851754554531870),(1629,96718677800160054364004384),(1630,864777999537807390),(1633,9298140911124588765262),(1635,15705047104),(1636,27506272463000450896314394),(1639,15436611648),(1641,138553901154417),(1642,16913318012),(1648,4464634533428104454169),(1649,15704997946),(1654,16644685944),(1657,12885426223),(1659,111830250545357214578073655),(1660,127008761389254),(1663,106393737132202688451706912),(1664,1425515),(1666,128658297323616),(1669,129207314800791),(1674,103366643785774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506467 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b42558339036d 0xa8400b89e48153 0x18342e888c9146a 0xafc15d86710cce) (w 0x5e2338215160e 0xbe0178003199d 0x299a081ca271689 0x29c48e413f80fa)) (q (w 0xc5f7415381da 0x20ca0c8c02f0216 0x7a0cdc107108a 0xc0c8819b0a66) (w 0x29e42d1402f805e 0xbc667419188a2 0xbe2d780038006 0x66e12f81f305e9))) (q (q (w 0x2aca0d3c27b16cd 0x1d4a041c0a70106 0x2fd461741b18a62 0x21cc0a941b5895e) (w 0x32bc44a86e882a7 0x1ac04885fd086a 0xdc3a1406b80ea 0xccc1e28006836f)) (q (w 0x1c1c120898d0c7e 0xf9403980a7034a 0x178c47880f101de 0xd8408186710cce) (w 0x2441c684d7036e 0xdc48087910e8a 0x5d452f40078946 0xf1c19a800906de)))) (q (q (q (w 0x75c1fd84af0956 0x14f406f807390d2 0x5d625180910032 0x6de4348c0b0955) (w 0x158405383c51319 0x270c0ea84bf0542 0x17c38441c5802a 0x6dc20a8a7f08c2)) (q (w 0x5d41b081031052 0x199c091814b02f6 0x213442f85cb11d6 0xbac3598ab90bbe) (w 0x854048807509ae 0xdc4bd4007800e 0x5d62dc824680bf 0xaf42f241b7800e))) (q (q (w 0x3042f889250e2a 0x2422f8167014e 0x1d443483fb078a 0x52c47585dd0c2a) (w 0x177c2e5812302f6 0x203c10a8ab90d66 0x12fc350845e8013 0xd842af855d078a)) (q (w 0x20642c080088297 0x4c410a8ab9045a 0x7140e78a7f0296 0x185434785cb0246) (w 0x135c35985dd0bbe 0x17c0db8361042a 0x54a003c091000e 0x261b081030826))))) (q (q (q (q (w 0x1de403a8ce315c2 0x1c3d58091006e 0xf8a081c94d000f 0xd8462c89bd0b1a) (w 0x1c2fe832b0206 0x40e01b8682800f 0x199c091817b00e5 0x213442f85cb11d6)) (q (w 0x1d435989cb0bbe 0x22f460c4073842a 0x267c26b80728247 0x104c6764131800e) (w 0x24400381030262 0x1d40c484ae8263 0x1e643bc879b074a 0x1c01b84a30262))) (q (q (w 0x16e424841318122 0x54e5e587e88297 0x4c600381310295 0x20c0d2833302f9) (w 0x20e3a587df01d2 0x3bc2a684b90bbd 0x4fa0b3c0e90dee 0x4fe1e880c1044a)) (q (w 0x11d4238808302cd 0x1f9c3f5856908c2 0x4c42d981731856 0x1a0c03884a319da) (w 0x13da041c037000e 0x7633d801d02a2 0x20c0b3c53500b1 0x272c09f826c8107)))) (q (q (q (w 0x16cc3f582090396 0xdc34182150262 0x5ee041800719da 0x241415f8be50b3d) (w 0x272c2ee85210c2a 0x2094420801d01e2 0x20c0bd85350eaa 0x5cc36784d719da)) (q (w 0xdc34182150b66 0x4fc0e5401d800e 0x16cc3f58bb9177e 0x59c01b8683042a) (w 0x2aac0038131003a 0x1e003814b000e 0x1e0c282809d15f1 0x1d143c887431202))) (q (q (w 0x20fa00ec4a3006e 0x38a041c8090512 0x14dc0398aa70826 0x24400e80830a62) (w 0x761c684a3006e 0x20fc197801b0df9 0x131419585fd10a2 0x48c34a401b9106)) (q (w 0xf140cc85610da2 0x102c1c689e3004a 0x1ce29b80150bfa 0x17f446d80250689) (w 0x20342b2880a8107 0x241c34788590aba 0x594124860b0c0e 0x143c5b68b05151e)))))) (q (q (q (q (q (w 0x19c03e8b310106 0x14dc00a85b300e6 0x131410a85050036 0x17f44418033097e) (w 0x1c26b8037003a 0x19b43d6401b8946 0x1b43d4801d8b66 0x1c00d87ab0f3a)) (q (w 0x15a43f5401b8946 0x16cc1868a070fce 0x6c18280b719da 0x104c02b4033800e) (w 0xe41e280f280af 0x281c3f487eb1772 0x15c04885b3061a 0x2dc10a80330816))) (q (q (w 0x1c00d83050206 0x2d2400dc01b1556 0x182019c0150a6e 0x1c4405b8883042a) (w 0x15e07284c519c6 0x18a030c5b90ffd 0x131c0a8836b07b6 0x6640b08c1b066e)) (q (w 0x2dc1e481490436 0x8541c6807500c2 0x1bd403e89e280c3 0x20640cc832f078a) (w 0x12fc09d87ff0186 0x85403080911106 0xcc0e7838d09ae 0x6c02f80570a0a)))) (q (q (q (w 0x1e00d8ae1000e 0x1e003801b0295 0x5400dc5370061 0x1e2db80068067) (w 0x2dc3388caf1811 0x205a02bc9db095e 0x202460785b9052e 0xcc29b87a9107e)) (q (w 0x440488037006a 0xce2db8015000e 0x46a02fc46f0ad9 0x18e1238061804a) (w 0xc2c53f848d0485 0x158a031c06306c2 0x26344de8b870092 0x3041938c59035e))) (q (q (w 0x342c1b080f70caa 0x1240128ba68093 0x1ce262836114fe 0xcc00380e900c6) (w 0x142430140638b72 0x2c06f864308a6 0x91c38880b70792 0x44048807501ca)) (q (w 0x1f601b8035042a 0x2e72030c0610ffd 0x33dc23686950202 0x1cbc1388109181e) (w 0x1d407485b3004a 0x14141e48199098e 0x2441c681cf00fa 0xdc01a82150022))))) (q (q (q (q (w 0xf240cc81510cf2 0x4404884d700c2 0xd410a81cf071a 0x18603e8505006e) (w 0x1b43d4801d0f3d 0x1c03087ab0f3a 0x16e42db80630066 0x13c17b89dc803b)) (q (w 0x15a4230845b01c2 0x16cc02d800d0fd6 0x304377841301aa 0x4c29a87e90e1e) (w 0x30ac08d80ff020a 0x24407b80e90922 0x16dc00e80070022 0x29bc519892e801b))) (q (q (w 0x2dc2d98173061a 0x440488037006a 0x2aac2db8491060a 0x16e400e8007001a) (w 0x34040058950800f 0x2e0058814801b 0x166a00cc0191029 0x89c048401d800e)) (q (w 0x11741e28461069e 0x21c43348361131a 0xdc409878b1292 0x29c00e800701d2) (w 0x19a401882188067 0x1c05b80330a66 0x130c10a85188063 0x1c3ae866906c2)))) (q (q (q (w 0x2c9c01c4033806e 0x85441b84670ad2 0x2fbc03385b30a66 0xdc3ae85b7159a) (w 0x17940008a8a8073 0xa8412481ad029a 0x97430a85cb124a 0x1f5c2ee85df04ca)) (q (w 0x20743a8803901da 0x8540e785050a66 0x16dc56680370eba 0x137400b86fe8003) (w 0x1a42af855d078a 0x14144208b5b08ce 0x16cc0338825042a 0x2b344198219039e))) (q (q (w 0x5e01b875d0b6e 0x185415085b3176d 0x400b80ed0bba 0x130c10c8bef015a) (w 0xcc01b875d042a 0x2124003801d0062 0x944244001800e 0x4003811b0cd2)) (q (w 0x89a000c00717de 0x300a00bc3c508c2 0x62dc80070002 0x1e0638d0b01e9) (w 0x1b1c3d682c30f51 0xb0c3a0401d8f3a 0x9639986c10e7a 0xc60138d010031))))))) (q (q (q (q (q (q (w 0x11842ea84f10ad1 0x14cc39c803394fe 0x1cfc499873d06c2 0x439a87410b6e) (w 0x1c01840398b66 0x6fc39c40078072 0x15a4299840b0826 0x1cfc39e87411916)) (q (w 0x439a85b70b66 0x14dc0164007800e 0x9e01380150063 0x41bc4007800e) (w 0x19a2027c0370073 0x4487405b800e 0x2af4493805880c3 0x2c3c0108cec80c7))) (q (q (w 0x5455e805900c6 0x1842d98087133e 0x8602d85b7000e 0x72c3f584fb0fd1) (w 0x2aac01686bf0a6a 0x842d9890f060a 0x8c202dc001000e 0x330c2d48413036a)) (q (w 0x5cc537406381b6 0x18c33386bb060a 0x16cc02d80910282 0x12442db80070042) (w 0x106c0544007800e 0x16e1e880f28043 0x1e01b80070071 0x16dc39c80330e7d)))) (q (q (q (w 0xd842d987410a66 0xce000873d0e6a 0xd5c2b4813715b9 0x1d0451685b70e7e) (w 0x1cf401987330b66 0x1c00087290e6a 0x44994027804e 0x9c18c4033804e)) (q (w 0xce03080278066 0xe65dc853510ad 0x21b410482670e01 0x5cc0e5803919da) (w 0x4ac2d98aab0b6e 0xcc09783a9024a 0x9c2488027000e 0x9e1008014800f))) (q (q (w 0x52019c19d0029 0x77400a40618342 0x1a60e781a280c7 0x52036c16f0029) (w 0x76c00a407d83fa 0x2760b580148107 0x52054c1ff0029 0x1db400a40ad923e)) (q (w 0x36e56a801481ab 0x52070c3630029 0x2dcc00a40e396e2 0x3b6109801481d3) (w 0x52079c43b0029 0x2ca400a4101840e 0x4161ff80148207 0x52084ccb10029))))) (q (q (q (q (w 0x2ecc00a411b93ae 0x4964f480148247 0x52095c8b30029 0xa9c00a412f8886) (w 0x4de34080148263 0x5209fc1690029 0xb4c00a414195ca 0x2ee05d8014829b)) (q (w 0x520b0c9450029 0x1fc00a4167925a 0x5a65b6801480ff 0x520b5c33d0029) (w 0x1cc00a416f841e 0x360e7800c80e7 0x520bdc5550029 0x14400a413d827a))) (q (q (w 0x460088090802b 0x29ba028c00117b1 0x31cc028418992e2 0x1ca028c669179e) (w 0x1cf400c830b0a6e 0x1ce2d9873d0a62 0x243c0398c8b0ad1 0x1cf439f87410826)) (q (w 0x1c00880010e6a 0x62d985b700a2 0x4003828b0295 0x414c800680a3) (w 0x1440008c73182e 0x2f62000c5b9009e 0x44c003c0010006 0x4a455e404f8cd2)))) (q (q (q (w 0x1ce2f98a0480a3 0x19a2089c12d1579 0x16bc027412998e6 0x29c1b082408297) (w 0xa7449283250432 0x19c21a8877080e 0x2f9c04886f90c42 0x2ae415c835b1506)) (q (w 0x52c0278719106e 0x19a40008ccf042a 0x65c531419d97b2 0x210415c88a904d2) (w 0x130c0a5819d0a66 0x333c5f78c03042a 0x6765ec86690002 0x119c0d0c3f50489))) (q (q (w 0xae4299821910e2 0x9ac6698001199e 0x19a45ec819d0616 0x52c0008bef199e) (w 0x2f3c0948c030986 0x333c0858bd88253 0x4a6094800117de 0x1e5408f82810d8d)) (q (w 0x4a208fc0010f3e 0x13e02785b5128e 0xd844c6801708b9 0x2af41408990802f) (w 0x29c00b412981ee 0x2d41b4414b9416 0x68e1308306833b 0x5c2ee80a71141)))))) (q (q (q (q (q (w 0x6963a0881b0296 0x28e3db80a30f69 0x6b64fb88cf0539 0x28e39580750145) (w 0x6be130806f17cd 0x6d617888e71439 0x50a0dbcc730e55 0x6fe39f87350826)) (q (w 0x1cd20e2c09118e6 0x17f42058c730286 0x1ffc08b880a8287 0x13c06881c4822f) (w 0x8fc0a18001047e 0x50e000804f01a2 0x13c0e2c0d1121d 0x48456f41c78002))) (q (q (w 0xe601c84908243 0x292c00282b508ad 0x1bf4315860d04de 0x159c33887550db6) (w 0x21b425785ff099a 0x4843ba803919da 0x135c11f80230752 0xcfa002c491042a)) (q (w 0x72c15b80238162 0x244c182800519da 0x50c55581c7010e 0x162002c04f0002) (w 0x244c2488ced0cba 0xe600081430122 0x2a9415a831f02fd 0x217c2e682f50ba6)))) (q (q (q (w 0x19ac2b3862b11e2 0x286443686710cce 0x1d543f382810752 0x33b413184130cba) (w 0x45c0df84d70922 0x2aac04889130072 0x13c00080d10286 0x712002c005047e)) (q (w 0xe6027813b0002 0x8ca058c12715bd 0x72c1828ced09f6 0x21c2d88aab0162) (w 0x14027813b0072 0x6244ae8cba8073 0x1e439985b10e82 0x1c0a058c73f0122))) (q (q (w 0x2c409c8c1303b2 0x1cfc394872b121e 0x14000804f01a2 0x31cc55540b18072) (w 0x116a090c0b1022f 0x49c24180bd1306 0x3d409686ee817b 0x22c053806700de)) (q (w 0x98c5c0870f067e 0x2f4676811500df 0x8ca045c0910272 0x33b40a984410b62) (w 0x26cc5c98b628287 0x17cc0a185350dfa 0x49c6398ced060a 0x8c38e4127847e))))) (q (q (q (q (w 0xc140378535111a 0x8e0938c7319da 0x8c1318c7319d9 0x2c4090823d0116) (w 0x2440028001009e 0x12431d40058072 0x142a7889a8047 0xe6000804f01a2)) (q (w 0xae4291869101d5 0x16c439f87410312 0x4403c87330093 0x1cac11f873f12fa) (w 0x124126406f921e 0xe4487806f0272 0x1cfc4be87290e56 0x402780d1047e))) (q (q (w 0x124201cc0050022 0xe463980498582 0x45c01c406f800a 0x5cc67087b280f3) (w 0x17cc05e83050b62 0x43c3d9408b99da 0x2c663981cb0226 0x5cc119848f0395)) (q (w 0x2c418283c90b62 0x1bc03c823d0116 0x3dc000803918e6 0x18f2002c0050022) (w 0x402780d1005a 0x305a002c0050a6e 0x17f424840398582 0x1bd4002804f086a)))) (q (q (q (w 0x43db80c30346 0x12037c79f042a 0xae414d40798b5e 0xd6c02d87b28117) (w 0x2aac043890f1226 0x20d403c80010466 0x2c60278005084e 0x4394810d0295)) (q (w 0x1a428b40bd8f3e 0x1544179406986c2 0x199c06084ad0622 0x43442680170c42) (w 0x43ca80bd0e52 0x2efc18940bd8f3e 0x1b0a061c72b002e 0xae414d83f510ee))) (q (q (w 0x33c14d40c38186 0x30c3db87350572 0x1e92061c215034a 0x2f406180238046) (w 0x29fc02c846118e6 0x41b08517032e 0x1f7a061c04f00f2 0x1dc06988250a6a)) (q (w 0x141408580cf036a 0xb2067c2b9042a 0xea423c8b2107ea 0x1ecc24f80510396) (w 0x33c4878129035e 0x8cc55589130572 0x1e400080c30922 0x1a44cf40c38122)))))))) (q (q (q (q (q (q (q (w 0x14bc05880698186 0x175403440b180f2 0x13c058835f14fe 0x1ecc21a805a819f) (w 0x2aac489890f06b6 0x402dc0870466 0x1a403c804f000a 0x1a6058837d019e)) (q (w 0x15440be898705e5 0x12b4208840d0756 0x2c6233819b030a 0x199c05882c10219) (w 0x112c33088c90c56 0x1eb43ce84670792 0x1e843ca87a90f3e 0x135c28280010e8e))) (q (q (w 0x1f12067c079009e 0x2f3466440a38146 0x2c2068c741101a 0x1cd439e87330e46) (w 0x1a4431087f10d66 0x185c43b8907117a 0x34415c829b0c32 0x135c28280010146)) (q (w 0x33c10a8079009e 0x2cfc0cb8c730122 0x2c6034838d00f2 0x3463a088f31019) (w 0x37404783f500ed 0x96c075c6530ce2 0x1d3c3f681b501ae 0x24440488010e66)))) (q (q (q (w 0x43e15c8215047e 0x2b6c39e83f504e9 0x141408781ad08ce 0x44e15c82150122) (w 0x44c39a81ad0ffd 0x24428280a301a2 0x31cc089c4bf042a 0x33c03c80010162)) (q (w 0x1a41c6809106a2 0x112c466829a8163 0x2dc3958c8b0572 0x45e1e482151992) (w 0x66434a8c8b0d55 0x65c28984bf15b6 0x30740b883c9022e 0x2c463982150a0a))) (q (q (w 0x1e40008351019e 0x2c6048838d00d2 0x22ec1d583a50959 0xe3403a8b7b016a) (w 0x2d46398728816b 0x14140c28411081a 0x1e843a3838d09ae 0x1eb43cf84670f52)) (q (w 0x2443ce83c900f2 0x2d6002804f106a 0x2d4086c11f0219 0x2441c68001019e) (w 0x2d6002804f106a 0x1a5c39585d10115 0x30741e48adb0332 0x85463980d10226))))) (q (q (q (q (w 0x145c25f8197016a 0x20d404880b10a22 0x13c00285050002 0xe3403c852f00d2) (w 0x9a405b81a08117 0x244c487830d0496 0x418284910466 0xc6a058c0791556)) (q (w 0x2d62138a711336 0x17c3d9849f0395 0x2d404883c9035e 0x8cc4898305042a) (w 0x140008aab0162 0x22c03c8069009e 0x42c160890e80bf 0x22c02f84911226))) (q (q (w 0x1ac078405f8002 0x19c42f18c730e52 0x13c11f879f003a 0x1d8439a401d800a) (w 0xf24637406b8002 0x10d41cf80568117 0x17f446d806f0816 0x15e002804f047e)) (q (w 0x1be406810f0ffd 0x20b442080e70dbd 0x28c03781ad0eb2 0x403580570122) (w 0x142bd804f0a0a 0xf400e821506ba 0x31cc03c806900be 0x17c639889a80bf)))) (q (q (q (w 0x34a02fc001007a 0x19c41fa85d1104a 0xea4256813310fa 0x8cc18682b90502) (w 0x2c40a083050922 0x1e428280011556 0x2d600089128163 0x2d4248810b121d)) (q (w 0x17c05880498092 0x2a0439e405f80d2 0x14dc3e088411012 0xc403c800102f2) (w 0x34e29b8194819f 0xe606780390002 0x1c2a02fc06900be 0x85400b8bbf0182))) (q (q (w 0x1e543db87c5036e 0x2f2034c0790002 0x44439040bd80f2 0x1d0400b80750182) (w 0x253c15c83f4802f 0x35c35c4017802e 0x1cd415c80750b46 0x85400b880f1036)) (q (w 0x4c2308069017a 0x20d46398a7f0122 0xd8428b852d0a36 0x1e4002804f0a0a) (w 0x1aa00bc05f0066 0xf41ae805780ae 0x1402788350282 0x43ca801700f2)))))) (q (q (q (q (q (w 0x24463980a280d3 0x1e4000879500d2 0xf400e4069802e 0x15a00ec01700f2) (w 0x228c639803d0732 0x14027832b106a 0x15e00e801700f2 0x18b45bd84110391)) (q (w 0x54405b814900ea 0x203406887410792 0x1ba051c215105a 0x1be0488215035a) (w 0x28c037803d0ec1 0x1414034809109ae 0x5c02b838d003a 0x28e000804f00f2))) (q (q (w 0x28c40d806f0e69 0x1a400b80790a0a 0x5e6398057003a 0xe200ec00119e5) (w 0x16c00bc0170036 0x4027800500f2 0x1d2c06b80ea8037 0x96c03a85350fbe)) (q (w 0x15e10a82b9036a 0x19640fb81ab03c9 0x20943f3807b02aa 0x96c12f80570eaa) (w 0x8542828075036a 0xea453b40578572 0x30c02881cb0a36 0x1ecc02b890f093e)))) (q (q (q (w 0x6c04881af0352 0x2aac48984910466 0x1e402f801709ae 0x5c4cf8001009e) (w 0x6c01c80b08037 0x31cc0114017802e 0x5c000801d0037 0x31c4fe401d809e)) (q (w 0x74085863d1a16 0x402780170036 0x13c000801b182e 0x7605a801b802e) (w 0x267c0858129121d 0x5c000801d0922 0xf444d401b8036 0x5c00ec00118e6))) (q (q (w 0x13e000810c8047 0x6e00d80390045 0x16d400d8049002d 0x16d40014005800a) (w 0x40018970802f 0x1d0415c85ce8037 0xe6002859a8047 0x126298865d1029)) (q (w 0x31cc49983670c39 0x1462628c2b1246 0xa0407b80731321 0x4017893280af) (w 0xbe0028c2b18e6 0x19c403b808f0cad 0x205406b80dd0ca6 0x96c0d885311042))))) (q (q (q (q (w 0x16d410a82b9036a 0x8840d680e500b2 0x24cc00180510122 0xbc1178039047e) (w 0x146638ce3042a 0x31cc615402f8002 0x30ac639802e8073 0x5c394402f800a)) (q (w 0x6ca027c001009e 0x2c298881718e6 0x5c49940519856 0x30ac639800100a2) (w 0x142b88005005e 0xbe21a85fc800b 0xfd44a785491641 0x1a02dc2b908f2))) (q (q (w 0x31240f1405f98e6 0x1cf439f872b0e6a 0x400180050e4e 0x14392405f80be) (w 0x17e639805e80d3 0x300c667814f19a9 0x130c185800117b2 0x31cc5f7805f0b5e)) (q (w 0x1ce2d7805e80df 0x1e4a037c06f0b35 0x1c1c315848d1512 0x88c0fa85f70ce2) (w 0x29fc230803d0d8a 0x1de3a1878f06c2 0x119c1fa81451511 0x1e0c03987930572)))) (q (q (q (w 0x1e3c3c2872700ee 0x14000877b0ef2 0x2e0c35389e280ef 0x1b1c0fa885d00ce) (w 0x2a3a033c7a90e52 0x1b42fe8a570f92 0x217409a8ca880f3 0x58c019806303be)) (q (w 0x54035821100da 0x9ec03380790122 0xf46238259050e 0x1dc036817b0422) (w 0xce039805f00de 0x19e262816f09cd 0x1bc03b806d0066 0x7600e8c7300be))) (q (q (w 0x1e63980070b6a 0x7400080170e4d 0x5e0028725000a 0x1ccc01183c9173d) (w 0x6c394803d097e 0x4001815f002a 0x4ec04885b10422 0x16d40038017003a)) (q (w 0x57a00acc73003a 0x1c00b8023898a 0x5600e85b5002a 0x156c12c8ba30d2d) (w 0xf2465e84bf188e 0x1d0401e815f0036 0x16d400181390e66 0x42d88c73009e))))))) (q (q (q (q (q (q (w 0xd41088011003a 0x460038005002a 0xd400e85b50045 0x440038005002a) (w 0x1cf4008c537000f 0x1e3a00ac0010006 0x1a00bc0050022 0x410b401b82f2)) (q (w 0xc4003401d802e 0x16bc00ac0150047 0x1c29b808c8067 0x24c4044017802e) (w 0x1c00888171082 0x6c00e80170066 0x542da80070c7a 0xc48740078046))) (q (q (w 0x16bc001c0070002 0x1c00286828023 0x40dd89d2802b 0xd1a00bc015000e) (w 0x1c0b780c10142 0x5ac08181628037 0x15ac03680070056 0x1474310884d0036)) (q (w 0xae40bd805b172e 0x2aac48781bd060a 0xc1402c80070cd2 0x243c2488669037a) (w 0x5400b82331556 0x267c00880070006 0x460038c2b000e 0x43e081d10ef5)))) (q (q (q (w 0x14d409e4017800a 0x5400b80070cd2 0x4200ac011005a 0x96408c401b80d2) (w 0x14d4071830d02b6 0x440038669010e 0x5400d85af002e 0x2e5c45f89b8803b)) (q (w 0x1fc15c83d702b6 0x2aac33485350466 0x4400385af003a 0x5600d8015002e) (w 0xb200bc0070cd1 0x1c2488011002a 0x2aaa008c007133e 0xc445cb862104aa))) (q (q (w 0xa5406d81970b62 0x12a40b5812d041a 0x4623808515a2 0x1724108806d000e) (w 0x440018069002e 0x442da8003005a 0x267a008c007133e 0x1b45684015800e)) (q (w 0xc00b801501ee 0xe0088005006a 0xc01481b30549 0x16d40008011000e) (w 0xa1c30740078006 0x5413c811c802b 0x2cb4502401581ee 0xd407b8001002a))))) (q (q (q (q (w 0xc00385b5000a 0x19437540018022 0x130c05c40039792 0x16334800106c2) (w 0x1e48180ff0a9d 0x2008c21d0001 0xb5c0004015859a 0x6e0cf8000802f)) (q (w 0x200ec0610001 0x32400040238196 0xce06280008053 0x201ac2d10001) (w 0xaac000404f817e 0x17e156800080b7 0x2030c2a90001 0xabc000406585ba))) (q (q (w 0x10e021800080d3 0x2035c21f0001 0xb6c000406f8546 0x1de16c800080e7) (w 0x203cc9bb0001 0x2a74000407b815a 0x216548800080ff 0x2043caef0001)) (q (w 0x25b4000408f81c2 0x28656980008127 0x2051c7a30001 0x2dd400040ad8f76) (w 0x2d668a80008163 0x205bc0e90001 0x305400040b98716 0x2fe5468000817b)))) (q (q (q (w 0x2060c0f30001 0x40400040c3962e 0x31e3008000818b 0x2064ca230001) (w 0x31c400040cb905e 0x1060208000819f 0x2068cc9f0001 0x46c00040d795b2)) (q (w 0x386091800081bb 0x2071c1250001 0x4bc00040e78256 0x3ae098800081d3) (w 0x2079c4230001 0x4fc00040ff826e 0x42e0a680008203 0x205dc0bb0001))) (q (q (w 0x584000410d8306 0x4465eb8000821f 0x2089c89f0001 0x22d4000411782ce) (w 0x16002859a8003 0x3412066c0cd000d 0x32a08cca65149e 0x166c26180c10b4a)) (q (w 0x476070859a8237 0x166a08dc4c30236 0x231c067411f803a 0x2f643ae8ccf04c6) (w 0x40405380e10b66 0x46c08f859b0986 0x7342d9811c8237 0x2fbc334811b0986)))))) (q (q (q (q (q (w 0x130c08e411b8b5e 0x130c047411b8236 0x23c5278100823b 0x142618bef003a) (w 0x1608d81190236 0x14261810f0b35 0x58c13d8b18800b 0x4660bd80430106)) (q (w 0x1ce0b180730169 0x32c06085a50a5d 0xa400e80c5155a 0xa600284c30b36) (w 0xa42cd8c730239 0x98c0674005800a 0x2d603580c28053 0x166c26185b101c1))) (q (q (w 0xb241794005800a 0x1dec06c87070f26 0x6340c38062818b 0x14c400c8cc68197) (w 0x2443a187110092 0x30c26280051106 0x33c298800a819f 0x2242005c0c30026)) (q (w 0x884072822f01be 0x220c04885b3048e 0x8ba067c0c3098a 0x193c12884670002) (w 0x12440b8c110d5a 0x1c4411080e5198e 0x24406781bf0e86 0x606184c51106)))) (q (q (q (w 0x91c06680c90395 0x2c00080510186 0x16e4000c0c3000a 0x2cc2a382768017) (w 0x1c4411782630aca 0xac42d88743198e 0x2c00f80c300c2 0xf436c400b8002)) (q (w 0x331c4998531020e 0x2c06185b9003e 0x60618c2b0002 0x37c2988059137d) (w 0x8bc2dc82470032 0x16cc44180910442 0x30ac00e84c5000a 0x64c180400b803a))) (q (q (w 0x440b1809d00fa 0x13140378043000a 0x400e800b01ee 0x39404587428017) (w 0x6fc18e86e70033 0x2c2d884ed14c2 0x7426288830122 0x440b1809d00aa)) (q (w 0x14600280430002 0x261c34b867b1435 0x1d4c41081b51812 0x8bc29882630aca) (w 0x1c444998221198e 0x1442dd801f0e86 0x244008816302ee 0x83400284d71106))))) (q (q (q (q (w 0x131400580010086 0x746154051803a 0x740288c2a80df 0x1f604d86bc80a3) (w 0x4140c9834d007a 0x440268163013a 0x13140218005008e 0x14461580f7003a)) (q (w 0x2e0058001003a 0x5a4079804102c5 0x22e0058051800a 0x26c04085271161) (w 0x20604881bf028e 0x2a401589e30b62 0x35406d80cb03be 0x22c002806500e6))) (q (q (w 0x3cc02a80c10562 0x4005804d008e 0x1a9405587b480e7 0x1782059c0af00ea) (w 0x1e4c3c186c503ea 0x11bc4b340c98ef6 0x32dc399874112e2 0x59406480b30e56)) (q (w 0x31c0e081cb00c6 0x26a066c2b102c6 0x2ae405787751156 0x17344ae8cac8137) (w 0x36404d872b0e82 0x55c06d80cb01c6 0x16ec251801f019a 0xf44c689e30122)))) (q (q (q (w 0x30415880e9041a 0x13402380f300aa 0x33629a87d88137 0x116c25b834b0eea) (w 0x2cc34140cf933a 0x7c067890f0122 0x59427184090b76 0x44c0e081cb00c6)) (q (w 0x3a4106803b02c6 0x3cc02a80c10562 0x26c070804d008e 0x4005808b00e6) (w 0x2a406a403b800a 0x26c015803b0167 0x2c000800500e6 0x2bc663403b8116))) (q (q (w 0x16c15889330e86 0x1444180910202 0xec262808b0016 0x35c079816280e7) (w 0xec0398c2a8137 0xf403b80fa8077 0x22c02d80f302c6 0x1e92039c00b0076)) (q (w 0x153c0898647022a 0x384079802b16b2 0x9f42a7409b8136 0x58c0158cc700ee) (w 0x1cc04d805b01e6 0x1ce01d808b0016 0x2a4023804d00f9 0x1cc06a80db0196))))))))) (q (q (q (q (q (q (q (w 0x14045803b01ee 0x2b2000c00b0002 0x199c38b400b82d2 0x21343e2870b0f6e) (w 0x11aa01dc6b3015e 0x1c1c480878508f2 0x1ac2023c7910f26 0x1d044b8870308de)) (q (w 0x1ce3958cb70e66 0x304203ec2630385 0x177c663809f0092 0x16c404887431416) (w 0x6fa024c4c51106 0x24405380490b62 0x400e84c51106 0xcb2024c0050b66))) (q (q (w 0x8bc072808b9256 0x1d0c04dca0b0bba 0x2b60e5809f9266 0x1c4402780230092) (w 0x131400288830122 0x30ac00080a7003a 0x740ba4049803a 0x1c49980fd198e)) (q (w 0x12400e804f0396 0x11404040078002 0x35406d80cb03be 0xac400b8163007a) (w 0x12c06b85b3009e 0x12600380050002 0x122040c58d0009 0x3540c78a8f0b62)))) (q (q (q (w 0x35c00b8163013a 0x5e0038005017e 0x24ac3e2832d0f69 0x3bc06485dd015e) (w 0x2c039803f007a 0x5c0e580810122 0x8c02780bf0562 0x405380050202)) (q (w 0x8c0004017800e 0x354054802a807f 0x244c65380288093 0xa60b2868319da) (w 0xfc04780d1017d 0x1400380170092 0x10400a8b588103 0x3142e68912802b))) (q (q (w 0x77c077884d0c42 0x102204ec06301fe 0x2744e0804b00a6 0x5403980a70b76) (w 0x5c04780050092 0xac40008007009e 0x11a054c081007e 0x24404e80ff0076)) (q (w 0x1a0c03e89128077 0xec0b2809101fe 0xac400a80730152 0x13c01f808f014e) (w 0x400380170092 0x1c05f8081000a 0xec00b8c2a8077 0x1e0c0458706802f))))) (q (q (q (q (w 0x3bc0e185dd0f26 0x2c01e80fa8077 0x1c002804f017e 0x2e9a005c001002e) (w 0xc0401385b9009e 0x10407080b7002a 0x3dc00285b302d2 0x72c07e8912802b)) (q (w 0x5402780fb0a9e 0x2c00b80070002 0x3aa000c00b1856 0x57c262801d00d6) (w 0x24ca000c0050002 0x195c45840078032 0x20c276400b998e 0x5600e84c5000a))) (q (q (w 0x163c05280950015 0x3c0a389330a06 0x20c01e839b09ce 0x16dc058801d0026) (w 0xac404980b90b6a 0x58c0088061046e 0x4286804301da 0xcac0488007000a)) (q (w 0x742628015063a 0x1e00e8c2b000a 0x1e92007c0ab0135 0x3b40b185b50172) (w 0x10c002801d098a 0x1e00380010b6e 0x27c04840118046 0x542c6806e802b)))) (q (q (q (w 0x16bc008804f0396 0x1400380a7003a 0x13c3d240118002 0x1c2db85b50022) (w 0x88400540078002 0x116c230898d1266 0x964066400b80aa 0x128427083e90b2e)) (q (w 0x2cc0b180c70206 0x2c1b2802b01c2 0x26a439b842b0122 0x83402a82b108b6) (w 0x16c2da804d0026 0x16bc02880f300d2 0x2e00380050002 0x278a007c00f04a1))) (q (q (w 0x1dc02f808700aa 0x46195805d02c6 0x18ac33382f319fd 0x102c198865311e2) (w 0x14bc18a82390b2e 0xc741cd81df00f6 0x2dc02e84ff01aa 0x16d401e82b1018e)) (q (w 0x43c2db80c10226 0x1c3412440138b5e 0x18c0b287430442 0x5e063805a802b) (w 0x24400984c50212 0x1c00280010022 0x2e5435940118016 0xf2405586868027)))))) (q (q (q (q (q (w 0x92009c0130f06 0x1cac39a82f3117e 0x2440b28013197a 0x284c4a989e300c6) (w 0x154026803d0562 0x3042da81cb041a 0x42d785b70186 0x440058007000a)) (q (w 0x17f41958cf88033 0x39200ec4c5000a 0x3e4998743001e 0x24cc1068a130029) (w 0x16bc2db806900b6 0x1c000801d0122 0x1c07980110032 0x44c08b81628023))) (q (q (w 0x56008800b1856 0x10240488013121d 0x254c03181651382 0x1342da81cb1426) (w 0x30c060820d00aa 0x42d785b701c2 0x54008800b000e 0x1c07980111856)) (q (w 0x2c5437982228017 0x21340c5892b0cce 0xec07782590bba 0x21ec115401192a6) (w 0x4439987350792 0x2441a8806302ca 0x55c4aa803d0382 0x254c02580450b1a)))) (q (q (q (w 0x2fc01185b505d2 0x42d785b7009e 0x2c0538007000a 0x4e027800a8023) (w 0x4c2c6800f0121 0x42d780110046 0x782007c00b000a 0x13840c5859708ee)) (q (w 0x254c2db8063007a 0x82a008c5af0b6a 0x1cca009c5b7007a 0x149c20584190022) (w 0xf4270818b0b2e 0x1634048801300c6 0xac411b89530096 0x37405f80a10b6a))) (q (q (w 0x42d7810f0b6e 0x5640538007000a 0x3c011804f02ba 0x2b4048400f8016) (w 0x13c011800f0b1a 0x29c00280010b5e 0x24140c8400f8016 0xbcc31086231192)) (q (w 0x79c16487e707ea 0x243c18282330922 0x72c4a980a71226 0x30ac2d785b70b6a) (w 0x2c0078023009e 0x58a005c0070002 0x9cc44d81130166 0x16dc061804d0b6a))))) (q (q (q (q (w 0x16d42db87a4801f 0x3c2628109002e 0x1400080070016 0x13c2da87a4801f) (w 0x400580118b6e 0x4400380f3001e 0x284a003c0010016 0xdc06180c10146)) (q (w 0x16bc0bd806300ce 0x14000806d0232 0x12c0734001800e 0x600280070002) (w 0x400280430175 0xe2005c051000f 0xa4031400f8226 0x2fc06181c1041a))) (q (q (w 0x1c085810d18e6 0x30ac00280010016 0x331a003c00118e6 0x13406180791792) (w 0x3dc14080f5140a 0x42c086800f000e 0x1e00080050016 0x1c005c0330001)) (q (w 0x2352007c5b7000f 0x8cc489849107ea 0xa0401683a9163e 0x44c2da82b100aa) (w 0x31cc2d780bf0186 0x30ac085810d0086 0x3c0058c73000e 0xa003c0050002)))) (q (q (q (w 0x21c02b807700f2 0xa0400380f701ea 0x434021800b001e 0xe000810b000a) (w 0x2c05a8c7311f9 0xc03680010216 0xe5e78001800a 0x2414233802117e9)) (q (w 0x1642686670bba 0x2003c63d0001 0x2005c78f0a6e 0x33cc000400f933e) (w 0x7bc00040118b66 0x4400385af001e 0x4e4ec80008023 0x228c5ff83b703d1))) (q (q (w 0xcac01788350dfa 0x12b200ac7c10002 0x10345bd844b033a 0x31bc19b82a508ce) (w 0x16440483c90c8a 0x213449588eb0cce 0x1d435985dd0bbe 0x1f040e980150122)) (q (w 0x42828537104a 0x42b88013071a 0x560018011001e 0x9740aa80710301) (w 0x6e407880ef04ca 0x1df42fd80050c3e 0x102c07c880908ce 0x141409d85fd102e))))))) (q (q (q (q (w 0x5e41f8755104a 0x16dc41f80091691 0x20240028b488013 0x24403a86b30012) (w 0x209441f8b5b002e 0x428285b70a6e 0x5400085710026 0x1c0018011001e)) (q (w 0x14c03f40038016 0x101c202801b09c6 0x69c4d8859302c6 0x1ac0448085017a) (w 0x261428b36800b 0x24c0b6801b02c5 0x2e129825700d2 0x1600185af0009))) (q (q (w 0x29c53680c70221 0x119c3fc83c90d0e 0x16d440b808d1012 0x15c400285af1082) (w 0xc00480010a6e 0x2a002c001179e 0x3c044806b0b1a 0x45e780030ae2)) (q (w 0x13c03281108013 0x30442dd81851112 0x1fe43aa8037102e 0x24046801f1012) (w 0x14001800f071a 0x429b853d0a82 0x34c0004003800e 0x14dc04c40058006)))) (q (w 0x327405c8bb0800f 0x44c04b82710dfa 0xd429b800d102e 0xc0008005000e) (w 0x429b801e8007 0xc400040038006 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u7 := (R u71 Z300 71)
  have u9 := (R u73 Z406 73)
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
  have good : Claims4 f s2506467 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4125,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1216,(R (R Z2217 u111 111) u123 123),Z3559⟩,⟨Z545,Z1427,Z2358,Z3816⟩,⟨Z782,(R Z1653 u95 95),(R Z2696 u120 120),Z3939⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z3087,Z4039⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4143,(R u71 Z334 71),(R u71 Z334 71)⟩,(R (R Z1283 u81 81) u121 121),Z2245,Z3614⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),Z2381,Z3859⟩,⟨Z804,Z1753,Z2768,Z3960⟩,⟨Z1064,Z2013,(R (R Z3200 u61 61) u64 64),Z4057⟩⟩,⟨⟨⟨Z405,(R Z4164 u120 120),Z405,Z405⟩,Z1344,Z2270,Z3661⟩,⟨(R u73 Z651 73),Z1510,Z2511,Z3897⟩,⟨Z820,(R u98 Z1828 98),(R u63 (R u55 Z2824 55) 63),Z3980⟩,⟨(R u82 Z1113 82),Z2055,Z3319,(R Z4075 u120 120)⟩⟩,⟨⟨(R u73 Z491 73),Z1400,Z2329,Z3741⟩,⟨Z720,Z1540,Z2624,Z3918⟩,⟨(R u82 Z914 82),Z1892,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4020⟩,⟨Z1184,(R u98 Z2145 98),Z3465,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4129 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1231 u120 120),(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨(R u73 Z554 73),Z1432,Z2363,Z3826⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),(R u55 Z2712 55),Z3945⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R (R Z3094 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),Z4149,(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,(R u18 Z1299 18),Z2253,Z3618⟩,⟨Z621,(R (R Z1496 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3864⟩,⟨Z808,Z1780,Z2787,Z3965⟩,⟨Z1076,Z2021,Z3222,(R Z4061 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1367 u31 31) u59 59),Z2294,Z3680⟩,⟨Z660,Z1516,(R u34 (R u18 Z2557 18) 34),Z3903⟩,⟨Z829,(R u98 Z1839 98),(R u55 Z2862 55),Z3987⟩,⟨(R u82 Z1120 82),(R u57 Z2076 57),Z3331,Z4081⟩⟩,⟨⟨Z517,Z1406,Z2333,Z3759⟩,⟨Z724,Z1552,(R Z2643 u119 119),Z3924⟩,⟨Z948,(R u34 Z1906 34),(R u57 Z2971 57),Z4025⟩,⟨Z1192,(R u98 Z2154 98),Z3491,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4134,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u57 Z1239 57),Z2228,Z3585⟩,⟨Z572,Z1440,Z2368,Z3837⟩,⟨Z790,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3950⟩,⟨(R u82 Z1010 82),(R u55 Z1964 55),(R u128 Z3115 128),Z4048⟩⟩,⟨⟨⟨Z353,Z4153,Z353,Z353⟩,(R u82 Z1319 82),Z2257,Z3633⟩,⟨Z628,Z1500,(R u128 Z2473 128),Z3874⟩,⟨Z812,(R (R Z1796 u67 67) u97 97),(R u63 (R u55 Z2808 55) 63),Z3970⟩,⟨(R u18 Z1087 18),Z2029,(R u128 (R u127 Z3293 127) 128),Z4067⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1389 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z695,Z1529,(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u55 Z2869 55),Z4005⟩,⟨(R u55 Z1133 55),(R u73 Z2103 73),Z3339,Z4093⟩⟩,⟨⟨Z529,Z1413,Z2341,Z3764⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2652,Z3929⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1917 34),Z2991,Z4029⟩,⟨Z1199,Z2166,Z3500,Z4116⟩⟩⟩,⟨⟨⟨⟨Z287,Z4139,Z287,Z287⟩,Z1262,Z2233,Z3595⟩,⟨Z611,Z1453,Z2374,Z3848⟩,⟨Z794,(R u98 Z1742 98),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨Z1046,(R u71 Z1988 71),Z3177,Z4053⟩⟩,⟨⟨⟨(R u71 Z385 71),(R Z4158 u120 120),(R u71 Z385 71),(R u71 Z385 71)⟩,(R u82 Z1332 82),Z2265,Z3641⟩,⟨(R u73 Z645 73),Z1504,(R u128 Z2478 128),Z3879⟩,⟨Z816,(R u34 Z1810 34),(R u63 (R u55 Z2817 55) 63),Z3975⟩,⟨(R u18 Z1094 18),Z2042,(R u128 (R u127 Z3300 127) 128),Z4071⟩⟩,⟨⟨Z459,Z1394,(R Z2324 u111 111),Z3733⟩,⟨Z715,Z1534,Z2597,Z3913⟩,⟨(R u82 Z907 82),Z1875,(R u57 Z2922 57),Z4015⟩,⟨(R u71 Z1158 71),(R u34 Z2125 34),Z3452,Z4103⟩⟩,⟨⟨(R u73 Z539 73),Z1423,Z2345,Z3773⟩,⟨Z778,(R u128 Z1647 128),Z2665,Z3934⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R Z3016 u121 121),Z4034⟩,⟨Z1210,(R (R Z2193 u47 47) u59 59),Z3524,(R Z4120 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4126,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1222,(R Z2218 u111 111),Z3561⟩,⟨Z548,Z1428,Z2359,Z3820⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),(R Z2699 u120 120),Z3940⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),Z3091,Z4040⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4144,(R u71 Z335 71),(R u71 Z335 71)⟩,Z1288,Z2247,Z3615⟩,⟨Z616,Z1478,Z2435,Z3860⟩,⟨Z805,Z1769,Z2773,Z3961⟩,⟨(R (R Z1070 u69 69) u81 81),Z2016,(R (R Z3201 u61 61) u64 64),Z4058⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4167,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R (R Z1363 u31 31) u59 59),Z2275,Z3663⟩,⟨Z654,Z1513,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3900⟩,⟨Z821,(R u98 Z1829 98),(R u63 (R u55 Z2826 55) 63),Z3981⟩,⟨(R u82 Z1114 82),(R Z2063 u120 120),Z3325,Z4077⟩⟩,⟨⟨Z497,Z1401,Z2330,Z3745⟩,⟨Z721,Z1542,Z2636,Z3919⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1900 u69 69) u97 97),Z2965,Z4022⟩,⟨Z1187,(R u98 Z2148 98),Z3467,Z4108⟩⟩⟩,⟨⟨⟨⟨Z184,Z4131,Z184,Z184⟩,(R Z1234 u120 120),Z2223,Z3578⟩,⟨Z557,Z1436,Z2364,Z3829⟩,⟨Z787,(R u34 Z1719 34),(R u55 Z2716 55),Z3946⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R (R Z3096 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z4150,(R u71 (R (R Z348 u67 67) u69 69) 71),(R u71 (R (R Z348 u67 67) u69 69) 71)⟩,(R u18 Z1302 18),Z2254,Z3619⟩,⟨Z622,(R (R Z1497 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3866⟩,⟨Z809,Z1789,Z2788,Z3966⟩,⟨(R u18 Z1077 18),Z2025,Z3223,Z4063⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1369,(R (R Z2297 u47 47) u61 61),Z3716⟩,⟨(R u73 Z663 73),Z1525,(R u34 (R u18 Z2560 18) 34),Z3904⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),(R u55 Z2863 55),Z3993⟩,⟨(R u82 Z1121 82),Z2091,Z3333,Z4083⟩⟩,⟨⟨Z518,Z1407,Z2335,Z3760⟩,⟨Z725,Z1606,(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨Z950,(R u34 Z1910 34),(R u57 Z2972 57),Z4026⟩,⟨Z1196,(R u98 Z2157 98),Z3495,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u57 Z1242 57),Z2229,Z3589⟩,⟨Z588,Z1442,Z2369,Z3839⟩,⟨Z791,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨(R u82 Z1011 82),(R u55 Z1970 55),(R u128 Z3116 128),Z4049⟩⟩,⟨⟨⟨(R Z377 u7 7),(R Z4154 u120 120),(R Z377 u7 7),(R Z377 u7 7)⟩,(R u82 Z1323 82),Z2258,Z3635⟩,⟨Z632,Z1501,Z2474,Z3875⟩,⟨Z813,Z1799,(R u63 (R u55 Z2811 55) 63),Z3971⟩,⟨(R u18 Z1088 18),Z2031,(R u128 (R u127 Z3294 127) 128),Z4068⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1390 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z705,Z1530,(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨(R u18 Z890 18),Z1854,Z2872,Z4007⟩,⟨(R u55 Z1136 55),Z2117,Z3341,(R Z4095 u120 120)⟩⟩,⟨⟨Z530,Z1415,Z2342,Z3765⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2655,Z3930⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1918 34),(R Z3012 u121 121),(R Z4030 u120 120)⟩,⟨Z1200,Z2170,Z3505,Z4117⟩⟩⟩,⟨⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R u73 Z1264 73),Z2235,Z3596⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),Z2375,Z3849⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3956⟩,⟨Z1051,(R u71 Z1997 71),Z3194,Z4054⟩⟩,⟨⟨⟨(R u71 Z386 71),Z4160,(R u71 Z386 71),(R u71 Z386 71)⟩,(R u82 Z1334 82),Z2267,Z3642⟩,⟨Z647,Z1507,(R u128 Z2480 128),Z3881⟩,⟨Z817,(R u34 Z1813 34),(R u63 (R u55 Z2820 55) 63),Z3976⟩,⟨(R u82 Z1103 82),Z2044,(R u128 (R Z3316 u120 120) 128),Z4072⟩⟩,⟨⟨(R u73 Z486 73),Z1395,(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z717,Z1535,(R u55 Z2606 55),(R Z3914 u120 120)⟩,⟨(R u82 Z909 82),Z1880,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4017⟩,⟨(R u71 Z1167 71),(R u34 Z2128 34),Z3460,Z4104⟩⟩,⟨⟨(R u73 Z541 73),Z1424,Z2351,Z3774⟩,⟨Z779,(R u128 Z1648 128),Z2670,Z3935⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z3071,Z4035⟩,⟨Z1211,(R (R Z2195 u47 47) u59 59),Z3525,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1225,(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨(R u73 Z550 73),Z1429,Z2361,Z3821⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),Z2700,Z3943⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R u71 Z336 71),(R Z4145 u120 120),(R u71 Z336 71),(R u71 Z336 71)⟩,(R u18 Z1290 18),Z2250,Z3616⟩,⟨Z617,(R Z1494 u95 95),Z2448,Z3861⟩,⟨Z806,Z1777,Z2776,Z3963⟩,⟨(R (R Z1072 u69 69) u81 81),Z2019,(R u128 Z3218 128),Z4059⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1364 u31 31) u59 59),Z2276,Z3665⟩,⟨(R u73 Z656 73),Z1514,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3901⟩,⟨Z825,(R u98 Z1836 98),(R u55 Z2829 55),Z3983⟩,⟨(R u82 Z1115 82),Z2064,Z3327,Z4078⟩⟩,⟨⟨Z498,Z1403,Z2331,Z3756⟩,⟨Z722,Z1548,(R (R Z2641 u119 119) u123 123),Z3922⟩,⟨Z917,(R (R Z1901 u69 69) u97 97),(R u57 Z2966 57),Z4023⟩,⟨Z1190,(R u98 Z2151 98),Z3488,Z4109⟩⟩⟩,⟨⟨⟨⟨Z185,Z4132,Z185,Z185⟩,Z1235,Z2224,Z3579⟩,⟨(R Z563 u67 67),Z1437,Z2365,Z3833⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),Z2732,Z3947⟩,⟨(R u82 Z1008 82),Z1958,(R u128 Z3108 128),Z4045⟩⟩,⟨⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),Z4151,(R u71 (R (R Z349 u67 67) u69 69) 71),(R u71 (R (R Z349 u67 67) u69 69) 71)⟩,(R u18 Z1303 18),Z2255,Z3620⟩,⟨Z626,(R Z1498 u125 125),(R (R Z2459 u47 47) u64 64),Z3868⟩,⟨Z810,(R (R Z1794 u67 67) u97 97),Z2789,Z3967⟩,⟨(R u18 Z1081 18),Z2026,(R Z3228 u125 125),Z4064⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1370,(R Z2298 u47 47),Z3718⟩,⟨Z671,Z1527,(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R u55 Z2865 55),Z3995⟩,⟨Z1126,(R u73 Z2094 73),Z3335,Z4085⟩⟩,⟨⟨Z519,Z1411,Z2337,Z3762⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,(R (R Z2646 u119 119) u123 123),Z3926⟩,⟨Z952,(R u34 Z1911 34),Z2977,Z4027⟩,⟨Z1197,(R u98 Z2160 98),Z3496,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u57 Z1248 57),Z2230,Z3591⟩,⟨Z594,Z1446,Z2370,Z3840⟩,⟨Z792,(R u98 Z1739 98),(R Z2749 u119 119),Z3952⟩,⟨(R u82 Z1012 82),(R (R Z1980 u7 7) u47 47),Z3117,Z4050⟩⟩,⟨⟨⟨(R u71 Z380 71),Z4156,(R u71 Z380 71),(R u71 Z380 71)⟩,(R u82 Z1325 82),Z2259,Z3637⟩,⟨Z633,Z1502,(R u128 Z2475 128),Z3876⟩,⟨Z814,(R u34 Z1800 34),(R u63 (R u55 Z2814 55) 63),Z3972⟩,⟨(R u18 Z1089 18),Z2039,(R u128 (R u127 Z3296 127) 128),Z4069⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1392 u95 95) u123 123),Z2307,Z3726⟩,⟨Z713,Z1532,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R Z2885 u64 64),(R Z4009 u120 120)⟩,⟨(R u55 Z1142 55),(R u34 Z2119 34),Z3399,Z4099⟩⟩,⟨⟨Z531,Z1420,Z2343,Z3769⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2656,Z3931⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1922 34),(R Z3013 u121 121),Z4032⟩,⟨Z1202,Z2174,Z3506,Z4118⟩⟩⟩,⟨⟨⟨⟨Z293,Z4141,Z293,Z293⟩,(R u73 Z1267 73),Z2240,Z3604⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),Z2376,Z3854⟩,⟨Z796,Z1746,Z2755,(R Z3957 u120 120)⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨Z391,Z4161,Z391,Z391⟩,Z1337,Z2268,Z3644⟩,⟨Z648,Z1508,(R Z2483 u111 111),Z3895⟩,⟨Z818,(R u98 Z1826 98),(R u63 (R u55 Z2821 55) 63),(R Z3977 u120 120)⟩,⟨(R u82 Z1107 82),Z2046,Z3317,Z4073⟩⟩,⟨⟨(R u73 Z488 73),Z1398,(R (R Z2326 u111 111) u125 125),Z3737⟩,⟨Z718,Z1536,(R u55 Z2607 55),Z3916⟩,⟨(R u82 Z910 82),Z1881,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4018⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3462,Z4105⟩⟩,⟨⟨(R u73 Z542 73),Z1425,Z2356,Z3794⟩,⟨Z780,(R u128 Z1650 128),Z2681,(R Z3936 u120 120)⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z3085,Z4036⟩,⟨Z1213,(R (R Z2196 u47 47) u59 59),Z3546,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1230 u120 120),(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨(R u73 Z551 73),Z1430,Z2362,Z3823⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),(R u55 Z2704 55),Z3944⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u71 Z346 71),(R Z4146 u120 120),(R u71 Z346 71),(R u71 Z346 71)⟩,(R u18 Z1297 18),Z2252,Z3617⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2453,Z3863⟩,⟨Z807,Z1778,Z2778,Z3964⟩,⟨(R (R Z1074 u69 69) u81 81),Z2020,(R u128 Z3219 128),Z4060⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1366 u31 31) u59 59),Z2283,Z3670⟩,⟨(R u73 Z657 73),Z1515,(R u34 (R u18 Z2551 18) 34),Z3902⟩,⟨Z827,(R u98 Z1838 98),(R u55 Z2860 55),Z3985⟩,⟨(R u82 Z1119 82),(R u57 Z2067 57),Z3328,Z4079⟩⟩,⟨⟨Z512,Z1404,Z2332,Z3758⟩,⟨Z723,Z1551,(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨Z940,Z1905,(R u57 Z2969 57),Z4024⟩,⟨Z1191,(R u98 Z2152 98),Z3489,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4133,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1236,Z2226,Z3582⟩,⟨Z565,Z1439,Z2367,Z3835⟩,⟨Z789,(R u98 Z1735 98),Z2745,Z3949⟩,⟨(R u82 Z1009 82),(R u55 Z1961 55),(R u128 Z3114 128),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z4152,(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,(R u82 Z1316 82),Z2256,Z3632⟩,⟨Z627,(R (R Z1499 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3873⟩,⟨Z811,(R (R Z1795 u67 67) u97 97),(R Z2805 u120 120),Z3969⟩,⟨(R u18 Z1083 18),Z2028,(R u128 (R u127 Z3291 127) 128),Z4065⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1375,(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z694,Z1528,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R u55 Z2866 55),Z3997⟩,⟨Z1129,(R u73 Z2097 73),Z3337,Z4091⟩⟩,⟨⟨Z522,Z1412,Z2339,Z3763⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2647,Z3928⟩,⟨Z961,(R u34 Z1916 34),Z2978,Z4028⟩,⟨Z1198,(R u98 Z2161 98),Z3498,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R Z4137 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1256 u9 9),Z2231,Z3593⟩,⟨Z610,Z1447,Z2371,Z3841⟩,⟨Z793,(R u98 Z1740 98),(R (R Z2750 u119 119) u125 125),Z3954⟩,⟨Z1023,Z1985,(R Z3121 u123 123),Z4051⟩⟩,⟨⟨⟨(R u71 Z382 71),Z4157,(R u71 Z382 71),(R u71 Z382 71)⟩,(R u82 Z1331 82),Z2262,Z3639⟩,⟨Z634,Z1503,(R u128 Z2477 128),Z3878⟩,⟨Z815,(R u34 Z1801 34),(R u63 (R u55 Z2815 55) 63),Z3974⟩,⟨(R u18 Z1093 18),Z2041,(R u128 (R u127 Z3297 127) 128),Z4070⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3732⟩,⟨Z714,Z1533,Z2594,Z3912⟩,⟨(R u82 Z906 82),Z1867,(R u57 Z2921 57),Z4013⟩,⟨Z1156,(R u34 Z2122 34),Z3437,Z4101⟩⟩,⟨⟨Z532,Z1421,Z2344,Z3771⟩,⟨Z777,(R u128 Z1645 128),Z2664,Z3933⟩,⟨Z970,(R u34 Z1924 34),(R Z3015 u121 121),Z4033⟩,⟨Z1205,(R (R Z2191 u47 47) u59 59),Z3521,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4142,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u73 Z1273 73),Z2242,Z3613⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),Z2380,Z3858⟩,⟨Z797,Z1751,Z2767,Z3959⟩,⟨Z1058,Z2011,(R (R Z3199 u61 61) u64 64),Z4056⟩⟩,⟨⟨⟨Z392,(R Z4163 u120 120),Z392,Z392⟩,Z1341,Z2269,Z3651⟩,⟨(R u73 Z650 73),Z1509,Z2488,Z3896⟩,⟨Z819,(R u98 Z1827 98),(R u63 (R u55 Z2823 55) 63),Z3979⟩,⟨(R u82 Z1109 82),Z2052,Z3318,Z4074⟩⟩,⟨⟨(R u73 Z489 73),Z1399,(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨Z719,Z1538,Z2623,Z3917⟩,⟨(R u82 Z912 82),Z1886,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4019⟩,⟨Z1182,(R u34 Z2132 34),Z3463,Z4106⟩⟩,⟨⟨Z544,Z1426,Z2357,Z3813⟩,⟨Z781,(R u128 Z1651 128),Z2682,Z3938⟩,⟨(R u18 Z983 18),(R u98 Z1938 98),Z3086,Z4038⟩,⟨Z1214,Z2198,Z3553,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
