import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2202714 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1335354) (lf 90119) (lf 90119)) (lf 15637881001) (lf 132505178546321) (lf 66528305946681)) (node (node (lf 918828892453707914) (lf 128656685744206) (lf 918828892453707914) (lf 918828892453707914)) (lf 3959840787) (lf 66526963769369) (lf 3260709)) (node (lf 3691175955) (lf 1548473) (lf 15705333922) (lf 3490135)) (node (lf 1812127759) (lf 99739700883462732043010058) (lf 62129722712109) (lf 3441021))) (node (node (node (lf 9597689991) (lf 16644333688) (lf 9597689991) (lf 9597689991)) (lf 128654404575394) (lf 118211795902611) (lf 14020102025498824900700)) (node (node (lf 113259362508934) (lf 131956025983066) (lf 113259362508934) (lf 113259362508934)) (lf 12685090997) (lf 51133398278171) (lf 3424565)) (node (lf 101715094462613) (lf 1630279) (lf 1044962122311188646) (lf 3309923)) (node (lf 10805813393) (lf 1679437) (lf 139104396091597) (lf 113259361976336))) (node (node (node (lf 92919001391241) (lf 475190) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 16443449557) (lf 8658034785)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 66524279136281) (lf 68725987057755) (lf 3522875)) (node (lf 6107144219) (lf 127008023109831) (lf 132506789404841) (lf 3539307)) (node (lf 1482915) (lf 44535523139599) (lf 132507057856689) (lf 10201096216))) (node (node (node (lf 13624254603) (lf 786490) (lf 13624254603) (lf 13624254603)) (lf 11879686289) (lf 118211661586583) (lf 3457297)) (node (lf 86321931657363) (lf 1548349) (lf 778331) (lf 3342663)) (node (lf 119857170497674) (lf 15638012103) (lf 58830516477995) (lf 3539315)) (node (lf 92370185240710) (lf 62127843434573) (lf 8389599349) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 1080978823225868432) (lf 13872528070709319761976)) (node (node (lf 3154255887) (lf 119861129461846) (lf 3154255887) (lf 3154255887)) (lf 12013813906) (lf 136903762043081) (lf 3211559)) (node (lf 5838921751) (lf 1450145) (lf 958565) (lf 3391835)) (node (lf 1288081172219478030) (lf 129206509478091) (lf 68727060930637) (lf 3441023))) (node (node (node (lf 10134610055) (lf 475182) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 117661972979858) (lf 139104664527037)) (node (node (lf 79724190736521) (lf 15435874400) (lf 79724190736521) (lf 79724190736521)) (lf 16443220149) (lf 12765570287955625000986) (lf 3473719)) (node (lf 119309428007063) (lf 56630687948871) (lf 66528037642343) (lf 3424615)) (node (lf 352291) (lf 6241787981) (lf 1080994218401956012) (lf 9664503824))) (node (node (node (lf 900812294115631238) (lf 14630469686) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349391) (lf 1761367) (lf 3195139)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 16711622837) (lf 68725987057749) (lf 3309885)) (node (lf 6107127827) (lf 963883583378350214) (lf 136905372803273) (lf 3342701)) (node (lf 98967590600866) (lf 12322848423588720590862) (lf 132506990739632) (lf 10201333784))) (node (node (node (lf 11476885643) (lf 16107044922) (lf 11476885643) (lf 11476885643)) (lf 16174686377) (lf 118761685827734) (lf 3244315)) (node (lf 99516339658901) (lf 68723570860077) (lf 53332555800657) (lf 3359055)) (node (lf 103914386186389) (lf 14027399305) (lf 1630361895557480490) (lf 3252619)) (node (lf 3825541159) (lf 62127843434513) (lf 8389566517) (lf 10469769244)))) (node (node (node (node (lf 89070240874630) (lf 786467) (lf 89070240874630) (lf 89070240874630)) (lf 58827831894059) (lf 6107603027) (lf 136905574121688)) (node (node (lf 5301723147) (lf 128657222615126) (lf 5301723147) (lf 5301723147)) (lf 7852171315) (lf 136903761928345) (lf 3326251)) (node (lf 83573018345606) (lf 680003) (lf 1612345848116297798) (lf 3318163)) (node (lf 6509830173) (lf 129206375243915) (lf 110016824868412175078228012) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 14630469678) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 5973385299) (lf 16980476092)) (node (node (lf 114910844559501) (lf 16912449632) (lf 114910844559501) (lf 114910844559501)) (lf 1396146674501828646) (lf 14698561738) (lf 3211577)) (node (lf 6789122479188201341064) (lf 98530627489893313900199942) (lf 66527500754985) (lf 3211625)) (node (lf 1400995) (lf 15906480331) (lf 70926084186217) (lf 136349106503696))) (node (node (node (lf 2885804043) (lf 15704342582) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417102) (lf 47834326425623) (lf 3350935)) (node (lf 10403094675) (lf 136901614182553) (lf 68725987057693) (lf 3195205)) (node (lf 50031738707987) (lf 5436416071) (lf 1117024664621465800) (lf 3457393)) (node (lf 56628540153895) (lf 114912858267791) (lf 7852548179) (lf 131951596797976))) (node (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 1466419) (lf 53332287348809) (lf 3408159)) (node (lf 954862087519248530) (lf 12685058205) (lf 106390194929471084095537232) (lf 3162451)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 129758144512170) (lf 3449251)) (node (lf 7046897705) (lf 53331750363153) (lf 139104933028021) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 15704342563) (lf 4764852231) (lf 4764852231)) (lf 90068884478223274941366282) (lf 5839151123) (lf 136904768684216)) (node (node (lf 113809185431691) (lf 14630518874) (lf 113809185431691) (lf 113809185431691)) (lf 93091568025198314593337364) (lf 1117012018962432152) (lf 3506479)) (node (lf 1253401) (lf 1679561) (lf 128108608643271) (lf 3490145)) (node (lf 53328528777241) (lf 129207314768011) (lf 132507057873069) (lf 9664053264))) (node (node (node (lf 84122371432583) (lf 15704342574) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 7852499029) (lf 8658067577)) (node (node (lf 7674638247921714299016) (lf 16912449637) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1515577) (lf 120410617757850) (lf 3391803)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 434217) (lf 15906480269) (lf 13577380161132188991536) (lf 10939990040))) (node (node (node (lf 5033517067) (lf 548922) (lf 5033517067) (lf 5033517067)) (lf 62125695688749) (lf 12617996332616565440534) (lf 3514795)) (node (lf 12013756563) (lf 1414163272303001642) (lf 6510338127) (lf 3342661)) (node (lf 120407060603019) (lf 7047094345) (lf 1925227) (lf 3359091)) (node (lf 56628540137479) (lf 114363102445710) (lf 203417436569650) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 119860592590926) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 66526963769429) (lf 3522847)) (node (lf 1677910023) (lf 16980091037) (lf 1859683) (lf 3359063)) (node (lf 846764701413179532) (lf 58829979623499) (lf 129207784521898) (lf 3219847)) (node (lf 15637749927) (lf 132505178595529) (lf 136355885252788) (lf 1335342))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 941365585509941392) (lf 13872528070710125199448)) (node (node (lf 1171471) (lf 131955220676686) (lf 1171471) (lf 1171471)) (lf 92484965266054652776169490) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 5838659603) (lf 1548465) (lf 827491) (lf 3539287)) (node (lf 1288081172622163990) (lf 99740291179273090748661770) (lf 68726792478797) (lf 3359103))) (node (node (node (lf 10134560903) (lf 16912449571) (lf 10134560903) (lf 10134560903)) (lf 128654337392778) (lf 120410819158163) (lf 14020102025498824900668)) (node (node (lf 113259295359110) (lf 136354072559706) (lf 113259295359110) (lf 113259295359110)) (lf 12416622741) (lf 51133398212635) (lf 3359031)) (node (lf 119307280507029) (lf 47834058006599) (lf 127558852591782) (lf 3342691)) (node (lf 10805780625) (lf 5436448843) (lf 139104396091565) (lf 117657408552976))) (node (node (node (lf 110511187435657) (lf 548918) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 14564368533) (lf 8657969249)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (lf 11511025036863824265240) (lf 53332555816989) (lf 3178813)) (node (lf 32437539397651) (lf 118211393151111) (lf 136904835915977) (lf 3178861)) (node (lf 1417385) (lf 44535523106831) (lf 132507057660081) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 827450) (lf 10403045515) (lf 10403045515)) (lf 16174686381) (lf 118761685926086) (lf 3490065)) (node (lf 117108257235091) (lf 33539064504349) (lf 6376054863) (lf 3162443)) (node (lf 1286173) (lf 13490512009) (lf 1630362445917470794) (lf 3277173)) (node (lf 126455045701766) (lf 53331750412361) (lf 8121131093) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 14362632278) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 1728595) (lf 136905641238745)) (node (node (lf 5301739535) (lf 14362083414) (lf 5301739535) (lf 5301739535)) (lf 1482805) (lf 119311441666201) (lf 3309863)) (node (lf 84023517546404981246148614) (lf 103366442483872) (lf 1892455) (lf 3490139)) (node (lf 1318945) (lf 113813212455051) (lf 68727060930605) (lf 3473791))) (node (node (node (lf 11208351879) (lf 548910) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 119860996235410) (lf 16980541676)) (node (node (lf 97316511015053) (lf 15704342624) (lf 97316511015053) (lf 97316511015053)) (lf 16443154581) (lf 12765570287955624935450) (lf 3506487)) (node (lf 101715094446217) (lf 47834057990151) (lf 62129454243913) (lf 3457383)) (node (lf 417827) (lf 7315529805) (lf 1135037413930401964) (lf 126453501706256))) (node (node (node (lf 900812294652502150) (lf 786486) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189316623) (lf 48934106587207) (lf 3227907)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 12416524441) (lf 53332555767837) (lf 3350935)) (node (lf 3959644171) (lf 1035941177416278150) (lf 136905372803241) (lf 3285391)) (node (lf 1368103) (lf 12322848423038629232654) (lf 132506990543024) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 16643981370) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 118211594469526) (lf 3375389)) (node (lf 117108525703317) (lf 68723570860061) (lf 53332555800609) (lf 3457359)) (node (lf 103914386186381) (lf 15638143177) (lf 130307900334283) (lf 3375481)) (node (lf 7046766631) (lf 62128917192781) (lf 68727597867061) (lf 10469810204)))) (node (node (node (node (lf 1105927) (lf 1335392) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 5704933395) (lf 136905574121656)) (node (node (lf 3154239495) (lf 131955757547606) (lf 3154239495) (lf 3154239495)) (lf 4094107701) (lf 1117012018962530504) (lf 3408175)) (node (lf 117657945956498) (lf 811075) (lf 1612345848116297766) (lf 3375457)) (node (lf 2214797329) (lf 129207314800843) (lf 110016824881924623227781164) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 786478) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 6241820755) (lf 139104597409980)) (node (node (lf 114910844690577) (lf 15435874405) (lf 114910844690577) (lf 114910844690577)) (lf 1396146674501828630) (lf 120410617757850) (lf 3277113)) (node (lf 7969714099905612644488) (lf 98531217785703672605851654) (lf 66528037642313) (lf 3309929)) (node (lf 1466531) (lf 13758980237) (lf 62129722695761) (lf 138548129792016))) (node (node (node (lf 5033287691) (lf 16107044918) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 12617996333166656897094) (lf 3416479)) (node (lf 14161191059) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 50031738707979) (lf 5973286983) (lf 1080992019110232232) (lf 3482023)) (node (lf 30239724199943) (lf 114363102478534) (lf 7852417075) (lf 136349643374616))) (node (node (node (lf 86321394720907) (lf 14630469699) (lf 86321394720907) (lf 86321394720907)) (lf 32439284441139) (lf 66526963769431) (lf 3440927)) (node (lf 1237015) (lf 16980091061) (lf 106390194929471084095537184) (lf 3277139)) (node (lf 720662262378037388) (lf 1663051) (lf 1062978719843958954) (lf 3506553)) (node (lf 11879653543) (lf 62128917192721) (lf 136905641074869) (lf 136349911810076)))) (node (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 90068884532266470469812234) (lf 6107586579) (lf 1121530463204868280)) (node (node (lf 113809185431687) (lf 14630559834) (lf 113809185431687) (lf 113809185431687)) (lf 12416622771) (lf 1117012018828214424) (lf 3522863)) (node (lf 31338296188951) (lf 1745097) (lf 127558852821190) (lf 3514795)) (node (lf 53328528744465) (lf 981897982156300426) (lf 139104127639757) (lf 9664118800))) (node (node (node (lf 110510650499207) (lf 16107044910) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 14564368595) (lf 8658067569)) (node (node (lf 7674638256168252850316) (lf 128658296356966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 66524279136309) (lf 120410617757850) (lf 3440955)) (node (lf 7969822190145161560200) (lf 113812943986823) (lf 108807751488355205353373736) (lf 3441003)) (node (lf 10773348927599370633250) (lf 1062963875027697804) (lf 13577380161132188794928) (lf 10200924184))) (node (node (node (lf 9597722763) (lf 13825065018) (lf 9597722763) (lf 9597722763)) (lf 62125695688745) (lf 119311441748167) (lf 3547567)) (node (lf 14161240211) (lf 1414163272303001626) (lf 794719) (lf 3162439)) (node (lf 85772310036618) (lf 7047159881) (lf 59930565173323) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 113813011087502) (lf 203417436438578) (lf 10469359644))) (node (node (node (lf 112710479126669) (lf 13825212494) (lf 112710479126669) (lf 112710479126669)) (lf 32439284424723) (lf 53332287332377) (lf 3178789)) (node (lf 3691192343) (lf 139100905971869) (lf 7181492323) (lf 3408215)) (node (lf 2214813719) (lf 58829979639883) (lf 1941613) (lf 3375485)) (node (lf 12416589993) (lf 114912858284177) (lf 138554908508340) (lf 442403))))) (node (node (node (node (node (lf 1138823) (lf 13825064995) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 1080978823360118928) (lf 13872528070710125199416)) (node (node (lf 1140973579) (lf 136353267253326) (lf 1140973579) (lf 1140973579)) (lf 12081062050) (lf 136903762043093) (lf 3326245)) (node (lf 3691175943) (lf 1548449) (lf 860261) (lf 3178841)) (node (lf 1288081172622163982) (lf 99740291233316286277107722) (lf 68726792478765) (lf 3383707))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 120410953375891) (lf 14020102025498824769596)) (node (node (lf 82209907429028706310520840) (lf 138553095848026) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16443187381) (lf 50033349713947) (lf 3408183)) (node (lf 101715094462601) (lf 56630151028807) (lf 127008761233574) (lf 3359079)) (node (lf 1335331) (lf 6241755211) (lf 132507057627309) (lf 119856431841296))) (node (node (node (lf 110512261177481) (lf 13825065014) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488486540) (lf 16443416725) (lf 3162371)) (node (node (lf 3422740499) (lf 136355146301546) (lf 3422740499) (lf 3422740499)) (lf 11511308765289616048152) (lf 68725718605901) (lf 3244349)) (node (lf 50031738724379) (lf 127007486173319) (lf 136904835915945) (lf 3244397)) (node (lf 1482921) (lf 12322848423588720623686) (lf 132506789224625) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 15435874362) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 972895731106496662) (lf 3522833)) (node (lf 99516339626131) (lf 68723570860085) (lf 778327) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 14564335817) (lf 1630362445917470762) (lf 3309941)) (node (lf 1384489) (lf 62128917192783) (lf 8121131061) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 14630469667) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 50033618231379) (lf 136905641238713)) (node (node (lf 43433863553039) (lf 14362124374) (lf 43433863553039) (lf 43433863553039)) (lf 3825639475) (lf 136903762043033) (lf 3195179)) (node (lf 118207768879251) (lf 581699) (lf 57731273482311) (lf 3244381)) (node (lf 2214830105) (lf 129207314784459) (lf 68726792233005) (lf 3506559))) (node (node (node (lf 13355835527) (lf 13825065006) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 119861130453138) (lf 139104597409980)) (node (node (lf 114910844559503) (lf 16107044960) (lf 114910844559503) (lf 114910844559503)) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3522871)) (node (lf 119307280490633) (lf 56630151012359) (lf 62129454243881) (lf 3539303)) (node (lf 811043) (lf 7315628109) (lf 1135039063399170220) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 827446) (lf 1138699) (lf 1138699)) (lf 25841409253391) (lf 48934106587159) (lf 3293443)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 16711622825) (lf 68725987057741) (lf 3547567)) (node (lf 6107127819) (lf 1035945575462789254) (lf 132506789159081) (lf 3375473)) (node (lf 30239724216359) (lf 114912858300615) (lf 132506722107568) (lf 126454038577176))) (node (node (node (lf 13624500363) (lf 16912449594) (lf 13624500363) (lf 13624500363)) (lf 16174686353) (lf 1777753) (lf 3391773)) (node (lf 117110136348821) (lf 11658617006051033448476) (lf 53332555735073) (lf 3490127)) (node (lf 103914654638221) (lf 14564270217) (lf 130307900334251) (lf 3408249)) (node (lf 3825606697) (lf 53331750395921) (lf 112434676557187076642734132) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 1335397) (lf 1543626759) (lf 1543626759)) (lf 58827831861259) (lf 6107619411) (lf 136905573990584)) (node (node (lf 5301723143) (lf 136353804124246) (lf 5301723143) (lf 5301723143)) (lf 7852204085) (lf 977398781112287384) (lf 3440943)) (node (lf 117657945956486) (lf 630857) (lf 1612345848116068390) (lf 3408225)) (node (lf 6509830169) (lf 120410416439435) (lf 139104396091627) (lf 9663963152))) (node (node (node (lf 7305658333200028598407) (lf 827438) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992683) (lf 7852433491) (lf 1056863)) (node (node (lf 6493974569610265067656) (lf 15704342629) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396146674501730326) (lf 14698561690) (lf 3309881)) (node (lf 7969822190145161576596) (lf 98531217821732469624815622) (lf 66528037642281) (lf 3342697)) (node (lf 1859747) (lf 15906513101) (lf 62129722695729) (lf 85772107743256))) (node (node (node (lf 2885902347) (lf 16643981366) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 12617996333166656897046) (lf 3449251)) (node (lf 10403111059) (lf 33539064422427) (lf 6510338139) (lf 3260741)) (node (lf 85232590957988797898440714) (lf 7047028807) (lf 1117020816129196200) (lf 3506545)) (node (lf 56628540203047) (lf 936862535504150670) (lf 6644457523) (lf 138548666662936))) (node (node (node (lf 95118293049483) (lf 786499) (lf 95118293049483) (lf 95118293049483)) (lf 3691421747) (lf 53332287348761) (lf 3473695)) (node (lf 1677910035) (lf 12684992669) (lf 106390194929471084095471648) (lf 3293523)) (node (lf 846764701413228692) (lf 50033081294923) (lf 129758144315562) (lf 3539321)) (node (lf 12416524455) (lf 132505178595533) (lf 139104664330421) (lf 138548935098396)))) (node (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 129204227498123) (lf 102157552558725185994768402) (lf 2072701)) (node (node (lf 79174434898054) (lf 126458467762266) (lf 79174434898054) (lf 79174434898054)) (lf 12685058227) (lf 1794139) (lf 3178801)) (node (lf 48932092911641) (lf 1745101) (lf 127558852821158) (lf 3539297)) (node (lf 88521223381137) (lf 1053955576194228362) (lf 139104127639725) (lf 9664151568))) (node (node (node (lf 92919001325703) (lf 16643981358) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 16443416787) (lf 8658067553)) (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 31339772715033) (lf 53332555817045) (lf 3473723)) (node (lf 1269787) (lf 127008023060679) (lf 136905372803303) (lf 3457387)) (node (lf 1384611) (lf 1695823) (lf 13577380161131920359472) (lf 10200989720))) (node (node (node (lf 10403029131) (lf 14362001466) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 119311441748119) (lf 3383707)) (node (lf 14161436819) (lf 1414163272302936090) (lf 6376087639) (lf 3211591)) (node (lf 119857237680274) (lf 14027399367) (lf 59930565173291) (lf 3424627)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 203416228479026) (lf 10469425180))) (node (node (node (lf 112711552966797) (lf 13825253454) (lf 112711552966797) (lf 112711552966797)) (lf 3959873587) (lf 66526963769417) (lf 3195173)) (node (lf 5838675991) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3424599)) (node (lf 2214813711) (lf 50033081278475) (lf 68727060930667) (lf 3391869)) (node (lf 11879653513) (lf 132505178595473) (lf 2039929) (lf 1335350))))) (node (node (node (node (node (lf 1204359) (lf 13825761358) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 1080978823360086160) (lf 13872528070710125068344)) (node (node (lf 1140973575) (lf 138552290541646) (lf 1140973575) (lf 1140973575)) (lf 98968060313746) (lf 119311441764505) (lf 3162407)) (node (lf 5838659591) (lf 1515697) (lf 893029) (lf 3359067)) (node (lf 1288081172622131214) (lf 120410416455883) (lf 59930564993069) (lf 3408255))) (node (node (node (lf 13355786375) (lf 442414) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 119861130461395) (lf 14020102025498287898684)) (node (node (lf 82209907429036952849072140) (lf 827488) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058197) (lf 12765570287955625001034) (lf 3424567)) (node (lf 119307280507017) (lf 56630687899719) (lf 1908841) (lf 3408231)) (node (lf 319523) (lf 7315497035) (lf 139104127393965) (lf 9664462864))) (node (node (node (lf 110512261243017) (lf 14362001462) (lf 110512261243017) (lf 110512261243017)) (lf 26941189349415) (lf 1098997070630109332) (lf 3187075)) (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 12416622745) (lf 68725718605853) (lf 3277117)) (node (lf 3959644179) (lf 127008023044231) (lf 128108608430249) (lf 3309933)) (node (lf 1482925) (lf 12322848423588720623630) (lf 132506990739664) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 15704342586) (lf 13624270987) (lf 13624270987)) (lf 11879653521) (lf 118761685926038) (lf 3211543)) (node (lf 117108525670547) (lf 33539064438813) (lf 778319) (lf 3342667)) (node (lf 86322065875085) (lf 15638077641) (lf 1630362445917274154) (lf 3342709)) (node (lf 3288670247) (lf 53331750412305) (lf 8389566549) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 14631067738) (lf 1335443) (lf 1335443)) (lf 32438747488267) (lf 5839167571) (lf 136905641107641)) (node (node (lf 3154239499) (lf 126458199326806) (lf 3154239499) (lf 3154239499)) (lf 4094074931) (lf 136903762026649) (lf 3309867)) (node (lf 118207768879239) (lf 614467) (lf 57731273482279) (lf 3342685)) (node (lf 2214830097) (lf 120410282221707) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 11208417415) (lf 14362001454) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 1744981) (lf 16980541628)) (node (node (lf 97316510998665) (lf 16643981408) (lf 97316510998665) (lf 97316510998665)) (lf 31339772698647) (lf 120410684874907) (lf 3178809)) (node (lf 119309428007061) (lf 56630687883271) (lf 66527500755017) (lf 3178857)) (node (lf 1368227) (lf 14027432139) (lf 1974385) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 15435874358) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417126) (lf 48934106488855) (lf 3326211)) (node (lf 10134659219) (lf 16711622809) (lf 53332555702301) (lf 3178821)) (node (lf 6107389979) (lf 1646665) (lf 136904835670185) (lf 3408241)) (node (lf 56628003282983) (lf 114912858300559) (lf 1085497268139327664) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 13825065027) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961228892078224) (lf 53332287348821) (lf 3359007)) (node (lf 954862087250813074) (lf 11658900734476825231388) (lf 53332287299617) (lf 3539279)) (node (lf 103914386137229) (lf 15638012041) (lf 129758144512202) (lf 3424633)) (node (lf 7046832169) (lf 62128917192777) (lf 139104933028053) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 90067113590792198824411146) (lf 50033618214931) (lf 1121530463204868280)) (node (node (lf 5301985295) (lf 138552827412566) (lf 5301985295) (lf 5301985295)) (lf 7852236853) (lf 1117012018962530456) (lf 3457327)) (node (lf 117657878806662) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3440993)) (node (lf 6509830161) (lf 129206509461643) (lf 132507057873101) (lf 10939924496))) (node (node (node (lf 1122313) (lf 15435874350) (lf 1122313) (lf 1122313)) (lf 15906218155) (lf 6241853525) (lf 25636634718)) (node (node (lf 7674566190327676371080) (lf 16643981413) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146124410372118) (lf 14698496154) (lf 3359035)) (node (lf 7969822186296669536392) (lf 118211393167559) (lf 108807456308923179341512744) (lf 3359083)) (node (lf 368681) (lf 14027432077) (lf 13577380161132188991568) (lf 10200834072))) (node (node (node (lf 5033385995) (lf 16912449590) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 12617996333166656798742) (lf 3482023)) (node (lf 14161207443) (lf 32439015923739) (lf 6510338135) (lf 3293509)) (node (lf 120407060603027) (lf 5973352521) (lf 1117024664621220008) (lf 3539313)) (node (lf 56628003266567) (lf 114363102478478) (lf 203417436569682) (lf 10469269532))) (node (node (node (lf 112710479093899) (lf 117661569302606) (lf 112710479093899) (lf 112710479093899)) (lf 3959857203) (lf 66526426882073) (lf 3490079)) (node (lf 30238247673875) (lf 16980091053) (lf 106390194929471083827036192) (lf 3342675)) (node (lf 846764701413228684) (lf 58829174317131) (lf 1062978719843958954) (lf 3187075)) (node (lf 11342766217) (lf 114912858316945) (lf 138555110105268) (lf 376867)))) (node (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 94569476931722) (lf 120410953392339) (lf 68727329366109)) (node (node (lf 113259362508938) (lf 128657491050586) (lf 113259362508938) (lf 113259362508938)) (lf 16443154611) (lf 51133398278219) (lf 3309875)) (node (lf 84122774184073) (lf 14228750536) (lf 1044962122311188646) (lf 3162467)) (node (lf 10805813401) (lf 1053962173263995018) (lf 130307900154029) (lf 9664225296))) (node (node (node (lf 110511187370119) (lf 16912449582) (lf 110511187370119) (lf 110511187370119)) (lf 12684992653) (lf 14295916693) (lf 8658034801)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524279136297) (lf 53332555817037) (lf 3506491)) (node (lf 3959660571) (lf 118210990497927) (lf 132506789404873) (lf 3506539)) (node (lf 1417379) (lf 44535523139655) (lf 132507057856721) (lf 10201022488))) (node (node (node (lf 11476770955) (lf 14630469690) (lf 11476770955) (lf 11476770955)) (lf 11216124826914660876304) (lf 119311441649815) (lf 3375377)) (node (lf 1220629) (lf 1414162721943142426) (lf 6376087631) (lf 3293511)) (node (lf 119857237680266) (lf 14564270279) (lf 59930564976683) (lf 3506547)) (node (lf 88859811120682653817520134) (lf 53331750412365) (lf 2007157) (lf 10469457948))) (node (node (node (lf 918828891648401546) (lf 126457662455886) (lf 918828891648401546) (lf 918828891648401546)) (lf 3691405331) (lf 53332287234073) (lf 3227941)) (node (lf 47832447000599) (lf 1135011022027194524) (lf 15436898466) (lf 3473751)) (node (lf 2214780943) (lf 58829174300683) (lf 62129722712141) (lf 3416479)) (node (lf 15637815465) (lf 132505178579089) (lf 66528306077785) (lf 475171))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233e3d3825d1065 0xf12468c5070b21 0xc7a469c3e509b2 0xd741eb48d586ca) (w 0x22412848d787b6 0x19be3c2866e91b3 0x1ca446dc7710d29 0x22a429488ae91bb)) (q (w 0x23860a7818291bf 0xf5a471c0650139 0x1dc43b748e587ee 0x23a60a7886091cf) (w 0xc7a475c3650935 0x1dc438b48ed8916 0x180a3b7c4f70ede 0x53c43248ef8a52))) (q (q (w 0x19bc38948f1913a 0x18da47ac18711e7 0x1daa47bc65d0f06 0x1e1438948f98f0a) (w 0x23f63c2878291f7 0x240631b88ff8e26 0x1e1435b490389ee 0x241632b872a8d6f)) (q (w 0x23f43b549078a2e 0x1a8a484c63711fb 0xe4c25848f991f2 0x24360fc85569217) (w 0x2352487c02907b1 0x24461ec88d5875e 0x1e0c489c7850e99 0xfdc1fd831e922b)))) (q (q (q (w 0x246632d8678922f 0x1da43a2491b830a 0x164618b85910da6 0x93a331c71b0cc5) (w 0x1e3431b491d83aa 0x18dc32d878e923f 0x1d4c33a46798cf2 0xc841ed49218d2e)) (q (w 0x249619083d89247 0x11a2493c3fb07b1 0x53c0c24929821e 0x244648883da9257) (w 0x24b626d84e11131 0x1eaa497c21104a1 0x2272498c7a30682 0x188a499c8890682))) (q (q (w 0x24d631c85eb05ca 0x24de1ae836508d1 0xc7a392c9130e49 0x24840c2491387ea) (w 0x65407d81869273 0x24f62ca85c69277 0x235249fc2f902ed 0x123430c49418876)) (q (w 0x251632e877a9287 0x1baa4a3c71b0e31 0x25263c586eb8ea6 0x1a9a376c71b0dd9) (w 0x23cc27a46558caa 0x55c0ac80109297 0x1c1e3c28706929b 0x196435f494f8e26))))) (q (q (q (q (w 0x254e3bf86b892a3 0x254438549558ce2 0x20044a6885e92a3 0x203e4078010929b) (w 0x424abc8250021 0x200400849599026 0xc5c32886d89003 0xd041e9495b8d0a)) (q (w 0x1e263c4863692bb 0x23b24afc387096d 0x195c34b48ed890e 0x258e15c82b492c3) (w 0x5760af800b02b9 0x1aaa0afc7850d45 0x1dc437e46a38cb2 0x115c4b2c6730dfb))) (q (q (w 0x1be63c286f892cf 0x1d5a4b4c6550ce5 0x45a4b5c5bd0cb6 0x1ff4008496d81aa) (w 0x25be3a9878a8ffb 0x94c34bc6370d2e 0x25ce32d869a92e3 0x21524bac27d056d)) (q (w 0x25de425884708e6 0x1df24bcc6f90e25 0x196433b497b8efe 0x25f624686148cb3) (w 0x6ec35887790cf9 0x202e40581c892ff 0x7224c0c6cf062d 0x19443424825904a)))) (q (q (q (w 0x1d6c2ed46518376 0x1a1637d86538ca6 0x1a9237dc395096d 0x260e15b82db12a6) (w 0x1ba24c2c27d05b5 0x1c22374c7130f0a 0xcdc1ec49878efe 0x18f431c88ae9313)) (q (w 0x18fc32188ae9317 0x263e2d085ca931b 0x2646425864110a9 0x20ba353c8db0d4d) (w 0x19c04e48db89ca 0x61a4c9c3d907a6 0x265e417899592ce 0x266627284e11111))) (q (q (w 0x14524cdc3950961 0x1fe4008499d8a52 0x201e4038010933f 0x268627284db1115) (w 0x22aa4d1c4db1151 0x204a4d2c4db09f6 0x190445f481389b6 0x24840c349a79152)) (q (w 0x108423349a984a6 0xd9c2aa49ab890e 0x1fb24d6c5cb0b92 0x1e324d7c865027e) (w 0x19de33b878d8e36 0x23224d8c679030d 0x26364c688ad0c82 0x26ce1b2836b0b99)))))) (q (q (q (q (q (w 0x16f432bc6570ea1 0x1ac2ba85008ea3 0x20bc239883c936b 0x22c42638898936f) (w 0x9042ba44c78fd2 0xed42d649b9846a 0xc6c18e84089377 0x1cde3c28736937b)) (q (w 0xb724dfc34507b1 0x1d724e0c2eb0422 0x19405a49c38ee2 0x1e143ac49c580be) (w 0x271e2bd85c88f0b 0x11924e4c34307b1 0x178431249cb883e 0x21240ea889c939b))) (q (q (w 0x274620f831e939f 0x274e3ad877f0d49 0x18224a2c9450eb1 0xf741ec49d58ed6) (w 0x18844bd876c93af 0x1a9c12a476d8c0a 0x27663bb86448d4f 0x276e0dd80030cf6)) (q (w 0x181a4eec20b0426 0x1dfc3ad49df8bc6 0x17644e982b293c3 0x278e108825493a7) (w 0xa4f2c36d0091 0xd32322c6470c8a 0x254c393464786ba 0x1d3e4bd874e93cf)))) (q (q (q (w 0x176a4f4c03107b1 0x23e430449eb8bc2 0x191c1eb48f9856a 0x1dfc349464787b6) (w 0xaca35cc6b913db 0x84441e49ef84fa 0x19410f49f190d6 0x27d61fc831e93e7)) (q (w 0x1b024fbc27d05bd 0x6d427f465b8cb6 0xb6c35b877a89ff 0xe4c1ed46c18c4a) (w 0x172c1b3840293f3 0x19c2bc49fb8b92 0x14a430449fd80ca 0x28062ca857093ff))) (q (q (w 0x280e26d84e710f5 0x18aa502c92d0726 0xb843174a078bbe 0x282e2ca862a9413) (w 0x212a506c4db0f91 0x9f42ee4a0f89b6 0x204e40980109423 0x1192509c4410bf1)) (q (w 0x19ea232c8ed021a 0x28560dd86f10eee 0x281a3adc9ed0eb5 0x20ca50bc5d70af6) (w 0x177c3174a1989b6 0x287626d88aa9437 0x1af439ec7530e79 0x218410889f70ad2))))) (q (q (q (q (w 0x18c4154862a93ef 0x28863bf8738943f 0x10f42144a238d4a 0x289e2bd8630944b) (w 0x1d763ae87710e75 0x147a514c65b05b1 0x27b439c4a2b8396 0x27b62b482510e73)) (q (w 0x1bc2516c57b0b8d 0x28be36786f18eee 0x1b3c371c7770dc5 0x221a518c3170702) (w 0xe4c25d4a338bc2 0x28de2f7862e946b 0x27fa51cc2570b75 0x15f42dd49ff8c6a))) (q (q (w 0x1ca63b887289477 0xf5a51ec34107b5 0xcc2354a3f80c6 0xcdc1e94a41805e) (w 0x29161c3831e9487 0x1552523c94108d1 0x29262e385cb03fe 0xc7a525c441063d)) (q (w 0x11aa1b6c44106da 0x12bc2334a4d8686 0x29461af831e949f 0x197632e87590bad) (w 0x184430c82a50bf5 0x1d6650b8562854b 0x285e29385df0c21 0x184430a82010aa5)))) (q (q (q (w 0x1a6e4b5869a94a7 0x1b3a3dcc7b90021 0x1b3e18b800313b2 0x25ae139827b13b5) (w 0x276603a82f502e1 0x184a0dec1bd0021 0x256c0dd4a558a4e 0x295e220862a92b7)) (q (w 0xc7a52cc43b0961 0xd7c1a44045808a 0x29761f984f694b7 0x1d5252fc06b07b5) (w 0x23b449447558e36 0x298e1c983d294c3 0x299630882010c29 0x299e41380890f35))) (q (q (w 0x29a627280fd0305 0x181a535c77f0ce1 0x178447ec63711fa 0x29be48084f294db) (w 0x129c538c9870f0d 0x18f42608a738c6e 0xdf43674a7589aa 0xd74291437d86ea)) (q (w 0x255416e4a7786ce 0x29ee120862a94f3 0x12d4258806b0739 0xacc4b4818694fb) (w 0x15a416b85dc94ff 0x2a0e13485c89503 0x12a542c57d0ac5 0x1732025c02706c6))))))) (q (q (q (q (q (q (w 0x25e427b4a878a7a 0x29ac3844a8988ae 0x105c20686ce8e13 0x105e29385cc881b) (w 0x614479c8f309ed 0x2a2e04583e714d7 0x259a546c13f0305 0x29a653480fd08ea)) (q (w 0x2a3e18f841f0735 0x12aa548c34108d5 0x1ac51f4a938982 0x18dc33b8184947f) (w 0x175c38d875e8cef 0x1b2c3734a958e16 0x2a5e00183830c9e 0x1c6254cc59b0add))) (q (q (w 0xfbc2db47198eaa 0x1a8c38047558a56 0x25a415946a38566 0x23ce47981829537) (w 0x60a54ec3e50b6d 0xf8c27b496792ce 0x13dc1f2883a953f 0x2a8e0c887da9543)) (q (w 0x1c02552c1950f75 0x115c3c6c6370f1a 0x2aa63c38636954f 0x29ba555c4d114dd) (w 0x1dfc3c34aad8982 0x18843bec6370efa 0x1b6636c83168f0f 0x188a557c0390261)))) (q (q (q (w 0x25bc3954ab18ef6 0x20ec29485110c6e 0x25be2df86108e57 0x1e0e3c188fb09e1) (w 0x1c962db87250a21 0x2a9a380c71b0e01 0x196c3c748fb8212 0x2ace31b82df154f)) (q (w 0x1e3c356c6cd0d59 0x119a55ac6370566 0xf4a55bc4630062 0x181255cc3d7005a) (w 0xa41ed4abb8572 0x2afe5268343157b 0x118a560c6ad056d 0xd32561cab70696))) (q (q (w 0x23ba562c3d31572 0x65c3cc49099212 0x2b260848182958f 0x186248ac9150c6d) (w 0x2b2e2a2851d03ea 0x1882369c6d3062d 0xd223a7c5b70e9e 0xd2628d851d0066)) (q (w 0x24342924acd8a4e 0x149c2db490d8a36 0x2b4629e8610959f 0x1fe4008810d1549) (w 0x2b4e0a782de8ff3 0x12c256ac3891589 0x53c2554ad7871a 0x1b5e36b831695b3))))) (q (q (q (q (w 0x164256dc4e10c6d 0x7ac29d4591845e 0x1eea56ec5110a2e 0x11b42408467021a) (w 0x1e0e3c1863695bf 0xc5a570c14f1051 0x9b43cc4a2f945e 0x1c2a572c19715c7)) (q (w 0x2a9c31b470b8e36 0x2a9e08482b28e37 0x20da573c9091075 0x2b9c41b472b8e56) (w 0x15bc036839a95cf 0x1c6c16d439b8ae2 0x2ba6315883e8e37 0x4244134aeb8982))) (q (q (w 0x13e41b9856e95db 0x2b6c47f84f495df 0x29c425448ff8982 0x149c2e44a718c6e) (w 0x2bc619488d295b7 0x171a579c34108c5 0x252431b4af58a7a 0xa1e0d982869293)) (q (w 0x78a0f0c1af03c1 0x6d428041e3835e 0x87e0d8821e8a03 0xa22110c1b10441) (w 0x6cc14242898366 0x88e0d88222850b 0x23ba10cc1a90431 0x141429b48ef8c7e)))) (q (q (q (w 0xcd618683348a6f 0xe0a1c2c30f0709 0xc3c1c04383861e 0x86e0d4821a8703) (w 0x14ea29cc5050a71 0x14242f6453b8a0a 0xa0e0d582828bdb 0x164a0edc1a703b5)) (q (w 0x141c2c745938a0e 0x1076188841c8b1f 0x77a10bc1a9042d 0x69c0ee41df834e) (w 0xcce186833283bb 0x13f2198c30d0661 0x136c49d44fd835a 0x26ae08689aa9277))) (q (q (w 0x2a4a470c4e111c1 0x190c52e4a9389aa 0x27ce0d889f294bb 0x26d254bc30f152d) (w 0x6a44ee49b5836a 0x2a2626b8a8893bb 0x2a2a1bec30f06f9 0x13545564a8b89ce)) (q (w 0x29a626d8a68955b 0x23ca206c3110819 0x136c47f48f389b6 0x236e46d899691ff) (w 0xa326c64d0005 0x1924001464f8c9e 0xe32580028c93 0x6ea325c67b0375)))))) (q (q (q (q (q (w 0x19fc0dd467b8cfa 0x19fe34081ba8cfb 0xa620ddc6830375 0x1b4418b42998d42) (w 0xc5e36a83168d03 0x18da341c78f0c6d 0x1dfc33646378f16 0xa663b882988cdb)) (q (w 0x1992330c7530cc1 0x1ddc38f46658d9a 0x1b363bb86da8d43 0x1a32343c7770d0d) (w 0x1de4324468d8ef2 0x19ee3bc867a8c93 0xa340c7790d01 0x1da433e40038ed2))) (q (q (w 0x1b463b486d28cfb 0xc5a33fc74b0cfd 0x1c4436f43178e96 0x1b5638886f48da7) (w 0x1b5a326c7110c99 0x1b2c34846d78e22 0x193e365864e8d23 0x420d7c1af0021)) (q (w 0x6d400841c18382 0x6960d28010836b 0x420d8c1b10021 0x6fc00841b38366) (w 0x1b2e4018010837f 0x4236dc8150021 0x207400846df902e 0x1c463ec80108deb)))) (q (q (q (w 0x4238fc8210021 0x1e5c008474b9036 0x2600481c88023 0x722006c00d0391) (w 0xc4c27e400f801e 0x139456441c98a06 0x1d4e03489b489fb 0x2ab23b4c1971515)) (q (w 0x65453447718c7a 0x1de627288fa8eef 0xf4a3bfc63d11fd 0x15542e6478b8642) (w 0x1e3e2d5823d0386 0x1e5e00680090365 0x1f66297853112b5 0x2922401c9150b75))) (q (q (w 0x19c1cf48158b42 0x206e1ec83d3102f 0x171c2e6823d0b55 0x2a1439e8636903b) (w 0x16a2410c8391076 0x193a47dc62f0482 0x61c47fc1070206 0x26d61a2899e932f)) (q (w 0x5da534c4f91599 0x193c37b4a8b827a 0x3c004899e955b 0x15f441d4ac9801a) (w 0x200e2be8802959b 0x2bde258840b08a9 0xf5a57cc0590701 0x102c25a4afb870e))))) (q (q (q (q (w 0x247c32c818295fb 0x2c0620d837c95ff 0x2c0e26f84a90956 0x1892582c3210789) (w 0x15ec3104b078efa 0xb241668ac89613 0x2c362e986249617 0x28e2587c57b0e9d)) (q (w 0x15ec2b74a398af6 0x15e411b85ac9623 0xf3427f8b138ade 0x11a258ac46315e6) (w 0x15ec2db4b1781e6 0x8b44ad4b198c56 0x188c49a85330a6a 0x1d343bd85b70b76))) (q (q (w 0x1a8e13e86a29637 0x2c761e3804f0959 0x2c7e195832306f9 0x13e4590c5df0bad) (w 0x2c9636b87329647 0x180a593c64f0e69 0x267a534c5d714d2 0xe4c25b4b2980ce)) (q (w 0x115c04189249657 0x2adc06a899e924b 0x12d40358b2d88ce 0xc7c597c41f0962) (w 0x2cce13e88269663 0x13ec41b4b359052 0x20e42808821121a 0x12c44858373079a)))) (q (q (q (w 0x28fc55c899e966f 0x63457f4b39895e 0xbe40ba4b3b81fa 0x256a59fc7db167b) (w 0x16da5a0c58b0b12 0x10544174b438afa 0x2d1e1508ac8968b 0x1854315862f0b3a)) (q (w 0xcca5a4c5ef14ca 0x18aa5a5c64f0dc2 0x2d362f788fb91f6 0x209a5a7c13d096d) (w 0x17bc3154b5189fa 0x2d561b984b096a7 0x11641e28b578816 0x1e2448f86fd0dda))) (q (q (w 0x2c4e1c98b1296b3 0x119a5adc53d0691 0x17845744b5d8816 0xaa42fc4ae98bbe) (w 0x2a5654a84a696bf 0x5e40bb80d101dd 0x2d86016846a81df 0x1e244e188e714d1)) (q (w 0x2d7c3184a6995ce 0x1b7419a4b5f8c56 0x158c115859296c7 0x2ba45344b658ad2) (w 0x154061864e94d3 0x2d9e1bd8567095a 0x3141be8b1d0c9d 0x15ec5b381c90bba)))))))) (q (q (q (q (q (q (q (w 0x1b5c36c872114d2 0xc8c19584bf097a 0x114c22a84f10652 0x261c51086ed128e) (w 0x2aa448f86fd1386 0x20d441d83e50f12 0x105441687f71056 0x2d9c36c4a69905e)) (q (w 0x129c191832b097e 0x261c510845308aa 0xdec3c48aa90dfa 0x165418f8839085e) (w 0x20ac41a857b0b42 0xbe43ed4b1d8fee 0x130c5b5c63116d3 0x20b420a8b1d16db))) (q (q (w 0xdec5394b1d9066 0x129c1df84f094e7 0x1bf44c3894708a6 0x2dbe3c48aa9123e) (w 0x20bc20a8a69163a 0x29a641e882d1066 0x234c58ec0190669 0xb725b8c3e5078e)) (q (w 0x6ec41482e1044e 0x20d42ef85e50c5e 0x127c2eb4b738fee 0xdec25181c916e6) (w 0x1b5c36e872116e2 0x14a429a85330d02 0x20ac41a85b70b76 0x196c1f284bd097e)))) (q (q (q (w 0x1bb43c489c30d06 0x2dce47b874d123e 0x15ec5bac2f90c61 0x112441e8b7316ef) (w 0x14725bcc4c30fb6 0x2543674b7b8396 0xf2c1f1805116fb 0x149c28d8321078a)) (q (w 0x12b420d85d10c06 0x159c27d883715c2 0x20ac41a857b0ac6 0x1564280837b0fee) (w 0x1bb45b685951072 0x247c47389871442 0x12fc41e87891552 0x20cc5bc883b097a))) (q (q (w 0x1e0a534ca69105a 0x7c429b4b7987ca 0x23f45bfc6030a6f 0x239c27d85d11703) (w 0x1d145b28b838f12 0x104434086d10e62 0x2aa4510837b14e6 0x2e1e13685ca970b)) (q (w 0x2e1441c8b898b2a 0xf8c1ef83e70f32 0x247c4a384f107ba 0x20ec41f882b106a) (w 0x20cc534883d16f2 0x158a534c83f105a 0x165441c837b09f6 0x10545b74b8b8af6))))) (q (q (q (q (w 0x29a6534883096df 0xf1c1e284fb1639 0x165441c837b0ac6 0x2db42bd8b731076) (w 0x2aa448f8a210dda 0x13a434086dd107a 0x11f44158835097e 0x2e3641e847908e6)) (q (w 0x2e3e00c864f0dc1 0xf1c5b8841b00aa 0x29cc2b384ab11a6 0x2aa4510898706f6) (w 0x2e461f2891f0dda 0x2dc420d804f171d 0x129c25588d3078e 0x740c44b7187ca))) (q (q (w 0x12941be80950792 0x1c840e485d70836 0x2e445b883750dae 0x20d42db85ff0a52) (w 0x11cc23e87f71056 0x270c341891908f2 0x1bb455489870f12 0xf9447b874d123e)) (q (w 0x2e460c88b6a971f 0xf9427a8b8f0af6 0x12aa5c9c91f128e 0x165441c837b15c2) (w 0xf9c57185ca972b 0x2e5e27a8ae387ba 0x2e4c41d8b951722 0x251c5548987105a)))) (q (q (q (w 0x20c44168b8d123e 0x5f427a4b93907a 0x1bb44a384ab078e 0xdec554891f130e) (w 0x251c5c884f4972b 0x80c09c4b99923e 0x20cc5c98a689737 0x19443a44a69907e)) (q (w 0x2e7623687829727 0x247c4a38ae309e1 0x2e861328ac8973f 0x295c5af4ba384d6) (w 0x2a0654084ac974b 0xf1c1e286dd1639 0x2e9e23e84e90d02 0x13c41f183df1709))) (q (q (w 0x2ea64bd8620970b 0x15ec5d5c5e10f0d 0x16f40f68604975b 0x14a40e44baf8a6a) (w 0xa3c14985d90c0a 0x1b5c3908baf0376 0x1884312858b0b12 0x25ec32b847d08f2)) (q (w 0x18dc5bc89c311ce 0xf942f087891552 0x2ec42be86209763 0x2aa44bd84c10bc2) (w 0x12741de8a689767 0x20ac3fb883d1766 0x102c2314bb5906a 0x72419e85d7176f)))))) (q (q (q (q (q (w 0x16f429485ff106e 0x1d1439088d1045e 0x20ac41a86d10dae 0x2eda5dcc46d069e) (w 0x2eee46984a70642 0x11b41f28bb906ea 0x2e5441e89b708f2 0x1e244e1870b0dda)) (q (w 0x20d441587f71766 0x2e3c1f2891f176a 0x20f431b865716f2 0x2ecc5c6883e971f) (w 0x20f441a882b0fee 0x2bb422a4b8d971e 0x15ec5b98bb9882a 0x2ed418d870116be))) (q (q (w 0x20fc5c68b8f123e 0x20ac3fb883d1766 0x79c0dd4b73906a 0x118c06b842a971b) (w 0x2ece19e8b8f88d2 0xc6418d839b09fe 0x11b441f8a690b2a 0x149c55d4bb5936e)) (q (w 0xb8457285c90616 0x178431086250af6 0x25ec3c488e7176a 0x2e5a55dc83d1552) (w 0x8c42c74b978b2a 0x17842c7c6210c4a 0x1b443a28b97107e 0x20d455d84f507be)))) (q (q (q (w 0x25ec41d83bd1056 0x20f423c847d1552 0x545814abb9072 0x1f6c0a08aff030a) (w 0x13d41f38799033a 0x2c0e3fb88350316 0x2e5e19e853f0a35 0x5341e580950c9d)) (q (w 0x1fdc41584630642 0x1c2c1bd84ab0dda 0x29cc20d840b123e 0x2aec5ca83df0db2) (w 0x11e424087bb1606 0x20d423689b708fa 0x19645b9849d1056 0x20f448f89470e16))) (q (q (w 0x20fc2ca8b9e9577 0x2e562938a2c9607 0x2c0c2f086030c42 0x2aa44bd878911ce) (w 0x247c4a384f107ba 0x7c42c281ba9607 0x180c31086250526 0x10442f08a6d0dae)) (q (w 0x2c0c41c8a73170a 0x2aec27883e307be 0x2aa44a388e712f6 0x20ac41a891f0f12) (w 0x2dcc41d883d0fee 0x2c0e18d8bb29577 0x7825c2c0f308cd 0x7242ec4b9f805e))))) (q (q (q (q (w 0x20e41bd8ba69767 0x20ac41a85951716 0x130441f84bd097e 0x2db441f4bb588e6) (w 0x1bb45108bb50982 0x2aec41e891f1552 0x29a25b6cb731076 0x2e2c2808837172e)) (q (w 0x20fc24e83bd0b2a 0x29a418d8b5e9717 0x2e2c41f83bd14d3 0x2d9c41c4b8b893a) (w 0x1fdc415857b0b2a 0xcac19186d914d2 0x20bc20a845508a6 0x1c043858a211716))) (q (q (w 0x20ac41a891f1552 0x12f425f849d077a 0x20ec55d84c1107e 0x146a534cb6d16e6) (w 0x2c741e24abb867a 0xd1c4944b1d878e 0x2d9e13685cc9253 0xcac22b80150795)) (q (w 0x2dce17c830a96db 0x2e2e229849f11a5 0x15ec2ca85671071 0x2ef62d08a7c976b) (w 0x1bf45dfcaed08ad 0xf125e0c3290f12 0x100a5e1c3a9074a 0xc742e385c91746)))) (q (q (q (w 0x180c2938b5f0636 0x18c431585df0552 0x543274ba3907a 0x2f161e483c500a6) (w 0x2f064db8bc1105d 0x2b242ef82f30c5d 0x173429385410c06 0x146a5e3c79904da)) (q (w 0xc7c229853f0642 0x2f1a5e4c42f0866 0x1e2447388370b46 0x2dfc5364bc787ba) (w 0x132434087310bc2 0xf7c1f38bc7107e 0x20f4415883507c6 0x239c5e085af136e))) (q (q (w 0x10645e24b7f8f12 0x1b44191845308ae 0x2f1e269870d0e1e 0x20ac41a85011792) (w 0x1e2437e88370fee 0x16842ca861d0dda 0x247c4a384f70322 0x10645938b829793)) (q (w 0x2c9c0bf8454964f 0x2db45da856300a2 0x2f2418a83a5078e 0x1fdc41585951072) (w 0x28843c486fd0b5e 0x13dc2bd86ed1552 0xc2a593c91f128e 0x188c15c82e115ca))))))) (q (q (q (q (q (q (w 0x2c9c41f85e114da 0x20f45bf84f70316 0x2f044db882f14d2 0x247c4a38aa912f6) (w 0x239c5c04b278af6 0x2dfe34087310f12 0x13dc22b817f0791 0x17845bf83e30646)) (q (w 0x20d45d1883f099a 0x20bc41e83bd1056 0x1bf45e085af136e 0x251c376878911ce) (w 0x20fa5c0cb27123e 0x2c9c5c084c91746 0x26dc1de878911ce 0x180c29b8606964f))) (q (q (w 0x1cc634087310a6f 0x17241ee8ae509ed 0x8b43114b818b8e 0xa340dd858b0b76) (w 0x1b5c39081c90bb2 0x29b45d786030a66 0x1e2447389c30bc2 0x18dc32b8aa912f6)) (q (w 0x16dc30f86029707 0x20d42ac8b82976b 0xbb25e0c7f71056 0x188c58d8293045a) (w 0xbb62dd85e114da 0x20d45e088390afa 0x25ec47b87f71056 0x20ec31b86571552)))) (q (q (q (w 0x14cc36886c50a52 0x134426684c9176a 0x1e24473882b106a 0x20ec1f286370cae) (w 0x16ec12b8b729637 0x2f1c5dac3ad16e7 0x20d415c81910fb6 0x62c1f287f71056)) (q (w 0x6445e34bc1907e 0x2f1e3fb882b106a 0x267a5e4c2fb1591 0xacc4134bcb82ae) (w 0xf1c0bf84550ba6 0x2f0447e8bc7074a 0x1e2437e86830d5a 0x13dc31b86570dda))) (q (q (w 0x20ec1f2891f128e 0x20bc4db8b271636 0x134a2e9ca69107a 0x146a386c6d10e1a) (w 0x149c58dc5d709f2 0x114c57386030642 0x239c2e984330872 0x2c9c3c486fd1386)) (q (w 0x174e41e882f136e 0x17642eb80cd0839 0xe344768b2c964f 0x2f0625884b50732) (w 0x2f1e2cb838d0add 0x267c1a38a410a45 0x12c425a839902ae 0x2d7c2208b2e979b))))) (q (q (q (q (w 0x27425e7c5951416 0x27465c08bcd0b2e 0x12dc2128159133d 0xbc40064b818962) (w 0x146c1a38b80979b 0xf141b989d10a02 0xd3c1f1852706aa 0x20d42f08b7f0c06)) (q (w 0x1bb43c488e71056 0x142c2d7891f128e 0x29a441885d3107a 0x13443ed84c9099a) (w 0xf9c5b3879893a3 0x14c1c24bd187ba 0x13ec5e9c3c9078a 0x1bc45e88b270a1a))) (q (q (w 0x14bc36889810dca 0x20d42f086030a4e 0x1e2447389c31056 0x1324266891f0dda) (w 0xf945bf883b17a3 0x1334415883507c6 0x20da5bfc5e10992 0x112441e89d117a2)) (q (w 0xbb24e8ca690ba6 0x2e0c368857d0d8a 0x274441d88ef0a66 0x13242f0860316fe) (w 0x20ac41a84d1099a 0x1124534883d0fee 0x1e2447388f70ba6 0x18dc32b8aa912f6)))) (q (q (q (w 0x13dc1e0818485db 0x12dc386813d0322 0x158c2f1837306ee 0x2e5c41b84fb0bae) (w 0x102c20f831f069e 0x168441c850114fa 0x20d45d1857b0b2a 0x174c41e83bd1056)) (q (w 0x239c4e186831232 0x251c5548a210f12 0x20c4176883f123e 0x2ed438643c194d2) (w 0xae429981910fb6 0x20ac41a88fd0c06 0x18dc32b878911ce 0x251c27b818b107e))) (q (q (w 0x6445b446c5923e 0x1b142ef88ef8c5e 0x251c1f284f7107e 0x15ec5b946c5923e) (w 0x277c5af87db0572 0x62c362842f0996 0xf0441d83e509ee 0x251c3c488e7107a)) (q (w 0x20fc31b8657123e 0x2a92176ca6905da 0x29821e0c7f9021e 0xe6418f899f067a) (w 0x24a45c046c5871a 0x20d441b8ba706e6 0x1eec23c84491056 0x267a3fcc46d0902)))))) (q (q (q (q (q (w 0x2f045308929884a 0x2e024e8c399071a 0xc8423489d1021e 0x1fe427d883917a6) (w 0x20d436886e509d2 0x1eec23e84791056 0x1334418846d0902 0x1bb459384d10fb6)) (q (w 0x1bc43c4891f1386 0x20d426685e11302 0x11e423e84491056 0x16845cb831e8ff3) (w 0x277e5e78b5f0a02 0xe145e980010669 0x1b445d386dd0dca 0x13a423c847d0d02))) (q (q (w 0xc845308b808003 0xe842678bc30fb6 0x2f0421286c50002 0x112441588350ab2) (w 0x20dc59784810f76 0x60a000c83108da 0x15845594aa581e6 0x2bfc5e282810bba)) (q (w 0x2a9423483211052 0x12c425b840b027a 0x20d436c8ba706e6 0x11b422487f71056) (w 0x13a4275847908fa 0x1e244e186831232 0x85a2b0c91f0dda 0x176c34681bb04ee)))) (q (q (q (w 0x1b743698051044e 0x159c20585ff0a6a 0x16dc2dd83c7163a 0xe841d683a514fa) (w 0x20ec00088390ac2 0x20d441b8b2f13be 0x11b422483bd0fee 0x1e244e184e908fa)) (q (w 0x247c3768aa91442 0x1fe441f86370cae 0x20c42e9883d05da 0xeb42c8400194d2) (w 0x14a42b0c5b70b7a 0x8d41cc821e8b23 0x1654318856f0ae2 0x20d42ac85911076))) (q (q (w 0x13fc41f883d1056 0xc84234468d8a16 0x17fc55285110da7 0x102c25b85d7027a) (w 0x16842b18a7d06e6 0x20f45978b5f0af6 0x2da641c84fb08da 0x2dce1d683a50ac5)) (q (w 0x1a0c48c8b691061 0x28843c489c30e52 0x16045c64b699552 0x2da441d85b70b7a) (w 0x2c9c2f285ff0a26 0x2dcc36b89810de2 0x4346883909f6 0x1ca44e18a210cae))))) (q (q (q (q (w 0x20fc3c48aa90c6e 0x1fdc41588350ff2 0x20c42e98449077a 0x13ac23c847d14d2) (w 0x641e82ed09d2 0xb84176c26d0615 0x17842e9c6250572 0x854414468d94da)) (q (w 0x20ac41a86d90c9e 0x14fc58d47f98fee 0x1fe421785e3063e 0xefc41b85670206) (w 0x115419083290656 0x20e453e840b08a6 0x2e8c2bd85950b42 0xf9c3cc868d107e))) (q (q (w 0x62c27883e307be 0x239c510897b128e 0x247c53786fd1386 0x20f41de87891552) (w 0x20ec4178a691062 0x23f2346c00116f2 0x62c554897b0ba6 0x2cba2e9ca6f0bc2)) (q (w 0x6543dd89df090e 0x2da65de8ba28ff3 0x2da42058b350bb9 0x20dc5c4883909f6) (w 0x1e2447389c30ff2 0xf9c3cc85d3107e 0x29bc4a384f107ba 0xef45bc883b123e)))) (q (q (q (w 0x20c43468001107a 0x9f436045d394d2 0x5643ed882905d6 0xe6441384bb027a) (w 0x11b456f8ab7133e 0x2514593468d8bc2 0x1d1c37881c90b1e 0x1b0636b89810e42)) (q (w 0xdc427a8401158d 0x7843af8047128e 0x13e453085230bae 0xc7c5cb833d0a7e) (w 0x107c36083a107be 0x20d42ac868d0816 0x11cc23e846d1056 0x12043dd883108f2))) (q (q (w 0x1b0628585e10b5e 0x2c9c2ad8ae31639 0x1a044c086dd0de2 0x1bb4310857b0b06) (w 0x2aa448f89c312f6 0x142c36088390f12 0x11cc23e882b106a 0x2742360c5e108f2)) (q (w 0x1094547899f067e 0xe3424087bb0d1a 0x15ec1de856f0732 0x2c9a346c5e10c42) (w 0x13ec2c187f9945e 0x25ec310868d1072 0x13fc3c48aa91386 0x20d42f086c1106e))))))))) (q (q (q (q (q (q (q (q (w 0x11cc23e88311056 0x29a44db800108f2 0x782346c83d0ba6 0x8d410f46c183e6) (w 0x277e59789de95c7 0x176459380cd1559 0x1342ff81d90bae 0x267c41385110a2e)) (q (w 0x2b7c2318ab70642 0x11cc23687f71056 0x161c2b14aad88f2 0x191436c864b06ee) (w 0x9fc0e8804d0c9e 0x11a40878827133e 0x14442898321065a 0x175c2ee85ff0bca))) (q (q (w 0x20d4556840b084a 0x11f423687f71056 0x12043dd883108f2 0x277c0e8c83709f6) (w 0x2aa439489c31442 0x11b45e788390f12 0x20c441e85d3136e 0x161e346883f14d2)) (q (w 0x16dc18f85271575 0x1a362b7857b0b36 0x17fc2db857b16bd 0x1b1434684f90bae) (w 0x2f042058425083e 0x26dc41e84810f76 0x234c1e086d28d8b 0x15ec2b783730732)))) (q (q (q (w 0x20dc27f85290b6e 0x15645d8883f0d8a 0x11b43fb882b106a 0x174c5348831136e) (w 0x1bb43c489c3107a 0x251c27a86370cae 0x20ec1f28001123e 0x2d5446946c58b0e)) (q (w 0x2a8a4efc4630642 0xd1c46983731702 0x18042ed4aa38642 0x3cc59a8827156a) (w 0x277c2058aa308d2 0x29a441889b708da 0x1bb43c489c30ba6 0xf9448f894709ea))) (q (q (w 0x20f400085871076 0x26dc362883903a2 0x1ca441e85d314d2 0x2aa451087891386) (w 0x7461cc84b68003 0x13dc0c58191167d 0x14941b0851c8b0f 0x180604886ce8ba7)) (q (w 0x60a362c34708d1 0xdac49e494b9296 0x4344cf4a6986ca 0x36c2144aa3821e) (w 0xe3456b8abb896e 0xb044134b1d863a 0x41c1be4b3f8f76 0x2da6194845296ab))))) (q (q (q (q (w 0x1164253814916a9 0x16242db4b558952 0x13e42eb43e187c2 0xc6c1ae8b8e96ff) (w 0xc6429f881c9707 0x2e8e0798b5c971b 0x12d45d3c40b0bb5 0x2ed61b984b69763)) (q (w 0x12da5dec5a116bd 0x10a400580db073a 0x4419439d94fa 0x4ec06780f08003) (w 0x2e8c25440cf8272 0x2f06244831e81e3 0x13d25e7c5df0c25 0x15245414bd19202))) (q (q (w 0xe3411a831f1592 0x15bc2b885ef0be2 0x2f562ca8a0b0c62 0xe945e986e31301) (w 0xf9457884710652 0x2c9429c4af1886e 0xd6c26484cd17a7 0x16ec27a84f703de)) (q (w 0x247c32b89470b6e 0x187c2b14bd78c6e 0x2f6e01981e097b3 0x12dc20583730eb1) (w 0x2f6c28d4759896a 0x11b427b4bdb8a3a 0x2f7e16787ba97bb 0x12242344be18c32)))) (q (q (q (w 0x11b430a4be3867a 0x296c1524be58572 0xcc4cf84250846 0xa925f3c51b0a3a) (w 0x2fa629e8ad1087a 0x2f9c2b585c71282 0x14f425a84b70732 0x2f9e5658bda9283)) (q (w 0x1214258838d063d 0x2f9c52d835f08b6 0xce28d851d0066 0x171c0fd8ba10805) (w 0x12c42b58a5b8b92 0x2fa418d831d0be6 0xcc56882a50c32 0x9b42e44ba18a7a))) (q (q (w 0xffc2e34beb8ad6 0x2f042144bed8b2e 0x2fac25880db0876 0x11b43b4879917da) (w 0x25045d08033027a 0x20cc00083bd0a7a 0x177413f88269283 0x19140e48ba18832)) (q (w 0x20bc19189810d42 0x64048842f165e 0xe3446983c7063e 0xf842bd856f06e6) (w 0x2f9c29385430b6e 0x15643fb882b106a 0x19125e0c3e50a16 0x24421789811742)))))) (q (q (q (q (q (w 0xf1c18f83230032 0xdcc1c6882f11a6 0x20ac41a84b108c6 0x2f7a5d0c3e50fee) (w 0x187c30a84f5032a 0x2e8420585d70bbe 0x150c28c85b707c2 0x1e244e180010a4e)) (q (w 0x251c31b86570dd6 0x2f7e27c83e5123e 0x112c5d084cd16f1 0x12c41b988d30642) (w 0x177c21e882f0bae 0xa94308831b165e 0x45e084f917be 0x1bac3c489c3107e))) (q (q (w 0x2bda5d0c6370cae 0x20bc18f8aed071a 0x1eec2468491091e 0x2e8423684f7032a) (w 0x44a0883b07ca 0x251c3c486fd1066 0x40c22c4941923e 0x179c2c74af78832)) (q (w 0x19143a389810992 0x24404a8af70c9a 0xf141e583e307be 0xe64596882f0652) (w 0x20d425884b506e6 0x163e2ac87f71056 0x20bc1948aed08b1 0xc7a5d0c40b106e)))) (q (q (q (w 0x2f7e1528bc18a92 0x20fc2c78ba1165e 0x13fc5e385af106e 0xf8c1ef86008b1f) (w 0x114c1e283cb081e 0x18061948b6d15ee 0x2db62448485063d 0xca43008b5708a5)) (q (w 0x163c2368b6d105e 0x1fdc4158835178e 0x13d22c7c4ff106e 0xf240bf84f715e2) (w 0x1bac2ac832916b2 0xf9448f89470c6e 0x176c13f864495e3 0x11ec30f88271302))) (q (q (w 0x102c1e084f709ea 0x274423184690f76 0xc8419683250122 0xdcc1cc88d3078e) (w 0x16dc1f0857b0ade 0x20d459782a50a4e 0xf9441f87f71056 0x1eec0ca84f687c3)) (q (w 0x20bc1f0848d08da 0x163c41d83e515e2 0x251c4a0883709fe 0x270c4bd86eb0cae) (w 0x2aa431b891f0dfa 0x441588350f12 0x87a1f0c8311066 0x15e42cf858f80d2))))) (q (q (q (q (w 0x150c28d459f8ade 0xcf421284629283 0xe341cc831f133e 0x132423784f096af) (w 0x146c1af834896b3 0x1244247831e9743 0x11bc0488b7c97d7 0xca457b86010796)) (q (w 0xa92300c3df07c6 0xb725bec31b0a92 0x7ec5644bed827e 0x17242f886190472) (w 0x1654505853d0c62 0x2c8e591861097df 0xc7c22585430066 0xef41b9838d078a))) (q (q (w 0x2aee55d84b08067 0x13dc2a1819517c1 0x2aec1c68033063e 0xbc2914033905e) (w 0xc7c36283470a86 0x2d1a5abc38d16ae 0x18bc30a8a651372 0x1a3427c85d70bbe)) (q (w 0xcc4ef840b16ae 0x2fbc41d83e51692 0x16744dc86308067 0x17c41688ac88d1b) (w 0x158429386110c32 0x10dc23a84710f76 0x20ac41a84f509ee 0x251c0194b478c3a)))) (q (q (q (w 0x247c4e186eb0cae 0xce00087890c6e 0x123c318859b063d 0x1eec17c8b578922) (w 0x13dc0c881950fb6 0x41f2891f128e 0x2a0c5644be188da 0x18c42e485f10472)) (q (w 0x2fc62ca8a0b0a7a 0xcc5f88be11075 0x2c8430840338002 0x11ec2b085270a1a) (w 0x102c1e084f709ea 0x274423184690f76 0xe641e28321064a 0x1564415883506e6))) (q (q (w 0x163c2bc450d87ca 0x1434346c4b70d1a 0x20ac41a8af1105e 0x1bac3c489c30c3a) (w 0x247c4a386370cae 0x44188bd51076 0x274616786188a1b 0x2f5441d8be10a19)) (q (w 0x4019883709fe 0xce1f088311066 0x27421f0c53d17cd 0x2bc63dd850d8a4e) (w 0x2f5c3a681950b6e 0x17f4415883511ee 0x24a42314bd58a16 0x2f4e0f78bd29253))))))) (q (q (q (q (q (q (w 0x2fce2db85bb06b6 0xf8441d83e517a9 0x12d25fac001107e 0x267c2128bf782ae) (w 0x2fd25fccb81071e 0x20fc1f0883b0afa 0x2fe43ed4bf58002 0x20fc53784d117f7)) (q (w 0x140429e851b068e 0x12343dd81950002 0xef429e8ba116da 0x14045fa846d0002) (w 0x20d45eb4bfd9072 0x142c41f85fd1056 0x2e825ebc3e50002 0x23dc3a685b70a4e))) (q (q (w 0xef40ca87bb091a 0x2f5c5ffc3e50002 0x2fd45fe883b0afa 0x2f5e41f88390a02) (w 0x184418e843d14f9 0x2443224bf5854a 0x2ff64d88aff0192 0xf040c8800517f5)) (q (w 0xe842f3898117fa 0xc7c07985d70bba 0x118c59784690816 0xca41968325105e) (w 0x2fd429385110642 0x1fdc415883516fa 0x13ec41f8001077a 0x20dc3c489c30e52)))) (q (q (q (w 0x2fd641c883317ae 0x85c2f482770bb1 0x1fdc41a86910ca2 0x13242f38620842f) (w 0x89c29682170db2 0x1d542b285b70b76 0xf942be837f06ee 0x20ac41a883b1042)) (q (w 0x23dc3bd874d09f6 0x2aa451087891386 0x2f6459342179072 0xdde56e8329077e) (w 0x1b5c4c087330de2 0x29bc1f183df0992 0x23dc38984fb09ee 0x28843c489c30e52))) (q (q (w 0xca45df46919552 0x6543dd848d105e 0x16bc5fa846d0d22 0x20dc48f8701042e) (w 0x20ac41a883f17ae 0x20cc41880010bfa 0xf1210bc0331072 0xca438086ed0c02)) (q (w 0x12e409e8b508c03 0x175c205860106e6 0x144429386110bbe 0x1fdc41588350652) (w 0x285c28846918cb2 0x11a420583210bae 0x4f457f80f308ce 0x4348882f0eb2))))) (q (q (q (q (w 0x1e244e18729123e 0x1a4627d8aa91442 0x1eec17c82cf0615 0x6440ca8ae50fb6) (w 0xf8441b86910316 0x113c5464a178002 0x2aec1b988d31052 0x15fc315870d0bde)) (q (w 0x20d429385b70af6 0xf94418861d1056 0x27444178471086e 0x11d43dd80011072) (w 0x19643a68833105e 0x13dc27a891f0dda 0x85c50b883b07ca 0x23dc38988310a02))) (q (q (w 0x2d4641980331072 0xbf43ed8bed1051 0xb842eb8ac90aba 0x18ac31885df0be2) (w 0x149c2a285b70af6 0x2d444ef840b17ce 0x247c37688f70e9a 0x2aa44a987891386)) (q (w 0x85c50b883b07ca 0x20c401988390a02 0x2b3a2aec0011066 0xb3c31886190af6) (w 0x6543ed87bb05f2 0x1d34000855d0322 0x285c41d83e511ee 0xcc41c8501042e)))) (q (q (q (w 0xc2a2aec8331062 0xbe416786311472 0x6440ca87db0f76 0x157441b86910316) (w 0x1d3450b883b07ca 0x20e4280883311ee 0x20c410b80010066 0x12d41c78b2c8abb)) (q (w 0x23542e346918962 0x2db424284b10b42 0x14f428d8ba108b6 0x2ffc5bb87da93bf) (w 0xf9423684f70322 0xef44ef883b1202 0x193434549df8002 0xdfc0f5801b03b6))) (q (q (w 0x145c57b877908ae 0x20d419486010a22 0x1c0427d87f71056 0x193c21986d883d7) (w 0x3d404885d707c6 0x177c27b8a6f01f2 0x18ac5c88aff030a 0x1c4c3fb882b106a)) (q (w 0x270c48f865911ee 0x1684550437f8f12 0x1eec09e837f032a 0x2db424687590742) (w 0x270c51081eb105e 0x1e2455487130e52 0x20dc27d88f7123e 0x85c2ae846d13be)))))) (q (q (q (q (q (w 0x140441988310002 0x2a62019c0331072 0xd9c15241eb871a 0x13fc2bb42178636) (w 0x1e244e185d686ff 0xcac0a4837c8abb 0x1c043858b550952 0x1fdc41a891f14ea)) (q (w 0x2dbc2378471082a 0x20cc019883f0982 0xc745848a5a8aef 0xa9430c85df0be6) (w 0x180641f853d15a2 0x177c5498aef0bb1 0x20a430a814f04fa 0x15ec3dd8827059e))) (q (q (w 0xf9427a8bd5032a 0xef458186011076 0x1c2c47b877b0e26 0x20bc3c489c3123e) (w 0x20cc41f84c10aee 0x18060008033093a 0x2b0c2058ae10951 0x20fc26083bd16fa)) (q (w 0xcc48f870b0002 0x16dc1b98b1093bf 0x18640a785271526 0x6543dd82cf1052) (w 0x277c41d83e509ea 0x1d34385860109fe 0x20bc47b891f0e26 0x20cc41f84c10aee)))) (q (q (q (w 0x60a2bbc0010066 0x2f1422c40f181e2 0xdf441d832b07ca 0x17742ef80c915a2) (w 0x1fdc28581c90bae 0x1b5c39086d9082a 0xdd6415883506ea 0x17ea1bec5270a29)) (q (w 0x2b2c56446018552 0x285e17e863093bf 0x7245904a398b3a 0x1b5c29387210c22) (w 0x13ac5c583230ac2 0x130c3ed8a39168e 0x20ac41a84bf097a 0x1054285861d0ab2))) (q (q (w 0x15865f7883b07ca 0x129c238846f06e9 0x270c2b08b6f0952 0x1d3437687010e16) (w 0x23dc48f87890e26 0x15640198001082a 0x21bac5771066 0x29945e4456197de)) (q (w 0x2c2c30c4aa18c5e 0x17c45648545159f 0x130c3ed8a391542 0x149c2f7861095df) (w 0x15ec2cd85b7063e 0x1d3424e8b031732 0xdd44178aef11ee 0x20ec1f280010066))))) (q (q (q (q (w 0xdd641985770ac2 0x152c2e481fb0c31 0xb3430c41fb8b2a 0x15ec2db85270ac3) (w 0x4e2577c1fb1076 0x2bbc5ba4af78082 0x2b240fd883b07ca 0x1f6c51c8aa10be2)) (q (w 0x15dc00088330986 0x2a8601988f70e9a 0x8cc577c5f11591 0x15c41d785cb1416) (w 0x16540fd856f0736 0x16dc2938ace83f7 0x2e62584c57b0b3a 0x28e43ed4b1187ca))) (q (q (w 0xf945848b109473 0x127427f81fb1076 0x23dc3a68aa1077a 0x20cc2bb83750066) (w 0x13fc2b741fb8002 0x15f42e8874e86eb 0xdec41d882107ca 0x20e401984c114e6)) (q (w 0x1542c186ce8aef 0x15a42b1832d064a 0x14f441b84fb0a22 0x1ca45108a930aee) (w 0x2aa4208841b0e16 0x20d4539891f0f12 0xdec00087f71056 0x149c01984c11072)))) (q (q (q (w 0x15f452d883a8aef 0x177c2f986210af6 0x184430c831b063a 0xef447b877b054a) (w 0xcc26088390002 0x7ec419883f0aee 0xbec17e8ac88aef 0x130c3ed86310b07)) (q (w 0x10541a98b708ba3 0x15ec2e88a7316f2 0x20ec1f288d30b6e 0x20ac285853d0a8a) (w 0x20cc1bd80010fee 0x23dc3a685270aee 0x20e448f870b0dda 0x193a3a7c03303f6))) (q (q (w 0x20a454082150836 0x20d425f84bd0db2 0x296e2b487f71056 0x20bc52d8bb714e5) (w 0xc84194832d064a 0x1d3c41b84fb0a22 0x1c2c39489c31442 0xdec48f87891552)) (q (w 0x20cc01981fb1072 0x168c4ef474f8a4e 0x16dc1aa8bd293bf 0x20ec1f288d30b76) (w 0x20ac41a857b13be 0x2c124efc50b0bfa 0x2a862e3851b07ba 0xc842e881f50a41)))))))) (q (q (q (q (q (q (q (w 0x277c550883b11a6 0x12fc30886190be2 0x2ccc2ec41f5897a 0x148641486110bbe) (w 0x270c0fa883709f6 0x247c3c4874d0dda 0x20e41bd850111ee 0x15dc419803303f6)) (q (w 0x18c20fac74f0002 0x2a8441d45a78b4e 0xc7c1d089df1776 0x1054208882f1606) (w 0x29cc3a686ed0e16 0x140424e88f7123e 0xcc0fd883906f6 0x17c42f781f51066))) (q (q (w 0x15dc000874f0c22 0x176416b88288aef 0x12ac2b486110bbe 0x2aa438589c31442) (w 0x20dc27d891f0f12 0x43a781f50aee 0xcc0fd883906f6 0x7ee2088b0083eb)) (q (w 0x66c3cc83ff16cd 0x2db424687bb0ee2 0x2dbc41d882f0a7a 0x7d4236800116f2) (w 0x18ba0cdc0330982 0xb5e26187db0b06 0x18ca2bbc4c31471 0x15ec3ed85d18b06)))) (q (q (q (w 0xf945bc85b70986 0x151447b883b0e9a 0xcc293860b0a7a 0x66c41f81f508da) (w 0x2f840fa474f8002 0x277c5f8883a93bf 0x66e0cd883f0002 0xf741f2893d1075)) (q (w 0x20ec1ee85cc927b 0xc840f988d3078a 0x1bb428d851d17b6 0x1d3c0cd8501123e) (w 0xdec0cd88388e9f 0x66e41980330e9e 0x1e643a7c597170d 0x20bc1ee83e716da))) (q (q (w 0x2de45b784f11076 0x7d423680010982 0xcc47b87131066 0x277e0ca84f291a7) (w 0x12342cd87bb15d6 0x1c4c419846d16da 0x20fc305803311ee 0x28e600081f511a6)) (q (w 0x277a550c41516d1 0x1444196832514b6 0x28e441c837b09f6 0x23dc38988330a4e) (w 0x1e244e187290e16 0x12343dd8aa91442 0x247c3808aa1105e 0xcc236819b106e))))) (q (q (q (q (w 0x2daa51cc1f50002 0x166c49e84f70332 0x1c4c41988d3107e 0x12343dd8b6d11ee) (w 0x247c3808aa1105e 0xcc236819b106e 0x234e51c81f50002 0x23dc38989df1065)) (q (w 0x20bc24687bb127b 0x20dc48f87011542 0x7d4019846d0336 0xc9452d40018002) (w 0x7d627d837b065a 0x145c1f1801714b5 0x40fa83c50796 0x234c41c837b09f6))) (q (q (w 0x1c2c39489c31442 0x247c3c48aa90dda 0xcc419819b106e 0x2b941ee85ca8003) (w 0x2b22019c4f309e2 0x60a0cdc2a105ee 0xec425841f581f6 0xf1603c80b4864b)) (q (w 0x66c469c5a30c59 0xdcc3c5419b9616 0x28e60ca8a6e8f17 0x2bae589831d1575) (w 0x2b141e9853d0a32 0x165c18f4b018726 0x12ec09e8184960b 0x1be425dc4530816)))) (q (q (q (w 0x13cc38e87131232 0xd0428d4b118106 0x28c602c8a309643 0x2cce1e9835f1589) (w 0x24f25a8c43b1215 0x24f624687bb08da 0x114c25383dd0f15 0x1c4c380870b09e2)) (q (w 0x441688f7123e 0x2da64178b55882a 0x24f62368833127a 0x24445b5c0830309) (w 0x116c279871d1232 0x1eec258813d032a 0x1234242838712be 0x11b4000882d16da))) (q (q (w 0x2dc61c38aba96df 0x2dde248848f063e 0x2ddc3dd846d1471 0x20b449e883116de) (w 0xcca49ec8330002 0x193c54b86e1062a 0x12a400e80570186 0x1c1c22a8453094e)) (q (w 0xc5627887130df2 0xf5c19080830975 0x20c49544bb87a6 0x53c5494a3987ae) (w 0x1c1c51c837316df 0x13cc38e87131232 0x87a51cc001105a 0x15bc0328b87846e)))))) (q (q (q (q (q (w 0xf5c4ae84ff0af2 0x29d41e08b5c9717 0x2d765c58373072e 0x20dc5ccc4fb0a21) (w 0xf4c4ae8bbb8642 0x2bcc5dd84629793 0xdcc53a8bbb8816 0x28e44144bd39792)) (q (w 0x2f5e57080f09473 0x20b45e9883916ba 0x1c2c32c85270002 0x2f4e3c48729123e) (w 0x2b245ecc5f30c29 0x11a25f0c2631616 0x20fa487c343121e 0x17542884bd397a6))) (q (q (w 0x209c2d98a75156a 0x15bc5ae877f06e6 0x171c41d857d1072 0x13fc41b86190572) (w 0xc84000882d15e6 0x10f423380f308c6 0x15ec3c48729054a 0x177c47b877b0c42)) (q (w 0x175641f8bd30c22 0xc7c5aec5ef14a5 0x13fc2b7859b0b2a 0x2f4e1e9895d066e) (w 0x118c19b8b49063d 0xdcc1c484a70816 0x2eec2534bed97a6 0x17625ddcbc906e6)))) (q (q (q (w 0x177c41b84fb166a 0x2eec29386111642 0x20b45f688390a02 0x247c38585d50002) (w 0x17563c489c30e52 0x209a59ac31b16b9 0x2641ed41d983b2 0x29d4551837316bb)) (q (w 0x102c5c78469137a 0x20cc57983410a7a 0x10f418f4a75893a 0xfdc58a8a5317db) (w 0x20b40cb879907fa 0x23dc38984f50002 0x29d44e84b1587ba 0x6543dd8b83162a))) (q (q (w 0xf7447b871309ea 0x20cc49e849d0baa 0x2c5641f8001105a 0x10bc36687050905) (w 0xc841a98b8f0662 0x120e2898511003e 0x149c53a883709f6 0x112424e85fd105a)) (q (w 0x1ca458a88390f76 0x20fc4e884f10f12 0x1c4c27a81950f76 0x447b85d507ba) (w 0x2e3a382c833127a 0x2a6253ac3411692 0x2e0c5c7831f079a 0x1854532819a9533))))) (q (q (q (q (w 0x13fc54c85ef166a 0x2e7c292419b94ea 0xd04590854508d2 0x14342248482962b) (w 0x140458a883709f6 0x1eec2fe819b1072 0x13d4382882d032a 0x1e24389872909e2)) (q (w 0x12742ea83dd11ee 0x66e419893d0002 0x120e04d8099133d 0xf6c2b9802911c5) (w 0x11a420584a706e6 0xf342b745d588c6 0x1c4c38387058baa 0xf74000882d09ea))) (q (q (w 0x1c542bd8ba891c7 0x238e1ee84f511c6 0x2e0e4c086e30705 0xf4c190817b08b1) (w 0x2fc616786149753 0x2fee3108bf58bbe 0x149c5914bfd907e 0x2c2658485b70ade)) (q (w 0x20ec5f7859506e9 0xe9c1d18bfd1612 0x20ac41a85591706 0xdd602b8373082a) (w 0xf5c5d48083132d 0x441687f71056 0x14f45a1883a9613 0x1442591cbe70a4e)))) (q (q (q (w 0x18443228527065e 0x175c2ee85df0192 0xa442f64b4389f6 0xc7a5d4c5d70bba) (w 0x2b441fc8bef8bde 0x156c5f9883b07ea 0x20dc591883f1752 0x1d8c58483dd1686)) (q (w 0xde44c086d9062e 0x20d41ba88390a02 0x441687f71056 0x1d3423784710bfa) (w 0x1c0432c88f70ef6 0x1eec3c489c30e52 0x15c1b98b5508ea 0x247c38584a70952))) (q (q (w 0x2fd42eb4375882a 0x156e23a89de86f3 0x20ba4efc59d0c59 0x24f4419819b06ea) (w 0x65c47a84f48337 0xf7404184830f32 0x20b41c983d307b6 0x2c521bac0f30002)) (q (w 0x109423483750a02 0x20b44178af30682 0x2d2455d48f58002 0x2c5621e890a9613) (w 0x2c245808611054a 0x2c061c983d30672 0x1844241851907b5 0x10f421189bd1626))))))) (q (q (w 0x242c55d8be9063a 0x20b41c98b011612 0x20c447a84490002 0x2c06419893d0336) (w 0x14f441d857d17f5 0x11d4584c7bb17ce 0x2c8e41c88f70ef6 0x2c8c53781951611)) (w 0x2c2641c88f70ef6 0x2aec25884230905 0xb2387ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,70375053058094),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(25,7140004938915669703168771859611694),(34,954875282531164297),(37,109412682498185),(103,534854176828936409132123234440),(119,64080005226082965445083276),(120,7018421889855875986733610400219162),(174,14631010459),(175,3383607),(205,9187055061142881394734),(210,80273610948643),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(228,194620672491619),(232,129207314366603),(236,56627936157703),(237,10846928735012546469894),(238,10847144907794660253702),(239,10847144912192706764806),(240,11275657350),(241,15436406918),(245,1139539913509396685),(250,10551960978765553811481),(253,247615513981987629636415406086),(267,1135044009792250057),(268,10994736874783114616842),(269,10994736881380184383498),(271,11544125578),(272,15704883371),(273,15704875146),(321,11289668611578937106450),(322,1474739),(323,12081062034),(324,1466514),(332,127243722429311588778786836),(338,1135044010866049236),(363,76473560858391335515414574),(374,1085470876638642321),(394,95790654889935421182952050439040678976202338063630370),(395,14794739153262386675778),(402,130306826453197),(408,12027664488512367419398),(409,12027736546106405347334),(410,12027736550504451858438),(420,8560329705974331457736),(438,134704738697353),(442,39050514714155001376099001563280539694),(443,1247046469598402444111371694853481335094474440399318722874562088394824),(444,13651712129609807708242),(446,1612416766616059942),(447,1062978720112394410),(448,12175256455500821782538),(449,12175328513094859710474),(450,12175328519691929477130),(461,8707921672962785788108),(462,8634062632476437233868),(480,7932780071111652392993),(482,53199119357155448965939336),(496,1121528813870399704),(518,2028466291749516060052333485178886),(523,132505111232617),(526,12470404365078758055954),(562,7933045819780329840787),(577,932325396946477102),(605,56830298131232406931857347187189669920),(611,1135026963334561885),(638,1288077325875019802),(639,1884387),(640,1917155),(646,136903694426217),(656,13651712138410128588846),(667,7627077366491404415415201427030088),(668,13282196222757367775272),(669,13282196226605859799080),(685,106390194929471084095528985),(686,576524530555273298),(688,136904768684201),(699,76473228839516006880337966),(705,1139514620849135662),(707,58491163645496289358411018971757805614),(711,11544125595),(712,33615965075103633936962293803352315611877976113218),(713,13429788193594314162220),(719,1058470171004977307),(723,139101979771053),(744,9335151509359759171630),(745,127008761258150),(746,3858350184950827905002602102795130091934023771),(758,13724936103172250435636),(768,138554908508349),(795,28455207006),(802,14351864145614343323654),(803,8486466158039661658246),(804,14499438098204019736582),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,229255959691314),(810,3449143),(811,3481969),(812,3514655),(813,3547451),(814,227056936566866),(816,3481873),(817,3514641),(818,3547409),(822,3416349),(823,3383583),(827,576512431497625614),(828,19261292638),(829,14499591230488700059682),(830,14647165183078376472610),(831,14794739135668052885538),(832,14499591248083033849922),(833,28992077918),(834,188574029463602),(835,3186983),(838,1139539913509396682),(840,8080646800015890161710),(843,20335034462),(845,11179303431549678649392),(848,3187043),(849,1544767111539646486),(851,1400645325454360590),(854,3547447),(859,3383611),(860,2580783),(864,11879637126),(866,1040450275608019079),(869,80273610948675),(870,3187015),(871,2028448957264014187361744988487686),(872,14647165200672710262850),(873,118761685434439),(874,3318099),(875,14942313105852063088706),(876,15052993570294320398402),(877,80273610948709),(879,1035908187906162790),(881,3187019),(884,2892111),(885,3481935),(886,3514703),(888,3187027),(890,1080944184179867760),(892,3383639),(893,120410416038027),(894,3449175),(896,3514711),(898,3858350184950827905002602176622638783418564699),(899,3383643),(900,2842911),(901,3514715),(902,2515266406971510306941989988876316),(904,702641815480746012),(908,3023201),(909,4722789854223926706202),(911,1116972981198831736),(914,316946806196426614562297086022),(916,3449191),(917,594280736814521845436060844078),(920,4192714342002547144192284552566689011404963906),(923,3383659),(924,2973999),(926,3481963),(933,1053922586415644778),(935,1085496716772876433),(936,15680308985534809243696),(937,129757607059595),(938,111225898279994892151955529),(940,111838994896593676959309922),(941,3039535),(942,3039595),(948,4722803380417313587217),(950,316950433453554850310979813432),(951,113945981302062516168949792),(952,563003285842886688),(955,436896997308579865),(956,576509136654090295),(958,25569525854),(959,563003285842821152),(961,4722803383716721393744),(962,3383667),(963,4722929496601989464156),(964,28186771550),(965,114363101438023),(966,23019389022),(967,5111781311226231937892173995409608),(971,810746350761476242),(988,684627416971264024),(1004,20106703344301110340738612848971055138),(1020,61479147812184012576028156833982644290),(1022,80273610948662),(1024,80273610948666),(1025,38690238422652149052342320),(1027,927821796849270862),(1029,963869287847886934),(1031,981864992377716826),(1033,80273610948703),(1034,76473708761179823231574216),(1035,1053962173263995023),(1037,8634058125577939419334),(1038,9298244509318241714380),(1040,594281945740359474463745065006),(1042,1135006073687965820),(1127,79172421287985),(1128,13429788191944845393964),(1129,1139544862318100653),(1130,119311240405195),(1131,113813011112078),(1132,1360113478899417105),(1133,64680778291616898558902286),(1134,2941231),(1135,1117019159009239136),(1136,1288079525166710806),(1137,1440714941424064078871336274324747511282975903846532235296),(1138,932357836364718222),(1139,3449209),(1140,6443196443),(1141,1117012018828288152),(1142,119311441690777),(1143,1139544852653260833),(1144,126458467762203),(1145,38689205292379183065022486),(1146,41376907147706974004058060664244715566),(1147,27717009502),(1148,316949223900419807795522879510),(1149,1139544862251368652),(1150,4722911482202540408888),(1151,15089828501748160061450),(1152,23690477662),(1153,4722803383716452892704),(1154,3481959),(1155,1914086473058533414),(1156,38690090862213657397018712),(1157,129207314825423),(1158,9150666051479267770566),(1159,972895730972352647),(1160,977397681265098894),(1161,1085484072456282312),(1162,24764219486),(1163,116562259992721),(1164,3547423),(1165,1950110317845626894),(1166,11142297321521979711530),(1167,28723642462),(1168,2482463),(1169,113813010628679),(1170,846813858651195502013163159567),(1171,932355637073027214),(1172,66196658585723570639388718),(1173,10551960998558575099918),(1174,1785951),(1175,11142315338119512449038),(1176,7637848342013284106256),(1177,8043712770668483002454),(1178,14020088512500382261301),(1179,118211527385238),(1180,1364642366287462414),(1181,1288082823433101326),(1182,9187455900201549266990),(1183,1139498677192310924),(1184,1121523315976511686),(1185,1121523864993988761),(1186,3121523),(1187,3514721),(1188,22482518110),(1189,316941969976585266137389023254),(1190,707150362641645626),(1191,2892123),(1192,2842939),(1193,3416379),(1194,2580767),(1195,1134987379708313724),(1196,80273610948704),(1197,2028448957264014187371642338213922),(1198,1040449725382910154),(1199,120410416455834),(1200,3481903),(1201,1396217593001721878),(1202,2810143),(1203,28413003779752411122581526),(1204,2547999),(1205,16616688732438838669006218255830958086),(1206,117658147283078),(1207,9187577559523492823249),(1208,4722789847626051534862),(1209,3547439),(1210,1396148323769171990),(1211,136353803870262),(1212,2892119),(1213,3416445),(1214,1121530462063755417),(1215,11548112178695171801122),(1216,14315123807345938333762),(1217,18136064257745605194104854),(1218,1414163272303042586),(1219,3416411),(1220,968388282987126926),(1221,16644055165),(1222,16644964481),(1223,1139543210836205744),(1224,16644055094),(1225,936862535235272838),(1226,28413003779752411122548750),(1227,8296213658008971232580548394336266),(1228,14631485535),(1229,120410617798795),(1230,13208413754460270542886),(1231,80273610948654),(1232,1753183),(1233,15435874399),(1234,128649773473887),(1235,136354877939814),(1236,28411527860064937077555214),(1237,118211795427475),(1238,9150670557827942449320),(1239,126454307012635),(1240,576512431497592846),(1241,132505715417264),(1242,8523328116587884527662),(1243,1117010361842343982),(1244,129206173802669),(1245,1135039063399211180),(1246,131955691233424),(1247,1040445877024571527),(1248,94905289007684416478355482),(1249,3449203),(1250,6494024117452704669832),(1251,132506721845357),(1252,968388282986643591),(1253,8080646800016091431062),(1254,14020102025499160313916),(1255,1035947767102824487),(1256,136904768684185),(1257,4280086008654115258390),(1258,15200693644016407478328),(1259,113812742193233),(1260,6383294111765882896523),(1261,2028404384168011861222355525255174),(1262,2170465435547780508135207559380998),(1263,1139544861915447469),(1264,3416435),(1265,11142315338119445266446),(1266,977373487780929670),(1267,2941243),(1268,936862532081139847),(1269,1666400589724663858),(1270,32342381569822541354450958),(1271,1396148323836420118),(1272,136347495784491),(1273,11544125583),(1274,1085484072456282316),(1275,32342381668916027344674842),(1276,1058466322848465038),(1277,8892393606303452627088),(1278,129207784038539),(1279,113643491664804369251631160),(1280,1139543212648317098),(1281,1687647),(1282,15772246111),(1283,16980476021),(1284,16980541501),(1285,139104597450987),(1286,10201325592),(1287,778294),(1288,1666385743700254775),(1289,136355885293748),(1290,12507342870528068485154),(1291,139104060022941),(1292,778286),(1293,16980082805),(1294,15704342623),(1295,16980476085),(1296,3416427),(1297,2974007),(1298,134704537428114),(1299,16980082797),(1300,1950091627960090666),(1301,1044962122311188519),(1302,132506722107501),(1303,12507342888122402275394),(1304,2028463814962558657141726528421931),(1305,1135020363916157006),(1306,1058466323049865370),(1307,139104932765884),(1308,34562524348351409850186239354520059936),(1309,111225898334040836727767088),(1310,1040449725315760270),(1311,114363102093451),(1312,118211594215559),(1313,968388282987135177),(1314,986404880519880904),(1315,7933050326129072193686),(1316,9150670557827942711496),(1317,134704738697416),(1318,968389382498336903),(1319,8080646800015419990166),(1320,119311240364231),(1321,9187577558973267247304),(1322,136905573728361),(1323,139104060383445),(1324,120411087610058),(1325,33801262269126640257187616343355269817883968258054),(1326,106389641527148872540094481),(1327,932353984919879819),(1328,968386083359498375),(1329,1058466322915647686),(1330,136905573990569),(1331,9664118799),(1332,1139543212648243401),(1333,316941969976567251738879541262),(1334,4722929499349828960312),(1335,4722803383716721393696),(1336,4722789871818260496410),(1337,38689574254288856049926223),(1338,5132066194896352016660552618729518),(1339,127007620407462),(1340,1292566082363932698),(1341,139104597024941),(1342,1053962723422486732),(1343,28411823044005510519111694),(1344,61484137894015730593637613848876367931),(1345,132506990739625),(1346,13356005721448725102666),(1347,1121528813870252208),(1348,316941969755201819257287737366),(1349,846764701413113883),(1350,10551960980964577091606),(1351,64987548258139110620332170),(1352,1040449725517127830),(1353,12765709902292852490266),(1354,35062464754051641753878602),(1355,262466865186225991416331452422),(1356,5132031529854689307526274139955407),(1357,1292563883072307222),(1358,111225898279994892219064399),(1359,871548476862227118711013711904),(1360,103366958029718377263194191),(1361,968358042658750510),(1362,1288112512864354330),(1363,1396163716999209010),(1364,27918336094),(1365,38690238350587407785787421),(1366,503677390357038337086522379256893696319534),(1367,55616491349509745386070151),(1368,15200693646216236204092),(1369,4722789853673566847002),(1370,4722789852024635015190),(1371,118761685926023),(1372,114363102478471),(1373,120410886275274),(1374,932356186828890247),(1375,968389382498762887),(1376,1950088878576943126),(1377,8486475169637500305608),(1378,8486466158589753508040),(1379,79171347136545),(1380,98967590600750),(1381,1121523315976634537),(1382,1080932637361397806),(1383,1121523865060999214),(1384,1121530463808970968),(1385,1414180314733232170),(1386,71032878368518053767520456),(1387,129207314825421),(1388,12765570287955624935483),(1389,132506990280809),(1390,7302553858654636807934968194465862),(1391,64987511098892948339367982),(1392,6107283483),(1393,12684976266),(1394,1085464823485284385),(1395,594280736814521855331665641518),(1396,129750493208622),(1397,623994324019996184869802205386),(1398,5838848023),(1399,9335174032305966874670),(1400,1121515061517860888),(1401,1040450275608510671),(1402,1121528814205984976),(1403,65288783422205408773849233),(1404,12175256455500821782571),(1405,986402681496641678),(1406,14698102867),(1407,576512431497625622),(1408,75264303281127198590468142),(1409,1040451375187288265),(1410,1085497818096500936),(1411,4722929496601049923644),(1412,2776761319898543317211656960825384251402412078),(1413,136901614207022),(1414,114852675792873177769017395),(1415,586822268859706416549325406288),(1416,298120919330337178411872433133497092718624),(1417,76171182131347190535807180),(1418,1103511116020621519),(1419,118761685827607),(1420,111230510555995866512818256),(1421,13651635576665499664466),(1422,129207314858189),(1423,2028466291749552967052931537059858),(1424,1044962122311327951),(1425,66196584767227030506971182),(1426,13318999627365622546498),(1427,111838108835818465202454612),(1428,914310998302703662),(1429,129207314800794),(1430,7969961829221534875694),(1431,986407080080089134),(1432,8080646800015487467566),(1433,8486479672687237652682),(1434,9335174029561080512725),(1435,337599989267812204422082335045220880334894),(1436,66196474086762585095553070),(1437,4722789869065320218649),(1438,1139498677192310932),(1439,83571004350510),(1440,20771479616325677961960456857401491490),(1442,117653851758638),(1443,2256096856938446101255682639565878071957602832348824846368),(1444,9335174026811361894446),(1445,2068998919981883390543564107759622),(1446,9335174029561348923596),(1447,14698496027),(1448,1058466323519676623),(1449,139104932954325),(1450,316941969976585272188461572142),(1451,9335174026811428798617),(1452,871548477895258300936702566480),(1453,75264524642109967228846280),(1454,932356186828841099),(1455,139104865845460),(1456,968389378673074311),(1457,14462706768234112671750),(1458,901329760961728956335557017674),(1459,132506722107537),(1460,529877026019462165038684110894),(1461,1288108114817843226),(1462,136903762043084),(1463,12765709902292852490299),(1464,986405980367085773),(1465,1630361895557636173),(1466,16980476061),(1467,9187464956337125449881),(1468,38689795628729639025442895),(1469,127558852821031),(1470,1135044011470029001),(1471,203424885801042),(1472,8080642289265879859246),(1473,2150183031385254387290908018622474),(1474,118761685925911),(1475,15906201738),(1476,1139543212648169617),(1477,1058464123892392138),(1478,9298244509318174605513),(1479,981903480452710598),(1480,1139540454606749729),(1481,13466573562360965169186),(1482,132505110683753),(1483,1085494518957662409),(1484,1612347497450889286),(1485,70427898814747242860322966),(1486,8006463442074871758928),(1487,11275657367),(1488,8560329705974532849870),(1489,118761684885527),(1490,139104865845465),(1491,203423812059186),(1492,112443752373287389384835154),(1493,4722929499350768533596),(1494,8744333220418228568156),(1495,931042135440921994812029796393),(1496,1666452268986040370),(1497,13652184952591946137650),(1498,14698102859),(1499,118761685827667),(1500,12617996334815991488558),(1501,3992304377226317240471462760759590799509512238),(1502,1139547061341552845),(1503,12617996333166656798766),(1504,1121528814004502732),(1505,12322848430735546228806),(1506,67963555842068352477073370509482319890),(1507,1085496717980950733),(1508,886430055565914453989808472110),(1509,8080381054647694049326),(1510,851274898848587915),(1511,136904768422005),(1512,4722803383716721328160),(1513,626472924181616040139543929034),(1514,338959623292950423877270388913799634223150),(1515,7018421889855875986733610400333856),(1516,1121515068766748853),(1517,127558852821160),(1518,106393478589529442245804064),(1519,9298280541962477666508),(1520,75264524574548823509368878),(1521,1121523315238314134),(1522,136905572950073),(1523,1121523866068074712),(1525,136903761952921),(1526,134704336044232),(1527,1139547611365736648),(1528,136905573990553),(1531,120410617389203),(1532,8080642290915147300910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2202714,get4 s2202714 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2202714 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc25a1cb4d063d 0x14f45a18b4d863a 0x2dc62808be70a86 0x14045b88b09107d) (w 0x20b447a84491602 0x20c449e88330002 0x27cc1eb48f58336 0xed410b8b309603)) (q (w 0x15e411b8b010d1a 0x2b32580c3930ade 0x177c18e8621103a 0x20fc41c8611054a) (w 0xe5419089288c43 0x243c27d8bc90a22 0xcdc348831e9253 0x17bc2eb840b08c6))) (q (q (w 0x149c30886210bbe 0x1a4641c84fb1252 0x209c026827f0c9d 0x102c1e086e10bba) (w 0x7c23184690662 0x1444289832106a6 0x2b3641787f71056 0x13c456685270a41)) (q (w 0xf04537452189ea 0x14841ee86909613 0x1c4c3bd87291386 0x20e427d88f70f12) (w 0x4416882f1602 0xc6c55d45219062 0x25ba348c393158a 0x85c4dd831f162a)))) (q (q (q (w 0x8dc348868d076a 0x13fc1c9856f0af2 0xc7c5f085ca846f 0x158c5be854b0af6) (w 0xf4c1b983871042 0x188429385110642 0x13ec000882d107e 0x1e2439488f70ef6)) (q (w 0x188641c8aa91442 0x622348cb53063d 0x114436c864f00aa 0x177c2eb840f0832) (w 0x152441d857f17e2 0x158c2b4857b0d22 0xf641b983870106 0xc84197832707a6))) (q (q (w 0x20ac41a85270a22 0x13ec000882d0fee 0x270c394891f0cb2 0x1eec5548a210f12) (w 0x274447b87130ab6 0x1c4c310855b0f76 0x112411b883911ee 0x20c441b84ff0a42)) (q (w 0x14422adc001105a 0x1eec1bc844b0a1a 0xf7427a84f1032a 0x1c4c39489c30ab6) (w 0x20e427d88f70f12 0x13fc2908449046e 0x66c41888f5106e 0x24f44198001105a))))) (q (q (q (q (w 0x243c59483d88337 0x109411bc34112ba 0xe4c575437995e6 0x148609e8b6a8a1b) (w 0x11ac2adc0f3030d 0x246438384a70816 0x654279871d0e26 0xe2404188ed0f76)) (q (w 0xd044ae83d906e6 0x18862368001105a 0x1154229801d0665 0x11b43108b688d23) (w 0x35c23448f59066 0x8de5798341046e 0x24f641789b716a9 0x66c41988f5046e))) (q (q (w 0x2d7a47ac001105a 0x2e72575c31f0b36 0x2ba454a4b0187ba 0x120c1ed83730ad6) (w 0x24344de842109f2 0xd04581840b171e 0x2a56418883d15e6 0x20bc4db84150629)) (q (w 0x23d41ee8b01152a 0x20b43fb882b0a16 0x15640cd88330002 0xe245c543159062) (w 0x6543dd88f591da 0x2d5453783dd105e 0x4416846d09e2 0x20b254ac91f128e)))) (q (q (q (w 0x2c22574c0011716 0x267c205846715be 0x2ba41b98397094e 0x1c2c000882d121e) (w 0xf042344ae9923e 0x15bc1e683971603 0xf7427a85b70af6 0x251c000882d15d2)) (q (w 0x24f431b8657123e 0x20dc27f8529152a 0x20f4419883b062a 0x1e0a18ac8310336) (w 0x11b431083cd87ba 0x270c5bf85d48c43 0x247c3c48bad0e16 0x20fc2f08001105a))) (q (q (w 0x102c1fe843d1416 0x18845798237171e 0x20c4000882d0682 0x1eec1ee88f48bab) (w 0x29bc4a3819509e2 0x11b4000882d123e 0xc6c19b8b8e8c43 0x15e403283d68f07)) (q (w 0xf0451c4065872e 0x267c210846715be 0x165418f883f00ca 0x20f44878a490b2e) (w 0x188427f8001105a 0x238e2f088e291eb 0x238c41f85950e09 0x65c27a87130e0e)))))) (q (q (q (q (q (w 0x23d41ee83fd0f32 0x175427f86210f06 0x20c4000882d107a 0x29a452b84928bab) (w 0x175449e46218b2a 0x66c4198831062a 0x1c4c27c865c862b 0x2cdc278890d0816)) (q (w 0xd044ae83dd06ca 0x4416846d15ce 0x15ba2eac83d0bc2 0xe4c1bc84ff175a) (w 0xdd21bcc001105a 0xd045798469084a 0x15ba1bac001105a 0x20dc27f8529161e))) (q (q (w 0x17541bc83dd06ea 0x20b41c9883d0bc2 0x2baa1bcc83b0002 0x17561b2890b0876) (w 0x257432ec4ff0d19 0xdd432e47058726 0xde441f87050baa 0xde6000882d0726)) (q (w 0x2c440cb8b230f31 0x20b41e983d70642 0x26dc1e6882f0002 0x1756000882d0726) (w 0x20cc1bc88330336 0x23aa1bcc3150336 0xdd41fa8b5111da 0x20b41c9883312ba)))) (q (q (q (w 0x2eac41f43758002 0x13fc2b7857b0b2a 0xe4c0cd883d06ea 0xde4000882d062a) (w 0x66c41983150baa 0x108424189bc862b 0xdd61a08af3171e 0xc7c210855b1521)) (q (w 0xde604183f70906 0x12042348aa30f75 0x148425b455b88da 0x36c59c45d58726) (w 0xe4c48584b70cbb 0x114c5b589228e0b 0x242c25b840b027a 0xac0f048e38726))) (q (q (w 0x7e447ac3d911d7 0x2c841a085251247 0x20b418a893d8a02 0x65c5eb4a398002) (w 0x180c2f0883f14ae 0x44168b210a4e 0x1c5c48c870711ce 0x20cc278871d0e26)) (q (w 0x16fc1ee8831107a 0xfd418f83fd0f32 0xd9c0cd8341121a 0xc542808b211472) (w 0x78251cc001105a 0x23d254ac55b000a 0x20fa47ac1f90682 0x107c2f08af314ae))))) (q (q (q (q (w 0xfd4473831f0c06 0x13c448687170b7e 0x28e447a83dd06ce 0x149429381f9152a) (w 0x20f441983411642 0x20b418a85010336 0x248c28d47178002 0xc845df49238a4a)) (q (w 0x20b448f87011246 0x15ec0194a398002 0x140451c882e8067 0x20cc38b89b7079a) (w 0xcc21e6c3150336 0x144c340801f0dba 0x14a41f783eb0bc6 0x20d441d872b15ce))) (q (q (w 0x1ca441b80011056 0x102c23547178f12 0xdcc03384a70782 0x17321e0c3d307b2) (w 0xc84288852715ca 0xf0641b83c11473 0x20b453784f10e2e 0x23dc38984fb0002)) (q (w 0x1e24394891f0e16 0x2a8e224883d106e 0x20b441d85291775 0x1ca448f870b0002) (w 0x11b441888370f12 0x1294552846695bf 0x15ec2eb85630816 0xf045dd8a490bfe)))) (q (q (q (w 0x2a8c236878315be 0x13ec000882d1062 0x1ca448f870b0cb2 0x2aa451087891386) (w 0x2c021e0c83d106e 0xf4c1c3839511da 0x28e4252c1950f76 0x20b453784f10e2e)) (q (w 0x23dc38984fb0002 0x20f441b87890e52 0x17fc49447178892 0x11b4556840b0bae) (w 0x20b41e0849d0e2e 0x270c39484fb0002 0xf0641e88370f12 0x14a441d83fd158d))) (q (q (w 0x13c427a846d159a 0x20b422483c107ba 0x23dc38984fb0002 0x20dc3c489c30e52) (w 0x89c2b243c1907a 0x7a40dd85810b72 0x179430485130dae 0x14a41f783eb0bc6)) (q (w 0x20ac41a883b15ce 0x1dac3a684fb0fee 0x28843c4872911ee 0x158a2c0c8371552) (w 0x20e41e983730066 0x1b3a019c4f107ba 0x158c2b283a300b2 0x149c29785c70af6))))))) (q (q (q (q (q (q (w 0x144420784190036 0xc8428b845308ae 0x13c41ee85810066 0x20d41e0882f136e) (w 0x441687f71056 0x1c0447b871309f6 0x28843c48729123e 0x20e441e88371552)) (q (w 0xf0634086dc8067 0x20cc18a83cd0065 0xbcc56440338336 0x4240c3419b85ee) (w 0xf3617c862e862b 0x14be22983211635 0x267a340c19b0c5d 0x6419947178676))) (q (q (w 0x267c1cb83d68667 0xe2447249298906 0x27d61fa89f491cb 0xc7c1fc85491039) (w 0x290e1fc8a429473 0x1912551c31915a9 0x295c18f40c98192 0xf62534c59514d2)) (q (w 0x205e1a0895d102e 0x2ab654880f311c1 0x124e18c831d0925 0x1e3e52483b10f1d) (w 0x61a566c5411505 0x622492caed124a 0x2b560a784ab0e12 0x1d9256fc3f51471)))) (q (q (q (w 0x1c6427b4ae98dae 0x149c47a83dd0b6e 0x1c661a08b210a4a 0x195c2b287551461) (w 0x2aa431b88211442 0x4415883509f6 0x208641c883b0afa 0x1bf422b83331361)) (q (w 0x14c0c243338f12 0x28c610a814b0ace 0x260436688ff0665 0x132427483ef0db2) (w 0x14f45904333899a 0x2c06293881c91ff 0xf5c19083870a22 0xf743b74b0987b2))) (q (q (w 0x150454a476f8c06 0x2a561a08b210a4a 0xf740418afb1039 0x20762248a8911b6) (w 0x1c741ed89190ba9 0xf745c084f70686 0x13443ed87050726 0x20cc01984c11062)) (q (w 0x20da46dc001105a 0x1404410857d0e32 0x441688db1072 0xcc26084cd0992) (w 0x2c4a38cc83b1066 0xa436284ff0b3e 0x12dc5c0834307b6 0x2fe418f459f8726))))) (q (q (q (q (w 0x11a42928367005e 0xd045908b2f046e 0x167c2808821106e 0x1334264871908da) (w 0x130441884d10fb6 0x20b44198033107e 0xd141ed47198002 0x5644de899f0906)) (q (w 0x12dc55d84ff01b6 0x1c1448583930a1a 0xccc51888288a1b 0x1fdc415883509ee) (w 0x15f400088330066 0x247c32c88f70e26 0x26da199caa91442 0xccc23684e917aa))) (q (q (w 0x20e4410857d106e 0x20ec38c882f0a1a 0x13342648001105a 0x13443ed84c11062) (w 0xcce41f88330066 0x1c4c48c86f911c5 0xf7441984f70e3a 0x1c66000882d0e0a)) (q (w 0x15bc2bc8599043d 0x1c644db8ad109fe 0x107c58a8b51105e 0xfe425b831f02b2) (w 0x1c14485839307ea 0x130441884d10fb6 0x441688330066 0x23d42f0876e91b7)))) (q (q (q (w 0x23fc2928527107a 0x28e23b7c3411642 0x12dc25a8387083e 0x2c240418185027a) (w 0x2c9c1ac8a2e91c7 0x238c41e85e10c06 0x278439484f707ba 0x1e24389876b0cb2)) (q (w 0x13ec47b891f1552 0x20ac41a876f106e 0x130441884cd0992 0x20e441f88330066) (w 0x1dbe000882d105e 0x23fe47f8a951079 0x238e4718b2f15bd 0x20f42f0847d0ff1))) (q (q (w 0x19644f0872911c6 0x13ec48f8aa90f12 0x1dbc23688ff106e 0x13244158835105e) (w 0xcc2608831099a 0x20fc000882d1066 0x2ddc3dd476f9072 0x2f9c190881d01fa)) (q (w 0x1124280853d0a36 0x180c1ac87308ff3 0x1cc6389876b09ee 0x102c4cd8bcb0969) (w 0x149c28d852f068a 0x108c25a452f8c06 0xc7c0c2899f027a 0x149429f80830056)))))) (q (q (q (q (q (w 0x2fda40ec51b07b2 0xd14229899f0816 0xe541c3881d0642 0x251c27b83dd0976) (w 0x13443ed852f0ee6 0x441684c11062 0x1cc43c286f90cde 0x13342d7850b0bc2)) (q (w 0x20ac41980330992 0x20c43fc883d106a 0x20b441980330982 0x236c280876f0002) (w 0x2602297c333107e 0x144288864506b2 0x2bfc0c2810708a2 0x33420584b5027a))) (q (q (w 0x158c30f85d90bae 0xf7425d83730ad2 0x28844f0872909ee 0x1e2438986590e02) (w 0x13ec47b891f1552 0x20ac41a852f106e 0x20c426684c90fee 0x20b441980330982)) (q (w 0x14043b788390002 0x336199883f11b6 0x26c457f804f0191 0x112c227832f0bba) (w 0x1e244f0872915ba 0xf8441b84fb1552 0x11c44c086d70e66 0x3342368473136e)))) (q (q (q (w 0x20e4280876f0892 0x20d419985af11b6 0x133426487f71056 0x32641f88330066) (w 0x2a44066c43b0855 0x19c4cf80290667 0xd044ae823707b2 0x11465708b6a87c3)) (q (w 0xd04418839707b6 0x10ec55688288977 0xd0438e89191222 0x3cc57081828a5f) (w 0x1c7448c852f08d2 0x441688310682 0x26f42158abe8c3f 0x267c30f8483079e))) (q (q (w 0x1c7448c83e10976 0x20a21e7c001105a 0x11441ec44bb9256 0x441683410c3f) (w 0x24441fb809c8df3 0xd0453a848516da 0x11a406b8af28e63 0x26f4575476f8682)) (q (w 0x1dbc1b2852f06f2 0x1c00586f90e62 0x20bc38e8919079e 0x3244188001105a) (w 0x20c33c84ba86f3 0xde427b83dd07b2 0x4416882f0682 0x18c21bcc8331062))))) (q (q (q (q (w 0xf744ae88170762 0x7e4389858309ee 0x1404292851b11ee 0x20c426187db06f2) (w 0xd0401980c91066 0xde64178001105a 0x15042e481f30a45 0xf3e2ca86310b06)) (q (w 0x18cc21e844115e5 0x24f41fa85bf063e 0x146c5cb81f90b06 0xde41e785010a4a) (w 0x20c426187db0192 0x20b41a088330066 0x2a421bcc82f0002 0x272225dc0db01aa))) (q (q (w 0x2d22297c9290906 0x23b459f4633890a 0x14a42ef8609088e 0x39c319883d15ce) (w 0xe2419b831f0842 0x14bc22883d707b2 0xcc26187db0192 0x1dac41b8001105a)) (q (w 0x13dc1ee891f0cb2 0x23dc3898a5d0f32 0x1442073c8331076 0x296c2d98513003e) (w 0x16045d4849f0ac6 0x1c2c41b861d09f6 0x2aa44f08a21123e 0x1b5c3b287890e52)))) (q (q (q (w 0x20ac41a883b07de 0xcc41984bf097a 0x108407388388843 0x32447b871309ee) (w 0x87a073c82f1066 0x15dc2b78571072e 0x7c32744218b2a 0x144c28887490836)) (q (w 0x149c2c98a81042a 0x15a42e3822b1052 0x206c1b985a10ac6 0x18743fb882b07a6) (w 0x13ec2d78831097e 0x2dac1eb44519072 0x15ec2b183730946 0xc8428885270b8e))) (q (q (w 0x1ca427b83dd08a2 0x19643858a2113c2 0x247c55487890e26 0x108441c84fb11ee) (w 0xde441b84ff01ce 0xcc06488331062 0x156a073c001105a 0x18cc1ed883d072e)) (q (w 0x8dc5c783cf06ea 0x8de23688330682 0xdd6274847d0b21 0xc7c54c838917a5) (w 0xdd441e86330f06 0x108441d88f70e9a 0x156411b883709fe 0x12f430e882b106a)))))))) (q (q (q (q (q (q (q (w 0x20cc41884c30fb6 0x11b4000882d0066 0x11a40fc8b9e846f 0x11b41a085250a36) (w 0x127c0ec8a5a86eb 0xd6c30885df0bae 0x144428b883d0a4e 0x11b401988330e56)) (q (w 0x288448f870b09f6 0x1e243948aa913c2 0x2edc5d441d9906e 0xcc400f85130a52) (w 0x260436b86cd0eca 0x20ec0ec832106a6 0x32430e882b106a 0x20cc01984bd097e))) (q (q (w 0x13ec2368001105e 0x1e243948aa913c2 0x25bc2e841d9906e 0x296a1a9c5ef14ca) (w 0x2a942518187010e 0x20f423e846901e6 0xfe43cc831f06a6 0x1f6c22883fd07ea)) (q (w 0x13ec23688310986 0x127c5b240879072 0x1d1c56e85ff0bae 0x14441ad86d70e66) (w 0x7642d780870642 0x1c2c51089e10e52 0x247c55487890cb2 0x14041ba883709f6)))) (q (q (q (w 0x20bc07382371072 0x4416882b106a 0x12f425f80c90c3a 0x21e41980331062) (w 0x39e28d836b1219 0x1a420ecc76b0c05 0x114a11bc9810d9a 0x1d7a1a9c3210f1a)) (q (w 0xc8430f43758e02 0x1c0427b845307ba 0x23dc48f87130cb2 0x10544198001105a) (w 0x2ef21bcc831010e 0xb4430c43cf863a 0x2bbc16b44518a8a 0x289c2db42d78aee))) (q (q (w 0x149c41d88f70e9a 0xb5c2808be70a7a 0x130c3ed84510b06 0x2d1a16bc8330066) (w 0x20ec47b87130e9a 0x20b42ac85770842 0xcc41980c90002 0x2aa44f08ba88843)) (q (w 0x13fc210883909f6 0x1eec3b282d7106e 0x26dc23884750dae 0xde423684e908e6) (w 0x12f40438449082a 0x20ac41a8831097e 0x32430e80331066 0x1c4c5ee86c4810f))))) (q (q (q (q (w 0x17544cf866f0052 0x109425b83db00c6 0x1c14485839307ba 0x441683411066) (w 0xde652081e085af 0xe1c4af852107b5 0xd041bc841f063e 0x267c03183da86f3)) (q (w 0xc7c017838712be 0x11b4597876f08d2 0xde4337871309ee 0x23d40fc83dd06ce) (w 0xb5c2808b210a4a 0x20b404388330682 0x2d244db42d78002 0xe4c38c8abb08da))) (q (q (w 0x21c000882d1066 0xde616b882f0192 0x2492210c3391281 0x196438084f707ba) (w 0x20cc47b891f0e26 0x441682d7105e 0x11b45b889b688a3 0x20cc16b837908a2)) (q (w 0x441680870192 0x16cc2e3883a85af 0x15ec19085110a4e 0x14842b183dd07b2) (w 0x1964510872909ee 0x247c55487890e26 0xdcc41c84fb11ee 0x20cc25884b51216)))) (q (q (q (w 0x20dc0438001105a 0xe4c346437985ae 0x1d641ee865c88a3 0x1c4c51089e109ee) (w 0x20e427d88f71552 0x21c064883308a2 0x20dc27f8001105a 0x2ea21bcc37905ae)) (q (w 0x1144416452f95d2 0x13fc06480870002 0x11d4578445185ae 0xc8441789b70a22) (w 0x197451f83d9165a 0x2cb22adc4fb08da 0xed418f45779336 0x177c1ae862b0b03))) (q (q (w 0x102c25785d707b6 0x2bfa2bbcb2f0aee 0x1b5c3b28ba9089a 0x15dc417847308e2) (w 0x20cc41588350ab6 0xde421b846d0c3a 0x4f45b987890e52 0x13ec51087590a42)) (q (w 0xcc55489e10192 0x114441c891f0cb2 0x20b404382d7106e 0x197425840878002) (w 0xf62064c38712be 0xd0425242d78676 0xc843bc88268677 0x149c19d851b105e)))))) (q (q (q (q (q (w 0x15f447b874d0b6e 0x20e427684eb1076 0xcc26088310e0a 0x44168833010e) (w 0xc7c2118bf686f3 0xe541c3899f08a3 0x65c1a287991646 0x1c14280833b1246)) (q (w 0x1c142808379171a 0x20c404384d10fb6 0x20cc019883f0982 0x167a19dc001105a) (w 0x20ba1bcc50d16a2 0x146c59083210ef2 0x23dc3a685b70a4e 0xde441c85010afa))) (q (q (w 0x209c1fb83fb063e 0x13b427581970f32 0x20c426887db010e 0x20b441980330982) (w 0x20ec19d883f0002 0x158c0ab8bb4894b 0x172c584857b0906 0x2aa457287291442)) (q (w 0x20dc41084fb0f12 0x1324382833b1072 0x1f6c0cb8799099a 0x20fc260883109a2) (w 0x20b441980870066 0xde4410433b8002 0xfec252831f106e 0x1e6419d83fd07ee)))) (q (q (q (w 0x21c000882d032e 0x130441884cd0992 0xcc41f84d10fb6 0xe544da433b9066) (w 0x2b1a1bcc3d707b2 0x105422a44a58906 0xd045a284ac8a1b 0x14861eb83d906e6)) (q (w 0x20bc1ec841506a5 0xcc27583e1094a 0x20b441980871062 0x114c41743538002) (w 0x148419083410942 0xf86385870107b2 0x12ec0c48aed105d 0x1eec0708587027a))) (q (q (w 0x251c1f08083032a 0x13b4275891f0cb2 0xcc26187db0676 0x44168833010e) (w 0x5821a9c83106a6 0xbe40ba817900e6 0x62c0ca87bb01d6 0xfdc1fd831f07c3)) (q (w 0x20c426187db06a6 0x20cc043833b0066 0x2c62252c001105a 0x8dc2ed83550bbe) (w 0x1c044e1874d08a6 0x105448f878911ee 0x20a44d5827d105e 0x12940ca88270f76))))) (q (q (q (q (w 0x13b4275882b106a 0x142c41d84bd097e 0xd4c1fb83fb063e 0x21c19d80331062) (w 0x2b1c000882d1066 0x160a11bc833010e 0xd4e05d80b703fa 0x129651f807302ee)) (q (w 0x18c2290c41508a5 0xc7c1d883b306a6 0xcdc1a1899f1356 0xc842528521105e) (w 0x20f21a9c3d707b2 0x2b9c099882f091a 0x6242ef80a915da 0x53c317817901aa))) (q (q (w 0x120c07082f90b0e 0x1eec41483530106 0x13b4275818b032a 0xcec01984c30fb6) (w 0x44168833010e 0x247c4a387010cb2 0x1eec4d583e089db 0x2ee441743e1832a)) (q (w 0x1c0404384eb07c2 0xfdc1fd831f123e 0x130c3ed823709da 0x20c4019833b1066) (w 0x21c5638001105a 0x1e341a942379066 0x6543dd84eb0316 0x130c3ed823707fa)))) (q (q (q (w 0x20b4019833b1062 0xd4e41980870002 0xb3c1638a130265 0x5d418580a901aa) (w 0xbe4136862f02f2 0x20b41a9848301c2 0x130c3ed818b0002 0x6543dd80331062)) (q (w 0x20cc11b80870676 0x20cc04381970f32 0xce422883788067 0x55c38b423787b2) (w 0x288441e87591686 0x1e24554872b1386 0xc8411b883709f6 0x3241ec84a51072))) (q (q (w 0x20b4043818b0e0a 0xd4e19d80330002 0x5e458a82430b51 0x62c17c8b9111de) (w 0x6543dd831f01d6 0x20b41a983f707f6 0x21c19d80330002 0x38459e43539066)) (q (w 0xd4c1bcc48302ae 0x6543dd833b0316 0x20b44198033010e 0x21c0c887db0002) (w 0x2e542b143539066 0x2aa43948a210a22 0xc8441b84fb0f12 0xf5c1ec823706e6))))))) (q (q (q (q (q (q (w 0x441687051072 0x1eec0c58378846f 0x8dc0c887db032a 0x20b41a983fd0192) (w 0xcc0c887db0002 0x2b1c41980870676 0x1852000c0871066 0x182c34040338be2)) (q (w 0x17c431740878a96 0x9a4564819b0193 0x21c2e385cd0b46 0x190c41d8641107a) (w 0x2fba043c63d107e 0x8de318862f0b42 0xcee2a4854b0336 0x2c2c56485f10c35))) (q (q (w 0x171c2e685a304d2 0x190441e80870676 0x18f441f86431076 0x18c4541819a810f) (w 0x2c2c220861286a7 0xd4c2d085a3063e 0x190441e83650676 0x18f441f86431076)) (q (w 0x17c43164087810e 0x98c0cd8ac906a7 0x2b3a0cdc5c91506 0x21c19d819b0b46) (w 0x190c41d8641107a 0x21e419863d107e 0x1cfa0cdc60b0c55 0x21c000433b8dda)))) (q (q (q (w 0x21e32d82dc8003 0x2cca1bcc5a31615 0x66c2e343e195ea 0x9f44c1419b8b42) (w 0x120e22085fa88a3 0x13e428944a58c26 0x156e1d9807e89db 0x6ba2bbc1450951)) (q (w 0x21422c1c02f01ae 0x21422c3c8490726 0x10ec48845918aea 0x167e526834308d2) (w 0x174629985351681 0x193a2eac5e110a9 0x263a2ffc1470296 0x343fe461b87fe))) (q (q (w 0xac360461f801e 0x187e004861e8c67 0x15d232ec14f0ed1 0xa743174681876a) (w 0x1b060298a968d1b 0x1be625b80db0961 0xf1a382c0fd1329 0xc6c24c47178dd2)) (q (w 0x7f40254497892e 0x187a05dc0b70176 0x5e224cc2f505e2 0x18c2068c17701a2) (w 0x1ff238cc239047a 0x1fa395c09b0132 0x8fe0b98175047e 0x1cc616382cb0c3d))))) (q (q (q (q (w 0x1be239fc339063d 0x1d264968a03070e 0xdcc4d289f71431 0xc7c5a886f9143a) (w 0x268c233813d0e92 0x35423583370976 0x2684501892d084a 0x24dc2c04749941e)) (q (w 0xf5a3acca630ade 0x354409475f813a 0x26c1ec47738966 0x2afc3b947838686) (w 0x1dce4968a031342 0xe541ed80630965 0x1e6613e85d88f1b 0x185a3edc57b0ac9))) (q (q (w 0xed403246178bbe 0xd0c19b8813063e 0x2814501856f1342 0xa4433e86e48fef) (w 0x160c23442918702 0x72c47c467d88c6 0x140428d85250a4e 0x121450688af0582)) (q (w 0x3cc4858635090e 0xd045798a0f08da 0x2684548892d09b6 0xe1c3b947f99406) (w 0x140428d836b063e 0x2bcc485878d0ff2 0x280c4d083411522 0x1dcc23547f9925a)))) (q (q (q (w 0x280c49689a10f1a 0xad40ea8a188ee7 0x18243ba86ad0f1b 0x11b44d186350a4e) (w 0x268a304c4db115e 0xb0407987f90f1a 0x11ac5078b6d115e 0x1dcc1c388ed141a)) (q (w 0x118c26d892d1406 0x295c45847759342 0x158c303857b0bc2 0x1aa40af873d0ed6) (w 0x1dd423684db0c6a 0x22bc1608373143a 0x23b45068a0f16da 0x26942318773070e))) (q (q (w 0x280c49684db1216 0x1dd63fc89a31342 0x27fc2bd85c71159 0x57c39e876b0ac6) (w 0x1dd446a878d0d52 0x1fe44d189a50c12 0x3cc236890b143a 0x2db445782c106e6)) (q (w 0x23b4506846b141e 0x24b45018773070e 0x57e26d89a108c6 0x136c49687490969) (w 0x26840af83431026 0x24b4501899b1406 0x18261088a1882bf 0x1a4c4f08a070bad)))))) (q (q (q (q (q (w 0x283a3a4c15f0816 0x22c43a4825303aa 0x1d2626d88cf1432 0x73c109820b0521) (w 0x94454285dd0bae 0x25cc39b878504a6 0x1d2451d87570e9a 0x13fc3ac8a1d134a)) (q (w 0x12741de86350a16 0x11742058811114e 0xed41d083dd0106 0x12bc1e98365063e) (w 0x204c04d88cf1432 0x107c488842500c6 0x57c4d0845b125a 0x942109c4db1406))) (q (q (w 0x15d43ab820712e6 0x149429385010b7a 0x233c10988a90a46 0xac04d83b51432) (w 0xf741b28813063e 0x24441e9808300c6 0x136c5018635095e 0x116c496841f084a)) (q (w 0x12da109c15f1342 0x94a148c92d140a 0x286446786350d36 0xe1c1e983f707ba) (w 0x39c29381cb16da 0x2444041851b0a4a 0x24b420f84db1406 0x16bc0af89a108b6)))) (q (q (q (w 0x24b437d8a028d37 0x235425b47378426 0x2684496815f083e 0x84443047498426) (w 0x1d241e9837313da 0x287450c845b1406 0x140434d89a3134a 0x84c14889a102be)) (q (w 0x204c04d84db119e 0x57c2128a030e6e 0x244404189a1125a 0x116c496841f1406) (w 0x158a109c15f1342 0xc0c3174291945a 0x177c2f088b11366 0x102c39d89c30bae))) (q (q (w 0x268c4d28b6d115e 0x280c1c3831f172e 0x140410988ad083e 0x2684496815f09b6) (w 0x268c4d28291140a 0x140418f8b9706d6 0x28141c388d5143a 0x107c10988ad06e6)) (q (w 0x268426d8a03125a 0x290c489429182be 0x84c456829107a6 0x107c26d8a0308b6) (w 0x84e49689a102be 0xa464098063096d 0x1a6e23483db0052 0x2684496815f084a))))) (q (q (q (q (w 0x237a39bca030426 0x15f43928527054a 0x57c20f86350c3a 0x268c26d89a1125a) (w 0x196c30482dc8c6b 0x177c17085d70ec2 0x57c205862b0c62 0x4f443086351162)) (q (w 0x1fdc50e89a5096e 0xc841a089a309fe 0xfd41da88ad0e6e 0x84c2128a0307ba) (w 0x26840af841f063e 0xf5a304c4db125a 0x280c304890f0522 0x2684496815f084a))) (q (q (w 0xcdc34d42918426 0x57c2128a030522 0xa46109892d1342 0xae41608619115d) (w 0x17743b086ad0566 0x2834205886104fa 0x3cc212881314c2 0x26941b38469141e)) (q (w 0xcdc33e8a771346 0xe5420f8387063e 0x57c26d82131406 0xa4450289a1125a) (w 0xa441ca8813121e 0x57c2128a030426 0x11a20afc9a1125a 0x291c1ec4213819a)))) (q (q (q (w 0x16162c286228523 0x782304c22913b5 0x78628d852503f2 0x22aa31ac27d0561) (w 0x10ec234469b8422 0x2182392c343149a 0x1ae416c469b8d36 0x15e45c3856e8d73)) (q (w 0x1cee1b585228e6f 0x14923a4c27d1001 0xcf418f47598682 0x1dd61a081e08ee7) (w 0x276a109c21308d5 0x10aa0e7c1d7039e 0x1c965268725000e 0x176a3c2c25d0f39))) (q (q (w 0xf04198478d84fa 0x25cc127430d861a 0x28f41488a908783 0x116c48842918682) (w 0x140c4ed47f78876 0xd8423447f98626 0x7540e4481386d6 0x1c9e5108726903b)) (q (w 0x952410c38d096d 0x11b436946b98d72 0xac01685248da7 0x16e2415c5011053) (w 0x204c2a8482d8a4e 0x20c60ea88a88aa3 0x105a41ac53d0a39 0xb9416c441787ba))))))))) (q (q (q (q (q (q (q (q (w 0xce439d483784e6 0x20e64d98b048e77 0x171a1a6c35f0699 0xec42bc483b8a92) (w 0x2243d0483d8ae2 0x25c4d8483f812e 0x20c6418884a91b7 0x190c1f2871709ed)) (q (w 0x237e08484548e2f 0x238e42d813f0fc5 0x15c2477c4d109e5 0x42453f48f58b32) (w 0x23fe1f283c691f3 0x1a0a489c6431539 0x2440049239452 0x16aa492c00f001a))) (q (q (w 0x24a62e485cd076a 0x220a496c6310bed 0x1fd249ec3e707e6 0x1f1a4a0c4c10986) (w 0xa1a4b7c8a30902 0x130c3ef40dd81ba 0x16542e4428790c2 0x263e1bd83c69307)) (q (w 0x265616482cd0011 0x119a109c02d0425 0x1344452499f8856 0x213a4d0c9410fce) (w 0xedc04049a389f6 0x131a4d2c0b5017a 0x56425b44c79342 0x101a4d9c3991343)))) (q (q (q (w 0x100a202c4050632 0xf9427a4407863a 0x10e0218132936b 0x56a4dbc53d0b91) (w 0x270c2ee49c980d6 0x27de2a5856093db 0x12aa4ffc2cd0c25 0x100418f4a0386f6)) (q (w 0x281e1088564940b 0x28362cb853f063d 0x2332507c06b02c1 0x262e4c588b10c82) (w 0x241e27d89070c6d 0x1f2250cc3670aad 0x22ba23bc47308ee 0x11de23b87d308ea))) (q (q (w 0x287644584810f89 0x225206ec29f01b9 0x231a23bc477143a 0x11d43e74a1d86f6) (w 0x10f42154a299156 0x16f42e885ba945b 0x2ad2517c6370cae 0x4e2518c2bb04e6)) (q (w 0x20e251dc03d021e 0x186449486130882 0x14341ba85dc9073 0x152c4944375882a) (w 0x7d60c681f49483 0x2654006800f0e95 0x2522523c2cd0592 0x16412849498c86))))) (q (q (q (q (w 0x1b8c31b838512c2 0x2d6427889810982 0x14142c48901061e 0x245432185bd0b76) (w 0x25241e383c90646 0x1661f2864309b2 0x4ea480c3630091 0x245603d80af11da)) (q (w 0x1661f2880300b1 0x23dc3a68a270b75 0x25c02c885707ca 0xc44b681749293) (w 0x26444a4884507b2 0x11b45f5815f1096 0x209c09d8131108e 0x2c4057891510a6))) (q (q (w 0x1ec12b826d0156 0x25261858179122b 0x984133861f01d2 0x25b618183070612) (w 0x61405386610ce9 0x5d40bc813d00e2 0xee41f04661832e 0x214c42281790766)) (q (w 0x123433083f307ce 0xf86425815f17d6 0x198613482630c3d 0x29c09e807102ed) (w 0x1c7448c8665030a 0x198442983f314ba 0x1e6c0cb83e101d2 0xc2412b896d14ce)))) (q (q (q (w 0x212c0af846d0606 0x6442618a6e87c3 0x21141d983d68ccb 0x20c04b8a67016e) (w 0x166c3184a4d904e 0x1344428885714af 0x1c4c12884f30422 0x61433a866f12c2)) (q (w 0x296e0c8813f08da 0x20c04b8afb1089 0x11b4332884914b6 0x16841a986608ccb) (w 0x18f4321885710a6 0x212c1f087dd0cca 0xc0c12b8beb02be 0x215a1a9c841104e))) (q (q (w 0x66c424884b1526 0x165c2ba8373071a 0x944103821110a2 0x19c433a898712c2) (w 0x95c1368a67030a 0x634420813f104e 0xf621f0c3530f7a 0x293442282670096)) (q (w 0xc24041809714ce 0x190c52d404b904e 0x95c1f088531096 0x12c42088270606) (w 0xf9442243e186a6 0x165c55c866590a6 0x1be42ba8159036a 0x293641e838d096e)))))) (q (q (q (q (q (w 0x13cc52684c11091 0x295c42b863d09ee 0x944103821110a2 0x19d433789610e26) (w 0xecc0bb4a4d88da 0x24ac09e8849096e 0x212c0ca8a4d030a 0x95c02583e10fba)) (q (w 0x210441383030612 0x2bfa1f0c3530f7a 0x215c0ba863d027a 0xc2418f8a370886) (w 0x12aa526c84b0606 0xdcc0a7840d097e 0x21144858b331092 0x1c1422a83290816))) (q (q (w 0xd7c291884f03ae 0x2144526834f06d6 0x2584128820f0422 0x19d40e589870dfa) (w 0x61c4d486710ce6 0x209c12b884d0ff6 0x211c07e846d1082 0xf84425819516da)) (q (w 0x6ca206c3530f7a 0xab42a980d9137e 0x1104221861302ea 0xd7c05d8061063e) (w 0x99c1ec83d70c3e 0x299c422826d04c2 0xc242068083012e 0xd4c4138303060e)))) (q (q (q (w 0x130c25541b387c2 0x242c599884906e6 0x1154194840b108a 0x4fc236884f0e0a) (w 0x19cc37e8671130e 0x3f40ca8841151a 0x190c477440d908e 0x14f4317885310ae)) (q (w 0x2942382c46d0c16 0x1c1430985230882 0x72c1088851081a 0x258441389a904a2) (w 0x2a3433787130cea 0x3f442581951082 0x202206cb6d108e 0xf5c05d870580c2))) (q (q (w 0x299c422826107b2 0x1f742068083012e 0xc2412b83e10366 0x1ef44138303060e) (w 0x81c2ba40bb86a6 0x65c53541b390a2 0x5dc4b6813d0f36 0x215c31e8a5b0fba)) (q (w 0xedc1da84950c62 0xc0c1848257063a 0xf742368841104e 0x1d421a9c84b06ca) (w 0x215c33a88530c7a 0x18bc0c385270b8a 0x110407e81950c26 0xd4c5f5831f0f7a))))) (q (q (q (q (w 0x212c1b283dd060e 0xc0c0af80bb108e 0x4fc3ee435384ae 0x3f40ca817911e6) (w 0xc7c32187bd0886 0x2c41fb885317d6 0x25c533884504da 0xc24423884b06a6)) (q (w 0x11b442088270606 0x57c05d836507ba 0x299c1fb884486a7 0x1f721f0c827012e) (w 0xf8452d81851516 0x18f427b871d1232 0x212c0ca863110ae 0x2db43de83b7076a))) (q (q (w 0x2ec1ee8353091a 0xc2412b846d02be 0x2ee42088270606 0x94410382110b21) (w 0x190c2de875712e6 0xf741d783b51096 0x10221a9c82707c2 0xc7c2f9861f04c2)) (q (w 0xd9c2e2885306a6 0x149c30a884104ae 0xc1c05d861903fe 0x4fc48d875686a7) (w 0x65c1f987dd0b7a 0x8ec533879b02f2 0x17cc222861f04c2 0x1f72206c64304ae)))) (q (q (q (w 0x125609e813f02ee 0x16f43ab8919030a 0x9bc0cb83f30476 0x190c12b8a670f36) (w 0x19410f423b90a6 0x15f442288510ae2 0x1d342de85b907ca 0x215c2d684ff11ee)) (q (w 0x214c321861f0be2 0x8ee130823a80cb 0x103418f854300ca 0x2104181825710a6) (w 0x18640ff85270c2a 0xd4c425815f060e 0xc7a032c3090176 0x19433085490be6))) (q (q (w 0xc1c05d86190c2a 0x8240a381ce80cb 0x9441298185041e 0x18dc48f89610cb2) (w 0x213c0cb88570c7a 0x299c3cd828b0be2 0x210c13686610a7a 0x209c12b884d0ff6)) (q (w 0x4fc0ba87dc839f 0x1f72206c185027a 0x4d44a480f3151a 0x194181840d0096) (w 0x7fc0e3826f0556 0xd4c0af884b039e 0x2ec30a86190612 0x19e2032c841060e))))))) (q (q (q (q (q (q (w 0x25243de43538c86 0x1940c881950fba 0x71c155826f06a6 0x73c42981ff0606) (w 0x1864184815f1096 0x210418380bb0c2a 0x19411d861e80cb 0x7fc0af884b039e)) (q (w 0x2ec30a86190a4e 0x210418183070612 0x614038849480cb 0x29e3318659014e) (w 0x1e6c1f980bb923e 0x187a0e7c63f14ce 0x73a11dc26104ce 0x8ec330885304ae))) (q (q (w 0x210418183091096 0x1a020e7c06510aa 0x65c4254353875e 0x8ec3cd81cf0b23) (w 0x211c59d87bc839f 0x198601180488be7 0x2112331c0e90275 0xf5c4224681812e)) (q (w 0x1d464138083012e 0xf9c429826d0f35 0xab23abc4f5136a 0x189406f82710bbe) (w 0x254c4bd816505b6 0x1982336c2eb0cda 0x198c0bc8135122a 0x1d7a477c1c501d2)))) (q (q (q (w 0x2914507475f9572 0x156c0bc80d101da 0x1da44228a3f0ebe 0x4f442581c70f36) (w 0xc7c025867691e7 0x1ef409e819501da 0x73c03289911096 0x23c327404b82be)) (q (w 0x3d407c81850db2 0x2bfc48c83a907de 0x6543418a6f1206 0x5e403d831f085e) (w 0x23cc13688530096 0x21343fd8843027a 0x1ef42408991104e 0xc0c0af81cf11de))) (q (q (w 0x2154184884b060e 0x1974422404b80ca 0x12dc3af879b1092 0xc7c1d9807b00ee) (w 0x12c0ba817701da 0xc1c47787bd0902 0x73c42a88410606 0xc244c8884b02be)) (q (w 0x3a424d404b80ca 0x36414440ed8886 0x245424d8441055a 0x3b40ba817911e6) (w 0xc0c183804b08da 0xc244c8815f039e 0x119c2f9404b80ca 0x161a06cc15f026a))))) (q (q (q (q (w 0x11b44bb89c101e2 0x1adc3838751108a 0x19ac0c2875709e6 0x19b40b286710e2a) (w 0x18bc42b84d105d6 0xc0c18380df0556 0x26440af81cf104e 0x644420813f00ca)) (q (w 0x4d43de40ed9096 0x13cc079846d0902 0x19b433887150306 0x3c60c8813f09a2) (w 0x1d4448f86590819 0x18bc2fa831f0762 0x3b407888570c62 0xc1c02587dd0322))) (q (q (w 0x73c42a88410606 0xc244c8884b02be 0x109c06c404b80ca 0x16a419b835f0726) (w 0x1d44422826d07b2 0x3cc041809714ce 0x71c4138183030a 0x4fc025831b0632)) (q (w 0x3c442b86310322 0x57c0e7884b1322 0xc24183806510aa 0x57c33c88410606) (w 0x211a06cc0651322 0xf6419083370eee 0x25c1f28a6a81e3 0x12040ca80f1108a)))) (q (q (q (w 0x2ac48a88530f7a 0x4f402e807f04da 0x3643ee817502f2 0x21544138303060e) (w 0x212c0af81cf038e 0xc6403283091322 0xf9427b40d98096 0x19bc136871310a6)) (q (w 0x25c3b481850f36 0x3c4041867682cb 0x26444138165108a 0x19442a84810096) (w 0x1f7407487bd032a 0x3640af81cf01da 0x25c38b40f19096 0x2ac42982d7108a))) (q (q (w 0x1840e0807f04da 0x5dc42484b706e6 0x654078813d029e 0x3a407287bd0902) (w 0xc6406c80ed0fba 0x209c181884b0096 0x71c03288551082 0x12e184815f039e)) (q (w 0x15ec10883730365 0x1bac2dd8251078e 0xc7a06cc65712c2 0xed431780e58bea) (w 0x18da076c1c71376 0x9b4429863f01b2 0x19442a884104ae 0x25c02583dd02be)))))) (q (q (q (q (q (w 0x74403f40d9904e 0x53c24a8849076e 0x3c60af8677027a 0x84412880a70d31) (w 0x18e42c880f110a2 0x9bc2e1863110ae 0x95c04b80d90f36 0x215442088270606)) (q (w 0x73c0e381c500ca 0x12c1ee830902be 0x16444c880ba814f 0x210418182570f36) (w 0xf74184815f00ca 0x28bc42b40bb8096 0xc7c4c88631085e 0xfdc06cc85301da))) (q (q (w 0x210c05d826d07f6 0xc0c12b884d0ff6 0x73c145806510aa 0x211402583dd02be) (w 0xfec06c40bb814e 0x2ec53383e104da 0x12c1ee80a7108a 0x21540af81cf0516)) (q (w 0x1fec421830300ca 0x292a025c257109a 0xd94318862f076a 0xdac1b7813a80cb) (w 0x1842ad40a78aaa 0x3662708ad88177 0x20ea076c00f0f2d 0x18e44e640f187f2)))) (q (q (q (w 0x6ce27288de82cb 0x24aa0e7c4dd0a19 0x137c55041d189c2 0xb5e27283148513) (w 0x26d218ac1ad0ff1 0xc3c5c143f98c86 0x10360e18a4087f7 0x29b2213c63f1211)) (q (w 0x190c5bc44438c72 0x143631f8bae892b 0x1f622adc5050ba1 0x13944cb45878a0a) (w 0x16631d80588ba3 0x27e04f80050141 0x28608980070229 0x1482089c6430ea9))) (q (q (w 0x136447f411589ba 0xfe626c83f88a43 0x12522f9c4e115a9 0x137c539449589b2) (w 0x16626b80588cbb 0x135e45881910fe9 0x214a335c02916c1 0x13ec289466d8a52)) (q (w 0x16ae18c85aa8cef 0x155233cc3290a29 0x174c2ab45558b56 0x1ac416145ab8a3a) (w 0x1b410f467b8cf6 0x184a34cc5710ade 0xfa443d46b18552 0x20f42d643e98f4e))))) (q (q (q (q (w 0x3c38f47078ae2 0x191a38ac009001a 0x222a38bc005072e 0x225a3a8c899039e) (w 0xdec2b447558bc2 0x1d7e21e84668eaf 0x19da040c3b90101 0x10542eb47698a4e)) (q (w 0x168c49688d28eef 0x1c7c2f089568f2f 0x1f66004800d001e 0x24006800f0369) (w 0x20ee00781ae8ff3 0x18122fdc43d0bf5 0x17ac4ad48df8a52 0x1c1c11e857091df))) (q (q (w 0x15562aa892891e7 0x59247fc94502c9 0x2b123bec6390efa 0x120c30c49098726) (w 0x120e16685450c26 0x184c4ff82c90ff1 0x247c37683ca922b 0x3400787b89257)) (q (w 0x29ec317492d8012 0x34004874a928b 0x240d84949801e 0x24403495b801e) (w 0x21124b6c00f001a 0x17224cbc87f03aa 0x17324dac6130c52 0x152c032c61900ca)))) (q (q (q (w 0x168431849cd84d2 0x8de2a4823693ff 0x1704309406580ca 0x4fc3f345c18c5a) (w 0x28be0c281d1141f 0x17622e0c5c100c9 0x9f427d8a070eba 0x28fe29e8bda8ebb)) (q (w 0x1d6e2ec875b049d 0x28fc36f84fb03aa 0x1fe412b804b04fa 0x20041318ac90422) (w 0x240d88a011292 0x17c43fc800f001a 0x98c4e685c10bbe 0x149c5e7406580ca))) (q (q (w 0x270c28985c18bb2 0x1aec27d81d5120a 0x28fc16c86df0d7a 0x2524564827d0422) (w 0x6c449282e11402 0x3c00680090ff2 0x187c03282f305ee 0x273603282f305ee)) (q (w 0x26d2507c14f141d 0x1944e682690a96 0x26d618385c880cb 0x7545038a230561) (w 0x8dc1808064939b 0xde61bc8064846f 0x273613e84fb1399 0xde45ed86df124a)))))))) (q (q (q (q (q (w 0x3c0048949046e 0x168c30f87f9001a 0xb2415c857b0b2a 0x2c9211bc065059a) (w 0x7bc29d83a7086a 0x15a42ee85d906aa 0x273412785130a2e 0x24144b084fb0422)) (q (w 0x1a944f086a90e7a 0xde60ea827d0562 0x24941bc8a01148d 0x6c436d86cb0dbe) (w 0x187c15c85fd0b5e 0x19416482cd0ff2 0x19416682c90012 0x19416482cd001a))) (q (q (w 0x19416682c9001e 0xb2416687f9147e 0xb341648ac900ca 0x1834469453b80ca) (w 0xbdc13180650b92 0x1f12032c2370a76 0x214211bc10901f6 0x256229dc8410422)) (q (w 0x1b2e006800f0012 0x5e40ba805d00fd 0x234e0a087de80ff 0x8dc3de80fd108d) (w 0x21444c78844846f 0x64c0ca87a6931f 0x273600680108327 0x3400780090dbd)))) (q (q (q (w 0x15ec1b985669447 0xf061e086829483 0x18da522c3fd0b99 0x1443044a478c76) (w 0xc2a304c253049e 0x19540c582b10572 0xb8416a8789030a 0x7d609f81f49497)) (q (w 0x2936061827b056d 0x14240f482950375 0x43408781b094b7 0x15862a2856094d7) (w 0x1d42536c09710f5 0x7341294a738e02 0x1e3620a878c94eb 0x1ab4302850f0c69))) (q (q (w 0x143e47b86830ed6 0x24bc42881d51175 0xca41e44a7784a6 0x29fe13e884694f7) (w 0x2a060a780890309 0x1b62544c4c90dad 0x2a7a545c4cd0992 0x13345444a9588fa)) (q (w 0x2a6607584289513 0x234200dc01b03b9 0x16f42dc83eb0456 0xafc15d865091a3) (w 0x1e663aa8798953b 0x107254fc09b137d 0x1cf42b24aa1829e 0x2ab61c986f8954b))))) (q (q (q (w 0x160a50aca150839 0xe4c55c4abf872a 0x2641ca83d6958b 0x2b260a58644958f) (w 0x291a567c53d0c25 0x1a0a523c57d154a 0x2dbc4444087810e 0x271a568c3730726)) (q (w 0xe342ba49c78a4e 0x53c38d4ad58b2e 0x14424ccc8891332 0x41432243bf877e) (w 0x53c260894a95b3 0x2ad24a5c63d09b6 0x12dc4444add85a6 0x17b256fc13d029e))) (q (q (w 0x4f45d84ae1886a 0x2664554871b13c2 0x2b9e2ef8ba695cb 0x1c6a0a9c1531565) (w 0xbdc4054ae984fa 0x9ec526871a9017 0x2912526c6830d5a 0x17a42ec4aeb8a4e)) (q (w 0x193439181bb0392 0x74c0e680c30c9e 0x17a613e863513de 0x2912575c26d15d5) (w 0x7341584aef84da 0x9ec5594af1857e 0x27b828e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,770094),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,10847144907794660253719),(25,1139547609419415733),(33,65289410570967669760229521),(34,954875282531164297),(37,1450038),(44,2535581004225035443403865492676622),(50,16980582641),(63,61662153550824910076674192),(64,1067447680156934282),(67,4722789854223926640666),(79,13825605775),(80,14362542231),(83,614088687900872197106937569428),(93,111611974123661),(100,139104932561077),(102,119861331779730),(103,534854176828936409132123234440),(104,846764701413171340),(108,1558296054712582203),(110,16443400371),(114,1139545409590984885),(115,9150666051479267909830),(118,98968060395688),(119,64080005226082965445083276),(120,1121528814205788361),(137,13577312604388663763017),(138,1540281106246066246),(169,38689094625413996025823243),(174,14631010459),(175,95),(178,1711436585998450748),(201,9663946777),(205,9335174030109963845837),(210,80273610948643),(215,91819019944070),(216,94018043199622),(217,1540279456911474743),(218,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(228,194620672491619),(231,1540281106246066198),(232,1288079525166710798),(236,15200693644017212915800),(237,10846928735012546469894),(238,10847144907794660253702),(239,10847144912192706764806),(240,127008761233542),(241,15436406918),(245,1139539913509396685),(250,10551960980966120595481),(253,247615513981987629636415406086),(265,8043748772530420310151),(267,1135044009792250057),(268,10994736874783114616842),(269,10994736881380184383498),(271,11544125578),(272,15704883371),(273,15704875146),(283,14362542103),(285,98967925956662),(287,61661120465599488792330378),(317,4722789853673902391315),(321,11289668611578937106450),(322,1474739),(323,85768148836410),(324,12618036867212637823055),(328,1040449725315334286),(332,127243722429311588778786836),(338,1135044010866049236),(363,1288077325875019790),(374,1085470876638642321),(390,247614002861602096447494873094),(394,29922832695026112912244742),(395,14794739153262386675778),(402,130306826453197),(408,12027664488512367419398),(409,69823509840560302735933586),(410,12027736550504451858438),(413,2974031),(420,8560329705974331457736),(422,1035947225669755014),(425,129206643695786),(438,134704738697353),(442,29622150978320222617223190),(443,1247046469598402444111371694853481335094474440399318722874562088394824),(444,19940691831599649017217128282678812719),(446,1612416766616059942),(447,1062978720112394410),(448,12175256455500821782538),(449,12175328513094859710474),(450,12175328519691929477130),(461,8707921672962785788108),(462,8634062632476437233868),(479,108202698242201285848326219),(480,4722789847626051567654),(482,53199119357155448965939336),(486,16980541597),(487,139104865886413),(496,114912722862095),(500,927820695659610193),(508,12987016787981905813536),(509,262473514573395310948597170186),(514,131955422773392),(515,959381633421082768),(518,9298280541963685331113),(523,132502963167313),(526,12470404365078758055954),(528,1121523315976560841),(531,4464634545523806421080),(545,563016480183746616),(552,2213875031462281166870),(562,7933045819780329840787),(571,136353804386393),(577,1135044010798645417),(585,136354006221005),(586,508960090381549647),(587,136354006220952),(588,103915124400182),(594,9298280537014742220980),(605,1040449725315375251),(611,138553096110173),(619,138548935098401),(630,1612413468148555814),(638,1288077325875019802),(639,1884387),(640,1917155),(646,113652604392412726822567977),(647,2596448045819570120303248102850615),(656,12322934001327489499150),(663,61479310120979048118855463603131711554),(667,7627077366491404415415201427030088),(668,13282196222757367775272),(669,128646484713515),(680,9150666052579047956630),(682,5111781311226231937892171847663784),(685,2535600816102142132265419658395682),(686,576524530555273298),(688,136904701575337),(699,104575551798932480008347677),(704,130306356682952),(705,116009685147786),(706,114852675792886373519163437),(707,2454431560583041301546289728946210),(711,11544125595),(712,3624149009),(713,13429788193594314162220),(719,968387729405624455),(723,139101979771053),(725,9150666051479267508390),(736,13651712112014400438322),(744,1012721393541574235948188811274),(745,127008761258150),(746,136347831410742),(756,2268325381440556291276554453007227702965913564328879153162),(758,13724936103172250435636),(761,3394610777814538043406),(765,138554908500148),(767,15089733922307694616582),(768,138554908508349),(772,3367548648892260790728930442054176270729756678),(779,1121523865061097589),(781,1139543210634641553),(783,98967590600758),(784,9335169526511544508630),(793,11879637135),(794,1396148323836420134),(795,28455207006),(802,14351864145614343323654),(803,8486466158039661658246),(804,14499438098204019736582),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,229255959691314),(810,3449143),(811,3481969),(812,3514655),(813,3547451),(814,4722848418613416312911),(816,900812294585450633),(817,65288783476248604570755208),(818,1080977166776803382),(821,118211594018951),(822,1080930438069674038),(823,3383583),(827,1612347497450889254),(828,13208337187767973437478),(829,247605237042488134778759692312),(830,972895730300936330),(831,14794739135668052885538),(832,113253321924623),(833,28992077918),(834,188574029463602),(835,3186983),(838,139104596959411),(840,6937391252185562137352696987500616),(843,20335034462),(844,129758144512172),(845,128649303285803),(848,3187043),(849,1544767111539646486),(851,1400645325454360590),(854,3547447),(856,1121523863249158325),(859,3383611),(860,18136064235225958058344462),(864,262466865186225991416331493382),(866,1040450275608019079),(869,98967590600800),(870,3187015),(871,2028448957264014187361744988487686),(872,14647165200672710262850),(873,118207567044679),(874,3318099),(875,14942313105852063088706),(876,15052993570294320398402),(877,80273610948709),(879,1035908187906162790),(881,3187019),(884,2892111),(885,3481935),(886,3514703),(888,3187027),(890,1080944184179867760),(892,14698496147),(893,120410416038027),(894,3449175),(896,3514711),(898,918845935957803149),(899,9298240006267967209642),(900,2842911),(901,3514715),(902,2515266406971510306941989988876316),(904,702641815480746012),(906,1116991675178483832),(907,8671005660219421343883),(908,16979992749),(909,4722789854223926706202),(911,1116972981198831736),(914,981902930159517831),(915,2974055),(916,3449191),(917,932325396946477110),(920,101716369547318),(923,129207784521866),(924,2973999),(925,1040450824827379878),(926,3481963),(927,1040448076048335047),(932,657601420891447347),(933,1053922586415644778),(935,1085496716772876433),(936,12618554848790287417366),(937,129757607059595),(938,1135024761962668118),(939,13355924648408021327914),(940,1040455773166624934),(941,35062464555869065940647974),(942,35062833747485956266975279),(943,1103500670391722134),(948,1612416766884765734),(950,316950433453554850310979813432),(951,1040450275608486035),(952,563003285842886688),(953,1040449725651321031),(954,1040455773166624902),(955,1666395640378908759),(956,576509136654090295),(958,563016480183779388),(959,563003285842821152),(961,968388282986668167),(962,648580472641036335),(963,4722929496601989464156),(964,28186771550),(965,114363101438023),(966,13651113082135461191735),(967,623996742093032377856596467912),(971,9335169526508390088877),(972,916151799293568578047799943223),(988,684627416971264024),(1004,9298276004824792498293),(1005,1630433364417462314),(1019,977399330801049742),(1020,124806650757288),(1022,80273610948662),(1024,80273610948666),(1025,38690238422652149052342320),(1027,927821796849270862),(1029,9335016375533220200534),(1031,981864992377716826),(1033,128107534688406),(1034,76473708761179823231574216),(1035,70730683825120790760251596),(1037,8634058125577939419334),(1038,13060772240176380764199),(1040,129207314784410),(1042,1135006073687965820),(1044,127008760782983),(1045,128658363768967),(1046,13577853047339735679024),(1048,126450280030247),(1050,1121528813870399654),(1051,11585118260682304167978),(1052,623997044324500793410673049772),(1053,6641602578041531351174),(1054,129207784546474),(1055,113259361722383),(1127,79172421287985),(1128,61151870920151990288516444850930188331),(1129,85768014348315),(1130,119311240405195),(1131,113813011112078),(1132,1360113478899417105),(1133,4722789864668481716246),(1134,2941231),(1135,113643749955257346237980728),(1136,1288079525166710806),(1137,113260167282715),(1138,1058459725644046478),(1139,3449209),(1140,6443196443),(1141,11275657359),(1142,119311441690777),(1143,170161290407195015609613930756355599433762),(1144,126458467762203),(1145,9298240006267967250602),(1146,1085496717980573866),(1147,27717009502),(1148,28412966746644430125793294),(1149,1139544862251368652),(1150,4722911482202540408888),(1151,1670904189352116284),(1152,896308694488260742),(1153,4722803383716452892704),(1154,3481959),(1155,4722848424660931493926),(1156,71032878391039350506381512),(1157,129207314825423),(1158,9150666051479267770566),(1159,972895730972352647),(1160,977397681265098894),(1161,13577312604388730871887),(1162,1121530463204958380),(1163,116562259992721),(1164,3547423),(1165,1950110317845626894),(1166,11142297321521979711530),(1167,28723642462),(1168,2482463),(1169,4722789854223926706218),(1170,98967590600762),(1171,932355637073027214),(1172,9298244509318241452204),(1173,4722789864670293966862),(1174,810742502202212376),(1175,11142315338119512449038),(1176,7637848342013284106256),(1177,8043712770668483002454),(1178,14020088512500382261301),(1179,118211527385238),(1180,1364642366287462414),(1181,1288082823433101326),(1182,1080977166776803345),(1183,1139498677192310924),(1184,1134992874514653275),(1185,1121523864993988761),(1186,16980541613),(1187,3514721),(1188,1053941280395296874),(1189,37782510941179011878092822),(1190,707150362641645626),(1191,2892123),(1192,2842939),(1193,3416379),(1194,2580767),(1195,1134987379708313724),(1196,80273610948704),(1197,810742502403670154),(1198,1040449725382910154),(1199,120410416455834),(1200,3481903),(1201,1396217593001721878),(1202,2810143),(1203,28413003779752411122581526),(1204,2547999),(1205,16616688732438838669006218255830958086),(1206,927840490828922958),(1207,9150566928848098377817),(1208,4722789847626051534862),(1209,3547439),(1210,1396148323769171990),(1211,136353803870262),(1212,2892119),(1213,3416445),(1214,1121530462063755417),(1215,11548112178695171801122),(1216,14315123807345938333762),(1217,1139543212648366256),(1218,1414163272303042586),(1219,3416411),(1220,968388282987126926),(1221,16913465473),(1222,16644964481),(1223,827014676003563426205791600654),(1224,16644055094),(1225,936862535235272838),(1226,136901614207111),(1227,1035941169227751463),(1228,65894352951968873040011314),(1229,120410617798795),(1230,13208413754460270542886),(1231,8043753311868604825746),(1232,120410080518283),(1233,126451018653750),(1234,435806883542358030672054009992),(1235,136354877939814),(1236,28411527860064937077555214),(1237,118211795427475),(1238,9150670557827942449320),(1239,126454307012635),(1240,576512431497592846),(1241,129207314391179),(1242,132506990739641),(1243,1121528814205984944),(1244,129206173802669),(1245,1135039063399211180),(1246,131955691233424),(1247,1040445877024571527),(1248,94905289007684416478355482),(1249,3449203),(1250,6494024117452704669832),(1251,132502963200105),(1252,111610900471954),(1253,8080646800016091431062),(1254,54408008319304680359378960),(1255,1035947767102824487),(1256,136904768684185),(1257,4280086008654115258390),(1258,15200693644016407478328),(1259,113812742193233),(1260,6383294111765882896523),(1261,2028404384168011861222355525255174),(1262,2170465435547780508135207559380998),(1263,1139544861915447469),(1264,3416435),(1265,11142315338119445266446),(1266,977373487780929670),(1267,2941243),(1268,936862532081139847),(1269,1666400589724663858),(1270,231453774987314),(1271,1396148323836420118),(1272,136347495784491),(1273,11544125583),(1274,132505379938511),(1275,136905372663977),(1276,1058466322848465038),(1277,8892393606303452627088),(1278,129207784038539),(1279,139104395829436),(1280,1139543212648317098),(1281,104576031423286146071388186),(1282,1085484072456257681),(1283,13355929156955920621615),(1284,16980541501),(1285,139104597450987),(1286,8892398125847945208020),(1287,119857236893723),(1288,1666385743700254775),(1289,136355885293748),(1290,16617175577126854323326785609787523090),(1291,139104060022941),(1292,1117024664621293736),(1293,16980082805),(1294,9298212923638247186507),(1295,16980476085),(1296,3416427),(1297,1035926881885814886),(1298,134704537428114),(1299,16980082797),(1300,1053925882802675799),(1301,1044962122311188519),(1302,134704805863570),(1303,86446239585475346231984142),(1304,38690090763104775559356438),(1305,1135020363916157006),(1306,1058466323049865370),(1307,139104932765884),(1308,76171514199766512648708300),(1309,65289927187896921448718471),(1310,1040449725315760270),(1311,1121528813870399656),(1312,1630433370859986986),(1313,1085485721589465289),(1314,1085495067438088337),(1315,4612194984015730294826),(1316,9150670557827942711496),(1317,389312273369842050784399613063461024874510),(1318,38689094485802407912849427),(1319,8080646800015419990166),(1320,119311240364231),(1321,9187577558973267247304),(1322,136905573728361),(1323,139103993176252),(1324,120411087610058),(1325,14905496164052754554914),(1326,106389641527148872540094481),(1327,932353984919879819),(1328,968386083359498375),(1329,1058466322915647686),(1330,136905573990569),(1331,9664118799),(1332,1139543212648243404),(1333,968367938397724810),(1334,113256140496911),(1335,4722803383716721393696),(1336,4722789871818260496410),(1337,15828288317615749398550),(1338,11142081144891508072462),(1339,91282533492991351870316558),(1340,1292566082363932698),(1341,100949106390486919353589774),(1342,1053962723422486732),(1343,117653516017715),(1344,86441664500191848225308689),(1345,132506990739625),(1346,13356005721448725102666),(1347,1121528813870252208),(1348,122408351372412926619615298),(1349,123315045737123898500644930),(1350,10551960980964577091606),(1351,64987548258139110620332170),(1352,1040449725517127830),(1353,12765709902292852490266),(1354,871548477747684348346489184288),(1355,262466865186225991416331452422),(1356,7896156809390994923666),(1357,1292563883072307222),(1358,123617129618052973334986786),(1359,1040445877024596103),(1360,102157404975764845696868370),(1361,8671005660219488985293),(1362,1914089222441812010),(1363,1396163716999209010),(1364,27918336094),(1365,38690238350587407785787421),(1366,129207314800787),(1367,55616491349509745386070151),(1368,15200693646216236204092),(1369,4722789853673566847002),(1370,4722789852024635015190),(1371,118761685926023),(1372,114363102478471),(1373,120410886275274),(1374,932356186828890247),(1375,8080624277619236724887),(1376,1950088878576943126),(1377,8486475169637500305608),(1378,1058466322915647623),(1379,986402681496150155),(1380,117570471193471488425607174),(1381,1121523315976634537),(1382,132506990731433),(1383,1121530463808970936),(1384,7018295619367111311143578477707323),(1385,1414180314733232170),(1386,1085496717511073962),(1387,129207314825421),(1388,117570471175457089647689738),(1389,132506990280809),(1390,316941062064586814320378339350),(1391,963881376703537179),(1392,13724936103172250427444),(1393,12684976266),(1394,529877026720438436539031576626),(1395,203426094538802),(1396,4722789854223926747162),(1397,132505043869801),(1398,5838848023),(1399,132506722099345),(1400,11437526291494759424041),(1401,1040450275608510671),(1402,1121528814205984976),(1403,65288783422205408773849233),(1404,12175256455500821782571),(1406,14698102867),(1407,576512431497625622),(1408,9298244509316631068777),(1409,1040451375187288265),(1411,4722929496601049923644),(1414,114852675792873177769017395),(1418,1103511116020621519),(1419,118761685827607),(1422,129207314858189),(1423,2028466291749552967052931537059858),(1424,1044962122311327951),(1427,111838108835818465202454612),(1429,129207314800794),(1433,8486479672687237652682),(1434,9335174029561080512725),(1441,9335174029561348849864),(1445,2068998919981883390543564107759622),(1446,120410886234317),(1447,14698496027),(1448,1058466323519676623),(1451,9335174026811428798617),(1453,75264524642109967228846280),(1454,932356186828841099),(1455,139104865845460),(1457,14462706768234112671750),(1459,132506722107537),(1462,136903762043084),(1466,16980476061),(1469,127558852821031),(1474,118761685925911),(1476,1139543212648169617),(1479,981903480452710598),(1481,13466573562360965169186),(1483,1085494518957662409),(1484,1612347497450889286),(1485,70427898814747242860322966),(1488,8560329705974532849870),(1489,118761684885527),(1490,139104865845465),(1492,112443752373287389384835154),(1497,13652184952591946137650),(1498,14698102859),(1504,1121528814004502732),(1505,12322848430735546228806),(1506,67963555842068352477073370509482319890),(1507,1085496717980950733),(1510,851274898848587915),(1512,4722803383716721328160),(1516,1121515068766748853),(1517,127558852821160),(1519,9298280541962477666508),(1521,1121523315238314134),(1522,136905572950073),(1525,136903761952921),(1526,134704336044232),(1531,120410617389203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2202714 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bee12a8181056d 0x2bec0e981cd0629 0x2acc16c814b05d2 0x1ab44b9883704f6) (w 0xc5213dc6830cb6 0xadc15f8101020a 0x1a0c35681d50a1e 0x73431a450f84fa)) (q (w 0x7243918a9d0ca2 0x156457282e50a1e 0x1a0c3568809111a 0x9f413d8209041e) (w 0x143c10888908a1f 0x1d543cc827d04f6 0x211c44a87891386 0x18f40af885d105e))) (q (q (w 0x12da13dc8971116 0x4f404b887715a2 0x2b22287c14f1112 0x95c53a4755828e) (w 0xb3c322830b0c96 0x1f1408081050316 0x21c449d8189030a 0x192a3ccc809111a)) (q (w 0xba40e981cd0eaa 0x2acc16c883715f6 0x1a0c32d86ad12e6 0x192c14a8ae4906f) (w 0x94c0f681050eaa 0x1ab44b98635056e 0x202413e88370412 0x196c4c28871111a)))) (q (q (q (w 0x296c5d94a758d06 0x17a42ff864d0e46 0x143c53a81d503a6 0x247c3858985028e) (w 0x270c341865b0d5a 0x2244104820f0f12 0x18f413e88370422 0x143e438888d1012)) (q (w 0x98447285ad0ae9 0x68415c830b04da 0x21dc3d1863515a2 0x20c04b8089049a) (w 0xb9416a87e50f32 0x224428782e105d6 0x81c108820f0412 0x1c2c4b986ad106e))) (q (q (w 0x9f448f86830cb2 0x57c445863d04f6 0x211c404888d10e2 0x9ee42e8897105e) (w 0x25aa287c10115b1 0x82410781d3039a 0x1e6623e84f08bd3 0x224a491c2111245)) (q (w 0x2b842ee49839306 0x1d9c0e48a758bb2 0x192c32886a11593 0x193410781528d43) (w 0x17742f180c7083a 0x1b5455489e10bb2 0x15c513856682a7 0x1f9609f87e4944f))))) (q (q (q (q (w 0x67c3f24ad185f2 0xb043e28ad10616 0x260a3e2c2b50572 0x145412b85270a52) (w 0x1f9600a801d04a6 0x95412b81810f89 0x1f1610882dd049e 0x82415d87e513b5)) (q (w 0x2bc415882b7041e 0x2024446887105b2 0x1f14448827d03aa 0x254c4b986ad0e52) (w 0x2aa43418789149a 0xbcc40547c583aa 0xaec287864a8fcb 0x22344388635056e))) (q (q (w 0x202e13e8af11012 0x6ec0e485e50bb1 0x51c32649838e42 0x82440581d31306) (w 0x248c16c8af1041e 0x2784356827d130a 0x1f14554868312a6 0x2174404888d10e2)) (q (w 0x57c13d882f108e 0x1f1644588950c82 0xdcc1c9852110ed 0x81c4cc85791017) (w 0xb6415b81811122 0x13fc13e89851246 0x1a0c37689530d5a 0x142c0ea891f1552)))) (q (q (q (w 0x1944498643108e 0x1f942a2891493b7 0x10d450a47e585ee 0x13e42ec85dd052a) (w 0x266424e880b0af2 0xadc0c0825304b6 0x20244468635149a 0x278448f86ed0e36)) (q (w 0x224434186ad12e6 0xb6410482071246 0x9f43218aa912a6 0x234429389149017) (w 0x193431687470b3a 0x17742ef80cb0fca 0x202443884f90bb2 0x19444986430c3a))) (q (q (w 0x15ec41647479122 0x91c3a385710a3a 0x83c40581cb03a6 0x1d3444882d9040e) (w 0x248c38d895313c2 0x223c13e8aa911ee 0x57c423885d13b6 0x1944498643105e)) (q (w 0x1d1e445827b0f8a 0x1f16049808f0c99 0x1f961168209049d 0x25cc559818104a9) (w 0x83c287480b8d06 0x2bc415d864b1016 0x1ab43f28635056e 0x2254320868312e6)))))) (q (q (q (q (q (w 0x9f4404888d10e2 0x1d0c3668330905b 0x16f446883e507de 0xb124ccc6430a2a) (w 0x19fc30486b301ee 0x94c00a89990a5a 0x292a07bc29303aa 0x84407b82570492)) (q (w 0x1f9431a82b71016 0x25cc35687290e9a 0x1a0c3c488f70cb2 0x1944498643123e) (w 0x75413e882d0bfa 0x2174404888d10e2 0x9ec30e882f108e 0x3de3a3888b02be))) (q (q (w 0x57c445882d0e8d 0x20b642e8847105e 0x2666363814305dd 0x276e325867f0c8a) (w 0x8b44c1814b0c99 0x21c40c080c304a2 0x2aa44f08809111a 0x9f4559868312e6)) (q (w 0x2cac43b4a158c82 0x9440a780971112 0x107243bc13d045a 0x17740a281430bc6) (w 0x1b1c0e482ef0bb2 0x2a7433f86d50e46 0x2b7451888771306 0x20244468559142a)))) (q (q (q (w 0x25cc55489e10c3a 0x190413e8ab30d06 0x176c23c8aa08287 0x1bdc325829711fa) (w 0x24bc3278645045a 0x21c44f781810186 0x2aa44f08809111a 0x190434186ad12e6)) (q (w 0xdcc56f40c384fa 0xaec4ed82310ace 0x50c4488a270186 0x202444688711566) (w 0x2aa451082e10c3a 0x1942061c27d0c82 0x7242ed87230bca 0x27844c18153018e))) (q (q (w 0x260c32681891552 0x83c10482d5049a 0x73413e80c30422 0x19644f0882d03a6) (w 0x2254320891f1552 0x2174404888d10e2 0x57c13d882f108e 0x30e07b87471116)) (q (w 0x1d0a0a1c7231591 0x7b40f888d10a1e 0x84410781430ca2 0xac415b82931016) (w 0x202444688710fca 0x1ab44b98aa913c2 0x190c47b874d0d06 0xb3c0d1830a828b))))) (q (q (q (q (w 0x95c12e87a3046e 0x17fa0a9c18104a2 0x14e2363c80910e2 0x8c42dd85b906b2) (w 0x266418a4539845a 0x29d451385390cfe 0x1b1c39a87670286 0x2acc0a98add0526)) (q (w 0x18744238809111a 0x19444985fd05c2 0x1d34341897313c2 0x2aa45108a7f11ee) (w 0xa4c06389ee8287 0x176c0e487230c9e 0x82435082970bb2 0x7340a18211041e))) (q (q (w 0x1ab453f814503a6 0x21c4554868313c2 0x211c42e8809111a 0x17f43a3815f0c3a) (w 0x224c321882f01ee 0x222c13d80c300ca 0x3de49082508187 0x50e2bc8069096d)) (q (w 0x516119823d0ae9 0x172c2e685a51781 0x8f61ff8a0482a7 0x84416c427b82a6) (w 0x19fe5c985928b73 0x100629f84010b99 0x15a2222c4450bf1 0x1a8627d8aa91442)))) (q (q (q (w 0x2d0a363c09703a1 0x5e236ac5010842 0x20e42e4474780f2 0x1e8e2f087f48ecf) (w 0x1f9646684c11145 0x552404c5411489 0x9520aac0030cd2 0x13f2334c1871242)) (q (w 0x214a405c1091536 0x122416c84f0a7a 0xf943d7482f86de 0x22b241cc93d0f42) (w 0x130458348478c76 0x152c13585cc90e3 0x25c0c3487787fa 0x2256006895a9117))) (q (q (w 0x2f6a468c1d512e1 0x286c2ed492183e6 0x1c042508454927b 0x128648f8a6f15fe) (w 0x256e18f854f12d9 0x25c626784cb0db1 0x180a4ccc14f15fd 0x18624edc5090a0a)) (q (w 0x4244244a058a7a 0xe8c25548899112 0x12fc5548bd1130e 0x289e03c8176942b) (w 0x2736004800f1399 0x28c6002800702c1 0x5ca522c14f1081 0xbf45134a4b80f6))))))) (q (q (q (q (q (q (w 0x29360758172944f 0x5d253ac0e90261 0x201a53fc0e905f6 0x231254dc15902ae) (w 0x199c08549f193e2 0x199e13588088217 0x12a2353c6a7056d 0x1e620fdc4ab03f6)) (q (w 0x75433c44ab87c6 0x1e660f182048cf3 0x2026440857d1105 0x34004800f0e21) (w 0x123c07581349543 0x2400786f49593 0x10542ee4ad1801a 0x1dec0b24ad984fa))) (q (q (w 0x90449446b78d6e 0x130444f4add8b92 0x13fc47a4adf918e 0x2b9654982ee95c3) (w 0x1b3a4bfc97f0589 0x8445694b05881e 0x2c1e119889495a7 0x19da584c1910fbd)) (q (w 0xbdc3cb4b0b83aa 0x230c03288c4961f 0x65c3c94b11918e 0x65c3ce47938322) (w 0x190c31e88ca9627 0x21a410888c29633 0x2c8e0e8886c9637 0x1ae2592c09710b5)))) (q (q (q (w 0x1e1443446b98422 0x220c12e87a08f0b 0x2cb60c88a8c9653 0x6f2597c18f0fd1) (w 0x65c4a54b318732 0x11d407e84a0966f 0x34004880e81fb 0x6443da44a1801e)) (q (w 0x165456647b5832a 0x228c0a7886a9673 0x1efc240886a9677 0x9841368ad08903) (w 0x65c0ca8790967b 0x21e404687a48f23 0x2cfc12e8252967f 0x189a59fc8a10f4a))) (q (q (w 0x77a5a0c8871012 0x98418541df83ce 0xe4c39b41e78342 0xbd417884a09687) (w 0x236c4718afe968b 0x2c3e0e38b0e968f 0x1c5a5a4c5950d31 0xf94481471793fa)) (q (w 0x2c8e59188a496a7 0x22920f3c2f503cd 0x11a25aac86d029e 0x53c3ce4b5981ce) (w 0x61c0c180890f4a 0x126e18e849a96c3 0x12ca5b2c2f51799 0xd045ac44b382b2))))) (q (q (q (q (w 0x21b410888c696b3 0x2d761cb8b5c96d3 0x2bcc5818abf12b9 0x2c84073890d1432) (w 0x11a2073c5ab0682 0x2441d4abf8682 0x23dc4ea483b801a 0x2c940a7887893ab)) (q (w 0x2dae0c38183012e 0x27524efc2f713bd 0xd044884b6f8a52 0xa1e143885e96e3) (w 0x1d7e509875f0bf1 0xc2a509c1a102e9 0x217a5b9c19f16ca 0x1f9a0a0c7df0282))) (q (q (w 0x1e1a5bbca8d11c2 0x6c42bc4b798afa 0x24e649c825096fb 0x2172514ca291121) (w 0x1bd25bfc7bf08ea 0x2e0636f871f16de 0x296a040c2430101 0x99c59e4a5b834e)) (q (w 0x138e2718a7a967b 0x2c3a26dc4db1659 0x7142414a7b80ca 0x2a5626c8a948907) (w 0x1e5a255c6410955 0x139447c4797838e 0x17a60d585e889cb 0x14e233fc5070cfd)))) (q (q (q (w 0x6ac4b541b7836e 0x21c631e88708a73 0x24aa273c4e711b5 0x190454a48db89be) (w 0x12ae26c84aa91f3 0x85a26cc4df1405 0x1384540421786ca 0xdd626e837489c3)) (q (w 0x9ea26ec63b1005 0x1354438426584ca 0x7ee26f81fa84f7 0x392203c31b080d) (w 0x1eb2072c62f079e 0x13561088b1b04ba 0x2a3226fc2f10d95 0x9043834803831a))) (q (q (w 0x2174239886090e3 0x15562aa89ac90bb 0x1e4e3c98b2f0f4d 0x225e4588473112d) (w 0xc32495c8cf1159 0x1fa2186c513003e 0xc8458b418d831a 0x280e370833092d7)) (q (w 0x1d645ac81f901cd 0x4fc16d40e79642 0x11cc4564a8185d6 0x21aa449c8c91126) (w 0x65c52e485d90ba 0x2c3e0d88706952b 0x2e258bc3e509c5 0x9ea0b6c0bd02da)))))) (q (q (q (q (q (w 0x6740984b2d8bc2 0x6740b84b2f81c2 0x4d44f2813096b3 0x2e0e2368b8493cb) (w 0x6b60d581ad0bb9 0x292240ac815063d 0x206c1e983190762 0xc741fa8814970b)) (q (w 0x280411a8b48902b 0x1a3614f868c9403 0x191a5c3c9f507a5 0x2c12323c06b00c6) (w 0xff45634b058832 0x1cdc1a284fe958f 0x2e2e002839313f2 0xf62003c0070425))) (q (q (w 0x10ec1ce421380ce 0xd2e1b0834a971b 0x1dbc33e81b50eb1 0x2a0442d43618682) (w 0xe64258476f8fc6 0x98c44a4a8194fa 0x2e4e01585229723 0xe7a587c1bf161d)) (q (w 0x6d45874b95800a 0x1f744e08840961f 0x14f45d049c190a2 0x14740f9840c973b) (w 0x27aa0f9ca3f0a7a 0x85c5474a3f95fa 0xb40148468842f 0x57c0a784a8805b)))) (q (q (q (w 0x1f225cfc8e10e12 0x9523c8c7910326 0x1a5e0af81d50d2e 0x22825d0c08d0021) (w 0x29825d3c87907ca 0x4340994a61867e 0x255416f4bab81c2 0x21ec320888492ab)) (q (w 0x1b2c3208714975b 0x27c432088aa975f 0x2ec60af80010422 0x2ece45186411131) (w 0x2ede3d581d50f35 0x2ee643d863d110d 0x214a5ddc4f90e6d 0x22c25dec8bd03aa))) (q (q (w 0x29c2423cb19108e 0x9a45c84a7182be 0x28ce51988849633 0x60a35bc6b705b5) (w 0x57c0c3418382be 0x114e0af8452830f 0x13ca27bc15f09ed 0x57c0c244f382be)) (q (w 0x6260af8188830b 0x129a254c15f0951 0x57c27a44a782be 0x13c60af84f089eb) (w 0x116222bc15f08ad 0x57c22a445982be 0x12b60af84ac88ab 0xf221e3c15f078d))))) (q (q (q (q (w 0x57c1e543c982be 0x26c60af89b08797 0x29ba4d4c15f1351 0x57c52e4a6f82be) (w 0x110e0af844294bb 0x2ad2546c15f1519 0x57c47b4ab582be 0x23f60af88fc91ef)) (q (w 0x1e22341c15f0d05 0x57c554478982be 0x247e0af891e9553 0x2f1231bc15f0c6d) (w 0x57c5594b9182be 0x2bfe0af8afe9567 0x25dfc15f1785 0x57c348400182be))) (q (q (w 0x240e0af89028d23 0x241a2bbc15f0aed 0x57c2ae490782be 0x2f060af8bd08abb) (w 0x263a213c15f084d 0x57c3c3498f82be 0x28be0af8a2e8f0f 0x1c6a3bec15f0ef9)) (q (w 0x57c0fa471b82be 0x291e0af8a4683eb 0x1372491c15f1245 0x57c41b44dd82be) (w 0x1a860af86a0906f 0x23421e0c15f0781 0x57c50a48d182be 0x21e0af8086942b)))) (q (q (q (w 0x3f248dc15f1235 0x57c57440fd82be 0x24e60af893895d3 0x2de25b7c15f16dd) (w 0x57c3344b7982be 0x2e060af8b808cd3 0x2d825bbc15f16ed 0x57c4014b6182be)) (q (w 0x27560af89d49007 0x2daa5a3c15f168d 0x57c5554b6b82be 0x2d4e0af8b529557) (w 0x26624b3c15f12cd 0x57c445499982be 0x57e0af8a949117 0x27da54ac2c917b1))) (q (q (w 0x7142a582cd094a 0x1c0422b44a580ca 0x2f160ea86a69787 0x11620a9c26302a5) (w 0x2384469496592ca 0x22c0c341838306 0x2f261c3895c91a7 0xf22003c029000d)) (q (w 0x1cc0b9496b92d6 0x11ec23f86d89797 0x16ea23fc5ff08f7 0x1c4c3a684f5075a) (w 0x15245f643ad87d6 0xf225e7c6190c2a 0x12fc27a4bd1812e 0x204c2a94bd387be)))))))) (q (q (q (q (q (q (q (w 0x204e09f81848aa7 0x193a07ac0f50c9d 0x13d41e38a8b00ae 0x3de07b818697ab) (w 0x32e21980cb0d9d 0x2a42127c1e9049d 0x16644db4bd7884a 0x247c4a384f097b3)) (q (w 0x5e25eec64108e6 0x4f40c44be18162 0x2fa648c868297cf 0x14cc4774bed8312) (w 0x5cc09680be91df 0x15d25f8c07b17df 0x8445594bf38b36 0x13dc37483c897eb))) (q (q (w 0xe245f94bf987ca 0xd941af8a6297e7 0x2ff632180fc97f7 0x194246cc25d11b1) (w 0x10545384bff845a 0x1f6e27d87da9803 0x12b2601c5950c61 0x24145cc4c05882a)) (q (w 0x301e08484509733 0x1bba384c7090959 0x184040491b9236 0x27ba040c3d70172) (w 0x2bd4551496992d2 0x3c607889f5063e 0x2cca306c60d0c59 0x206c5b6834d172a)))) (q (q (q (w 0x75413e875a8c5b 0x8c411582dc8eb7 0x17c03683ba8457 0x1b627d875a80bf) (w 0xf1a118c3211455 0x12d41b9813d1236 0xdcc1e5481b8962 0x285e2d18a169237)) (q (w 0x28ae0a7870903a1 0x2102551c0890309 0x29de53b886511a2 0x60e5bb818310bd) (w 0xe6e2b783af0735 0x18da5bbc0e30275 0xc9c28846578cae 0x2e5620a8690864f))) (q (q (w 0x1162604c63b110d 0x194c55444598e02 0x302e04b81888ca7 0x1732606c3fd0b95) (w 0xffc05f4c0f8a82 0xa843584c1180f6 0x304e39e86368d63 0x15f431d88f71561)) (q (w 0x305601581e29563 0x1cfa60bc27f056d 0x245c1eb83d9070e 0x3066376891e8e7f) (w 0x147e28f863307b1 0x1e12319c373078d 0x1356129825509aa 0x31c21880530d9d))))) (q (q (q (q (w 0x1c2c50a857701b2 0x247c32c8185002a 0x29bc1ab813f15fe 0xe8c1c040d99782) (w 0x11bc23886d886af 0x2f0e5e1891e8aef 0x17843c34c1b8652 0xfb41f88980983b)) (q (w 0x12c44e484b487db 0x304e60985689393 0x222608a888908ad 0x307e450814f10d1) (w 0x2aca560cac10d05 0x1a8c22b4ab384fa 0x3c62cb80f08d47 0xc7c02283650171))) (q (q (w 0x18c411a8570808b 0x50e1c981428173 0x10a610c0970a41 0xc645304043833a) (w 0x24e6044893894c3 0x2f822a3c54706e1 0x294430c40b38166 0xf2a528c6130bde)) (q (w 0x2244d44be1812e 0x309624684689847 0x2fa01dc03b016d 0x148444340b78346) (w 0x1a1422a4c279162 0x1c161d987048d0b 0x1852614c203019d 0x15d2615c0cd145a)))) (q (q (q (w 0xfa44564c2d8722 0x7c418a43e99072 0x2fa65f481d09073 0x1e9c46787911845) (w 0x2ec432088609847 0x1945dc49f193e2 0x143234bad975a 0xf6c1d783d88c8f)) (q (w 0x302660488829763 0x30be3d386410f61 0x13ca49cc13f1271 0x11cc27b4c3188e6) (w 0x30d620f84b49867 0xc2a61bc2070cd1 0x30e60d182670596 0xeb24cdc99b1501))) (q (q (w 0x65407e43ad8c86 0x2a066048b4081fb 0x2aaa31dc63b16f1 0xc440654aab8c7a) (w 0x2d060ce8bf08197 0x2c12444c4491111 0xebc10b4b058622 0x2de631e8bd4842f)) (q (w 0x2fe25b7c63f16dd 0x18e460e4bd58c86 0x2d4e3218b528c73 0x225f8c19517f9) (w 0x19f25fcc2cb058e 0x20a41a0800516e2 0xf5a33ec7750eb2 0x16122c0c8d70b02)))))) (q (q (q (q (q (w 0x1ce412a458585d2 0x19c25b48d78ace 0x6343e44bfd80c6 0x1a34076418d8f6a) (w 0x1f1c07d884881db 0xb0407d8ab49813 0x5e260ec7c9115e 0x5760b0815d00ba)) (q (w 0x4dc09a81a30091 0xb840cf8174826f 0x21e40a7885a9877 0x307660e884a987b) (w 0x28be51781410309 0x229261fc06302c1 0x3ec57f4a1d943a 0x309a620c84b0f92))) (q (q (w 0x287644388cb143a 0x21e43d081970efd 0x65c1f38bc08eff 0x36626180d8984f) (w 0x168411e835d0805 0x612621c5c90b9a 0xcec1e34c458cb2 0x311e0868b2e8677)) (q (w 0x221a5d5c8ed1755 0x5740ba4c498982 0x3126624887882bb 0x1cba625c32908a5) (w 0x2682348c6910d9a 0xc8428a472f872a 0x15d42cd8b6c9343 0x12dc21d80691576)))) (q (q (q (w 0x15d2626c3990962 0xe342cd863115c6 0x3fc3e64ae3989a 0x1f366258455109e) (w 0x2a2a626c3e510d1 0x313e27984f707c6 0xcdc4fa82131485 0x290e2f08ab08427)) (q (w 0x1db2628c0390789 0x17342e585270af6 0x314e1bd83c68edb 0x315609c82a30265) (w 0x21a0a0ca0f0281 0x9a46074a0f8422 0x31661908bd098af 0x2522ca451091))) (q (q (w 0xc342884c5b8112 0xe8c1d58562861b 0x2e62ce80b88747 0xeae0418911107d) (w 0x14464db83b5150d 0x1e1a078c31d01e1 0x13ec43247878c7a 0x268c4284c5d90ce)) (q (w 0x317e23989029347 0x2fee5a88bfb063d 0x86a630c6ed0795 0xcb4367421b8d1e) (w 0x106c208875700aa 0x13641e583a306a2 0xdec629865d09f6 0x1c2c31b873d0dd6))))) (q (q (q (q (w 0x14a4585432d923e 0x1046101882e8747 0x2f7220dc5e10f19 0xbac3be44d98982) (w 0x10540a784ac8cbb 0x16f632b85bc8d9f 0x140c44d87771119 0x2243d746578a12)) (q (w 0x247c4818a728eaf 0x22fc61988a88eef 0xa44f4478d911e 0x190431e8b10905f) (w 0x132423c8494911b 0x147410085aa911f 0xdbc1018556917f 0x27a636b898286df))) (q (q (w 0x1c4c27885b30c71 0xba43ef44f191ee 0x16cc31182930ca2 0x16ce0f887d70fd6) (w 0x188c2dd829317fd 0x156c146898294e7 0x16cc539857d0b16 0x7c42998a8b1512)) (q (w 0x1f5c3f584270c06 0x1d3426485e10fc2 0x270c47b877b0ed6 0x1f722d9c63f0f12) (w 0x29cc2c58a9d953a 0x11f42748a8b0a1a 0x1d343b5877b0b66 0x1f843eb87eb11ee)))) (q (q (q (w 0x2a72286c5e10c7e 0x1f5c3f587df05d2 0x29ce22187f28b67 0x27ac15980c70839) (w 0x8b4328828f0fba 0x2c9c0e48ab109ba 0x1a0c3c486ad1386 0x1dac30288df0a6a)) (q (w 0x260439086f111ee 0x11f42748a8b1512 0x13342868a7308e6 0x1f5c3f589410992) (w 0x178430e863f0fc2 0x260a26ec7e90fe6 0x237c29a855b051e 0x162c2f0863f0c0a))) (q (q (w 0x162436c86d70b66 0x1e243be86391386 0x18fc3f087d70fd6 0x23dc3b585e10c76) (w 0x1fcc31f847908fa 0x762147c4dd0fd2 0x137414788f709e2 0x1fcc2f0863f0fd2)) (q (w 0xa3e1a0852283b3 0x20d226ec8710ae1 0x167a278c83b0ff2 0x1d643ba88eb005e) (w 0xd045d8831e8a1b 0x16264a784a68a6b 0x16ce17882f5001d 0x148231cc1431685))))))) (q (q (q (q (q (q (w 0x31c256463b976a 0x247c385814915fe 0x18fe0ce8bee818f 0x2a4a07bc20701ed) (w 0x3d423d46f186e6 0x11ee0a7818881eb 0x1b4413c84130bb9 0x19fc3a187450c8a)) (q (w 0x8bc0f785b50b26 0xf041aa80530032 0x1a0c4b9867704aa 0x2aa44f08637120a) (w 0x8be27d8c13074e 0x2ea2109c31b0425 0x25ac46942798eca 0x12fc4c0408b8116))) (q (q (w 0x84441b43c1897a 0x1bc10388368827 0x1f2c20987cf0732 0x1e221ccc7b70f82) (w 0xe644fe84f913da 0x1f5431e84130f9e 0x12d4205827d127e 0x1f043db807302b2)) (q (w 0x1efc3dd87bd0f96 0x1f4c4108b6c8733 0x19ac016840b13d6 0x28c2128a348b27) (w 0x12d22c9c5930f72 0xec547467f884a 0x13e439b8821042e 0x102c4f585dd0fa6)))) (q (q (q (w 0x2cac33f87b9096a 0x1ef43df827d0b26 0x2f3c383403b8faa 0x1f4c27c8489132a) (w 0x107c4f585dd063e 0x1ef413e87d50816 0x1ee210bc4b50f7e 0x1e403d82170cfe)) (q (w 0x1e244e183990076 0x1f2c13e8837040e 0x1edc3e087bf0f76 0xee3de87d50c7a) (w 0x11ac190891b0961 0x1f0c04b8bed01e6 0x85e3dd866b1716 0x102c2578bbb0bb9))) (q (q (w 0x4f40ab87b9042e 0x1e2437689c30076 0x1efc3de827d123e 0xee3ea863d0732) (w 0x1f3c10bc27d0825 0x1edc3ea803b0c7a 0x1eec3de87cb0f82 0x4f4559403b8f7e)) (q (w 0x1cf42b38373096e 0x1943e844898c6e 0x164e32086430fa6 0x1f0a244c2110911) (w 0x1cdc31c83731842 0x1bb44e185d909f2 0x9f43dd891f0f12 0x12243e785950fa2))))) (q (q (q (q (w 0x18bc2bd85df0b26 0xe6401d82f90c62 0x1eec3df818d0f22 0xee0c587bd0f92) (w 0xe6631e85930fa9 0x432188311845 0x214c5de86a68913 0x122600084890eae)) (q (w 0x164e42986431095 0x22ba1ccc3990f91 0xab2335c7b1032e 0x190c44c42ad8592) (w 0x190427b467f9142 0x1f2407f87508da3 0x2c6c321869a8e0f 0x1a6e00089f100ca))) (q (q (w 0x1d0e45586431119 0x1a6c430863d16d1 0x209234dc7430422 0x23023a2c6cb0c7a) (w 0x7ca3a8c8a90c7a 0x18f43d347b98a02 0x237458547bb8f66 0x18f442b47c1923a)) (q (w 0x29543e048359096 0x2236084883490e3 0x2b3c3a888711069 0x262c3a282c9053e) (w 0x234e131826904ae 0x234c131826901d9 0x20fa076c69b0e86 0x211a469c08307b2)))) (q (q (q (w 0x63c49c40ed81da 0x18bc14f8284831f 0x255451740ed81da 0x1a34142429f8282) (w 0xa6e14d82848d1b 0x12344be80dd08cd 0x3ec08483990186 0x1ee43a88bc501e6)) (q (w 0x211c138869b0536 0x37634688351316 0x75428a87270acd 0x149c3a8832106e6) (w 0x2a1c1ec83d70af6 0x1eec1fe8c0d15de 0x20c04b80891772 0x1d0c4c5883501ba))) (q (q (w 0x1a34076869b108e 0x37414e828481bb 0x3034120874481bb 0x2ee43dd826d10ee) (w 0x3b64c580970112 0x9c6430864110d5 0xa16430863d10d9 0x1ab432d8afb05bd)) (q (w 0x271c2b2429b92e6 0xa6c39687410cee 0x1a6c27d828504fa 0xa6e41a81d50e86) (w 0xa763fa863d0fd1 0xe643c880fb1351 0xab42ef806c8c83 0x63c14e864101d2)))))) (q (q (q (q (q (w 0x1eec3a28089050a 0x95c134826d04c6 0x37434d81d50536 0x1b641a898b0e86) (w 0x63417a840d0e89 0x1b40ea80ed0cd2 0x1a6c4c587b90ea2 0x37641a839901f6)) (q (w 0xa7409f8a7903e9 0xb8441a82f1050a 0x19a41368790831f 0x3ec0c780ed01ba) (w 0x1d4403681d50732 0x1a6c4c588350f72 0x30c09f8c0681bb 0xbc4142897d053a))) (q (q (w 0xb3c17081d50552 0x1ee43a8806d01ba 0x2b7206ec98b106a 0x1a5439483030ed2) (w 0x1b406e80ed04aa 0x262c3dc875103aa 0x1b634d88350e86 0xc7c17985f50c5d)) (q (w 0x1942d185a1175e 0x287c11c8bae81bb 0x3b603286310b96 0xce42e685010a3d) (w 0x315c07680dd0a7e 0x9a43ed80ec831f 0x14543c588d681db 0x17342e585270af6)))) (q (q (q (w 0x1a54510872901da 0x269c0ea82550d26 0x26443a1869b031e 0x3b65d6806d00ca) (w 0x2a0c11cca1f175d 0x1594293857b14f6 0x288439484fb1616 0x75412a86930d2a)) (q (w 0x26443a1869b134e 0x1b40328c2f0112 0x19456682388537 0x9f45bd86a68473) (w 0x2c84061810904e2 0x140453d82390b7e 0x3b414d89910d36 0x1b40328c2f0112))) (q (q (w 0x1e4c14f429b975a 0x8e606e8238853f 0x177c3ae818f134d 0xff44c887430c5e) (w 0x9b460682710af6 0x1b41798065175a 0x684040418f8536 0x80c0768083017a)) (q (w 0xff42d1818f175e 0xa6c1368aef181a 0x2065d6806d00ca 0x9f433b89e705b1) (w 0x2eba076c27105c2 0x3b20c7c2f705e6 0x149c4d3863103aa 0x1944c88a83159a))))) (q (q (q (q (w 0x3b63a1806d0d36 0xf2214dc33b0acd 0xf7404b86b90462 0x13ec4d38541181e) (w 0x1af4375873d0aca 0xb84138827d05b2 0x8c613480651322 0x10f407d8be70971)) (q (w 0x30e431789190732 0x310c1e484070dde 0x1944c883bd0642 0x1ce42b2427184d2) (w 0xab60ea84fb04aa 0xdcc1bd82711765 0x146c1ee80650536 0xab44d38541181e))) (q (q (w 0x15ec2808231012e 0x20434d826901da 0x1b403289910e86 0x63c06e863081db) (w 0x2f6c4d340dd80ca 0x1a6c4c882ad0a02 0x1b407680650e86 0x1b407680dd06ce)) (q (w 0x1a6c15689a681bb 0x1b403289910e86 0x159427c8bda8463 0x95c12886931442) (w 0x1d0c34d853f0b9a 0x37611880dd01da 0x3b40368a7b0471 0x18c206ec23101ba)))) (q (q (q (w 0x15ec032818f831e 0x3b4040809701ba 0x190c430406d80da 0x190c3f4408190d2) (w 0x190c36540dd8fe2 0xbcc06440ed95a2 0x1e9c32187568193 0x177c43842318112)) (q (w 0x16c41bc875b0572 0x28842b48565061e 0x13ec3e086930a0a 0x22f211cc5fd123a) (w 0x1472138c8a90c86 0x190c441429b9242 0x169c07642ad90f6 0x14742e98545063e))) (q (q (w 0x8c424486690396 0x32434d8a370342 0x2552187c18b00da 0xc3c06e81f5027e) (w 0x140434d811901f6 0xc3e036808104fa 0x8c409f89551025 0xe640cf81a301ba)) (q (w 0x9f434d818b061e 0x3b2187c06d0102 0x9c414d85450e32 0x32434d82570472) (w 0x8e603680810a02 0x4f449f82430c61 0x254c0fa82df01ba 0x27bc35586a50cb2))))))))) (q (q (q (q (q (q (q (q (w 0xb3c076839901f6 0x8e418582b9059a 0x32434d827d061e 0x8e63a1806d0102) (w 0x8e414dc06d0b25 0xc845a688888473 0x2fac28d83490186 0x15142368491091a)) (q (w 0x1704585430f9596 0xe64187827109f6 0x196438089c303ea 0x1af435f86bb120a) (w 0xb34280827d05b2 0x1d0c04080ed01ba 0xbdc170806d0d36 0xa6c11c82f905e6))) (q (q (w 0x1b4423806d131a 0xb8c13b82da80db 0x19e412b84168473 0x1bac482825309c6) (w 0x75438186ff12e6 0x71c27f86988537 0xc2c11a8ae0861f 0x194187874504c6)) (q (w 0x8d650289f700da 0xcee3a28a95063d 0x152411a85990b2e 0x8d6036806513ee) (w 0x18a407681ff0615 0xd26423806d0b3a 0xbdc17c8c2901d9 0x17c42f783490c62)))) (q (q (q (w 0x274430a8235108e 0xdd433f4235859e 0x1a6427c8ae304fa 0x164c084808108da) (w 0x2fac2cd848d0186 0x18c21a4c84700da 0x2fac2cd834905ee 0xd2611a806d108e)) (q (w 0xa6e194829b08ad 0x81c13e8179053d 0xc2c13683531576 0xaac35883b700da) (w 0x20d40e38699122a 0x3c45dc8097050a 0x165c57a853d00ca 0x2c641a9429f80da))) (q (q (w 0x2bd446a89b7053e 0x2ee404b829b0ea2 0x2fac084859701e2 0x30c1a48065106a) (w 0x8d4236848d091e 0x1d4211ac2cf00da 0x14444b38bb90652 0x22345f5813f01e2)) (q (w 0x1b40328285053a 0x8d40cf83090316 0x3c624680c308da 0x1b40788b57108d) (w 0x3b2078c235060a 0x20f42ce831f0a9e 0x176410384f90ae2 0x9f44a989e105be))))) (q (q (q (q (w 0x17bc09f88130ce2 0x20411880dd0066 0x62c0368593108e 0x274411a819f0346) (w 0xb3c07886150bbe 0x20f447a833a8463 0x144c12a84f9040e 0x19cc33a872912c2)) (q (w 0x1d44044881303aa 0x20d414287bb053a 0x1944fb8a050a92 0x3c44e885270462) (w 0x8d40c581a3033e 0x2f7a078c06d059e 0x2eb2118c065152a 0x22404b87bb07fa))) (q (q (w 0x241427688f4846b 0xadc5e286a9040e 0x9f414dc1d500da 0x17243a88527046a) (w 0x98c2cc89b70b96 0x27dc03682310e8a 0x19441a80fb050a 0x15d2118c0f10732)) (q (w 0xebc11a8193186e 0xc3c3a2815304ca 0x3ec4fb850b03aa 0x3c41cc8065106a) (w 0x1b41188597063a 0x1d4429e82a48327 0x194118831d0326 0xae427c89d28327)))) (q (q (q (w 0x184430c8bdb0bbe 0xc0430642318ac2 0x3b417b8a5684cb 0x15842cd82650066) (w 0x1b4040827d0462 0x3c41cc80fb108e 0x3b2019c1930b26 0xc7c2f78a9513be)) (q (w 0x9f411880330a86 0x204423806d0ac2 0xe640c9859301f6 0xb24076403381e2) (w 0x1b44ef861514ca 0x2e44ad4231908e 0x19e433f8b1d1216 0x102c23180c3082a))) (q (q (w 0x145427c83210bb6 0x1a9448289e10a26 0x3ec03682b70d52 0x75459a80f10732) (w 0x177c2c9803304e2 0x64c42382310be2 0x2e407642658a4e 0x9f41328619059a)) (q (w 0xcc11885f109fe 0x64c2c988470102 0x1674318403380da 0x211c03680ed05ee) (w 0x1d8448c88028173 0x13e417c85d901ba 0x211c03686990c62 0x164c040827d01f6)))))) (q (q (q (q (q (w 0xdd455d867e81db 0x30c03684f90ad6 0x102c48582ac8327 0x115c0d9867f0652) (w 0xadc3558701039e 0x64c28d827103aa 0x166c5b68a510186 0x1104305827d01da)) (q (w 0x3ec040846d0bbe 0x70c07883990b26 0x211c06480b9059a 0x1142076c06d0066) (w 0x9c406e81d5027e 0x18bc2a282e105f2 0x2e416680ed0c26 0x211c04080fb0192))) (q (q (w 0x20607883990b26 0x2424452863d0e0d 0x1c0433c81cf175a 0xadc35486ab120a) (w 0x149c1b585bf03aa 0xb2456786130ea2 0x11b4252827d0e8a 0x19441a80fb050a)) (q (w 0x30c2cc80f10732 0x204019859716da 0xbb43c840b980da 0x9b460640c98316) (w 0x3b64da861281bb 0x8cc14d82350b95 0x13fc2b8869904fa 0x3b4293853d0ea2)))) (q (q (q (w 0x3ec142806d0172 0xe640408065106a 0x3dc2ba40b981e2 0xc0c46a82350192) (w 0x1b42e485c704ae 0x3b61cc883501f6 0x72c0ea85230ea1 0xd7c06488d31352)) (q (w 0x95c181826d0b86 0x16642cb8767063e 0x183c220860b01da 0x19441a80fb0172) (w 0x3c41cc80330102 0x25c23d403380da 0x165459c818e8103 0xcc4c6806d1316))) (q (q (w 0x262c601898c8173 0x1b4500806d0066 0x13fc019898b131a 0x247a019c0010172) (w 0x1dec586406d988a 0xcc47b871b14e2 0xcc04b806c8173 0x5dc10e816080db)) (q (w 0x139a076c0d1048a 0xcc2de40f18066 0x5e41db807e81ef 0x4d20c7c2a30542) (w 0x198c07483690cc2 0x30642714193838a 0x69c35342318066 0xf1a0d5c1a90356))))) (q (q (q (q (w 0xe542594233963e 0x9965d08806846b 0x2acc13e824d1581 0x123409a42718066) (w 0x3ec06187c301d2 0xb62142c0f30212 0x93439a864b036e 0x17fc3aa81e903aa)) (q (w 0xa1413889ef056e 0x21bc43e88051106 0x17f414580970126 0x1d34340827d0592) (w 0x1e2432a8b2511ee 0x6de01986830cb6 0x4242f8897d0185 0x7d413888870f86))) (q (q (w 0x9f43f188e30ede 0x6dc04b8681164a 0x247c34186590cb6 0x2d1a0dbc0330592) (w 0x68c04b87c301f6 0x1a040db818b0342 0x18620dbc03304da 0x6dc41f41f586fa)) (q (w 0xa1601984f6836f 0x181a14dc03309e5 0xcc301429d8066 0xa860198604853f) (w 0x16da151c0330b75 0xcc31342a58066 0xb7e0198622855b 0x1892176c03309e9)))) (q (q (q (w 0xcc4d843058066 0xcee0198a6e8613 0x1de21a4c0331569 0xcc47b43678066) (w 0xdd601988fc86d3 0x1a0a1bcc0330a6d 0xcc3c4437b8066 0xe660198aa886fb)) (q (w 0x18da203c033123d 0xcc57f440d8066 0x11460198902882f 0x1572244c033120d) (w 0xcc5e044918066 0x12e6019871a8967 0x248a271c03311b5 0xcc41b44e78066))) (q (q (w 0x13ce01986a089db 0x234227ac03313b5 0xcc50a44f78066 0x21e01980868a23) (w 0x2ba207ec03301f9 0xcc5c045138066 0x147e01989d48a37 0x1a5a29bc0331331)) (q (w 0xcc538453f8066 0x15160198bd28a87 0x29da2a4c0331801 0xcc559455d8066) (w 0x164e0198c1a8acb 0x3622cac0331825 0xcc61840d98066 0x168e0198bec8b3b))))))) (q (q (q (q (q (q (w 0x194a2d3c0331785 0xcc2c245b18066 0x16de019876c8b0b 0x30722ddc03317e9) (w 0xcc5f445bd8066 0x17060198c4e8b7f 0x283a2e1c0331881 0xcc3c645c78066)) (q (w 0xcb6019832c8be3 0x1dda2fac033184d 0xcc06346038066 0x18160198c5e818f) (w 0x104a117c033045d 0xcc10b44138066 0x85e41f84d48067 0x159226ac2eb0a25))) (q (q (w 0x4f42894607827a 0x103427d8aa48c17 0x226423988a28c1b 0x24cc5cc840c8c27) (w 0x2192311c321113e 0x5da312c8670912 0x19da0b0c0d102c2 0x20c4eb46278a52)) (q (w 0x219458588408c53 0x2d4c42d463790ce 0xd2231ec86910c2 0x6443f7464184fa) (w 0x194e13e85ba8c87 0x198617c87470e61 0x1c2c4a384ab03f5 0x64419d41fb880e)))) (q (q (q (w 0x19a60cc8aaa8957 0xf6233acb531089 0x21143cd83410e56 0x19e61ee8b5307e6) (w 0xefa24dc3190935 0x8342f283570b0e 0x18345938563042a 0x1ca43fd884f1346)) (q (w 0x103439e837d1386 0x260437183170de6 0x8362ac8843109a 0x21141abcb5310a5) (w 0x8345908b97077f 0x114422485590a02 0x17961b5834f08da 0x21445348a63077d))) (q (q (w 0x11441ee835f0bca 0xefa1afc84908da 0xefe2368b5114d2 0x23ec2b18c571345) (w 0xdcc30f83bf10a2 0x18bc4a284b105e6 0xd7c18f8441083e 0x21245d2857b0936)) (q (w 0x130c26784cb07ba 0xcec228873d10ae 0x11b442a840d0cd2 0x212c0cc81191082) (w 0x102c5d4435f8fba 0x25742588ae31346 0x211418b83870ec6 0x21244298b5307de))))) (q (q (q (q (w 0x130c26583dd00ca 0xcec22889c310ae 0x210c426837d0cd2 0x1f74425819908da) (w 0xd7c5b683a10bfa 0xd7e268865c8333 0x8321dfc1910535 0x644228867907de)) (q (w 0x166c1d888510df2 0xf3c4298ba50af6 0xefc26184cb1092 0xda4389835f10ae) (w 0x23b424683a110aa 0x210442581990f7a 0x6663ee846d0892 0x8ec1028c150089))) (q (q (w 0x287c210860f0c3e 0x14042d4870516be 0x110418f836b06da 0x8dc20b404591f6) (w 0x71c2fc8beb027e 0x23ec2208abb008a 0x21143cd8b4d17f6 0x21242d78b5314ba)) (q (w 0x210423687dd0986 0x14ec00040458332 0x15ec42883730ace 0x83452c8aba841b) (w 0x2e940cc840d0e7a 0x214c032862100ca 0x130c4248199008a 0x2e3453e40458fba)))) (q (q (q (w 0x1141b487128333 0x12aa022c7dd0322 0x212c02287dd08da 0x212c0c88aaa808b) (w 0x11442b87dd08da 0x836025830a808b 0x73c1afc6fd06f9 0x14e0298c0486d7)) (q (w 0x6543de82cf0419 0xbe40b2885686db 0xb9433d43b185c2 0x1df414f81f105d2) (w 0x1fec42685d50886 0x19821dfc85508da 0x1e6c42b820d025e 0x6540cb87bd077e))) (q (q (w 0x114236833b0762 0x1dec3b588551096 0x286c1ba43b186d2 0x11b417c820d0572) (w 0x162c13b89e8877f 0x156c2138a430a66 0xb7c2bd8a8310a6 0x213410682e10932)) (q (w 0x7c429388430ff6 0x1334264829f0572 0xefc42b85d50886 0x212c022846d0762) (w 0xda43bd876b10aa 0xec6420837d1386 0xf745a985cb10a5 0x12ae236884b08a2)))))) (q (q (q (q (q (w 0x30c2418231109d 0xf7448b83e1108a 0x1234247807b016e 0x126402082f917d6) (w 0x2122118c2cf0616 0xc7c1d784b704f6 0x5a40b780eb016e 0x299409d854f0bbe)) (q (w 0x215c02082310c32 0x6443ee82f90932 0x62c167830b05c2 0xb1c22286608463) (w 0xbe41b6820d0c5e 0x65c3ee87bd0f36 0x62c4258191032a 0x1f740c8884a84f7))) (q (q (w 0xf860ca884a86db 0x8ea222c5910f35 0x12c05e448f81d2 0x5bc185404b8316) (w 0x12d2261c36d0316 0x10ec424830b02d6 0x30c42a831f09b2 0x4ec4768beb06ca)) (q (w 0x215c0c5884b0986 0xdb41db83dd04f6 0xbc411d44cb8162 0x123c1b680b3099f) (w 0x62c02584cb016a 0xec409c404b86da 0x2122059c18b0052 0x1ff403384b7165a)))) (q (q (q (w 0xb840b488550166 0x215c070830b0462 0x212c02580ad04f6 0x1ff2056c18b06da) (w 0x2ce03180d50052 0x132c05681730262 0x2b6025836d0316 0x62c05f84cf16b1)) (q (w 0x62c1d844cb86da 0x212c26580ab0462 0x4ec05687fd01aa 0x12c0c581310052) (w 0x1cc03181728463 0x12c1b6818b0462 0x62c26180be8097 0xdb2056c04b015a))) (q (q (w 0x12e02580ad091e 0x62c165849902f1 0x1cc403c812f06da 0x1cc2056c04b06da) (w 0x8c6025836d00f2 0x126405a80b302e1 0x62c16382cb0476 0x8c4025812106da)) (q (w 0x96c26688ee8167 0x223c5ee851f06ea 0x210c3fd884d00b2 0x30c4bb827b10ae) (w 0x215415c802d104e 0x12c3988225059e 0x212c05a808307ba 0x245c422823d10a6))))) (q (q (q (q (w 0x8c462a823b017e 0x62c059813301d6 0x5da02cc36d015a 0x2d402c87fd00c6) (w 0x384165823b0932 0x8c4059813318aa 0xdb40c5804b015a 0x10424c836c8097)) (q (w 0x8ec18540598096 0xdb40c580e90256 0x2bc398830a815b 0x164056817900f2) (w 0x11141b6818b0096 0x16629380f68097 0x12e02583e10f79 0x8da056c0830611))) (q (q (w 0x16c2059c0f3157e 0xbf43cb40f784fa 0x8ee04484f68463 0xac21b6c58d0559) (w 0x212200dc2b30036 0x2f2158c8410b7e 0xe409d42b38146 0xb2c00643e197f2)) (q (w 0x6443884445858e 0x65c008448f92b2 0x11cc5b744c392b2 0x143b981e08997) (w 0x134613885a2899f 0x226226cc6ad06f5 0x94a28fc7e70322 0x143c32581cd04b6)))) (q (q (q (w 0x83c268825b82fe 0x15944b982e705c6 0x4fc419837b0a26 0x229c43a88ad10c2) (w 0xb8e13d81911022 0xa4c177822d04a1 0x296c2ec454f85aa 0x139c104855b8392)) (q (w 0x1c84364854f05b2 0x51c0ea81d30c9a 0xd2415b814b02fa 0x1ab44b9827d09a2) (w 0xdf44e1837b0cb6 0x18d440e85d88a9f 0x96c3908293052e 0x1594104820f0c9a))) (q (q (w 0x4040bd85bb0a26 0x1ab44e1854f020a 0x9f41bd837d12e6 0x1f7c3f880010a9f) (w 0xb8c3eb87eb0fc2 0x1ff213dc27b0c3a 0xb8e55c872f0df2 0xb8a2b3c387008a)) (q (w 0xb8e022838707ea 0x21542ea8b01053d 0x239c30e846d16da 0x14ec279458b86fa) (w 0x213c2c58b3306e6 0x16361718bfb10a2 0x1b5c2c8c73306f1 0x1324473829f06b2)))))))) (q (q (q (q (q (q (q (w 0xcec1be84510752 0x142c0f988550baa 0x11b40258843109a 0x1404429861d1096) (w 0x16ee1ee845083e7 0xb8c5fd81f30b1a 0x212c236804b10a6 0x11b402585ba85c7)) (q (w 0x2fdc3fe458d9096 0xfcc3cd858d153e 0xc7c21d823508a2 0x12c236884b008a) (w 0x158c10a83808bcb 0x179442789a30c1a 0x21442be849d1082 0x1b8c1cc8a2117f6))) (q (q (w 0xea426483ef1302 0x11b402584510676 0x210c426884b077a 0x183457c8562842b) (w 0x15f4428884f1346 0x28e44c088530dc6 0x213418d834f0842 0x2144422861d1086)) (q (w 0xb8c41345638a02 0x21145fd8563042a 0xe6451084510752 0x1dc4424833b0992) (w 0x856025846d1096 0x30c42782370b25 0x9b4543456388da 0x2fac5b6858d0ac6)))) (q (q (q (w 0xf9c3cd83e510a6 0x11b40258451042a 0x103c38642159096 0x213442787cd0512) (w 0x29a42808b9d1086 0xef41f283e310a6 0x212c022816308da 0x2db40618beb0752)) (q (w 0x19442b428990ae 0x3f44244563842a 0x158c36a85e597f6 0x2fac3de8b6d0186) (w 0x854144884510ae 0xcec228837d0dfa 0x158e025846d1096 0x1ef45b685e50185))) (q (q (w 0x854144884517d6 0xcec228837d0dfa 0x1796025846d1096 0x1242307c49d0c59) (w 0x9e2310c40f0872 0x188438686d7082a 0x21341f785e51346 0xea402281631086)) (q (w 0x11b402584510676 0x17f41be89c31096 0x158c10a8b6d0186 0xc9e1ac832684f3) (w 0x183c4d186210e1a 0x213c13c885314d2 0x215c14488450ac6 0x21345b680c3042a))))) (q (q (q (q (w 0x163402281631086 0x12c228833b0752 0x1ca437e884b08da 0x1614141421586fa) (w 0xa7c14684190b0e 0x110c34f84910bb2 0xc9c38686d70baa 0x213442789a30c42)) (q (w 0x1140b188430ff6 0x12c228833b0752 0x1ca4473884b08da 0xe644bd837d1386) (w 0xb0a13cc85110aa 0x1ccc1bc8a430526 0xd640f886d70d6a 0x13242ea8443053e))) (q (q (w 0x212c2368843109a 0x30a0f8c8550752 0x142c4228817172a 0x19f40614283893a) (w 0xc742858845172a 0x168457a83ce8513 0x1b3414483e510a6 0x213426083c110ae)) (q (w 0xdf437e85011086 0x212c19d845107ba 0xf3a144c04b08da 0x7cc42b419b8336) (w 0x214c22883dd0336 0x11b4425804b16a6 0x2a242ea8590851b 0xb0e42a8843109a)))) (q (q (q (w 0x10bc18f8b970331 0xa3410a82c30e1a 0x21341de850b0a02 0x1140b188491086) (w 0xcec1d4837d11ce 0x12c2288b5310a6 0x14320ccc84b08da 0x7e6590875903f2)) (q (w 0x10e4219869106f1 0x26043668282864f 0x7e406183270e1a 0x163447386fd0752) (w 0x140419d837d08a2 0x142c236861d14d2 0x58c0258843109a 0x16bc422884b008a))) (q (q (w 0xdf447382c283f3 0x16bc0fc88570676 0x212c025850b08da 0x46424b41f990aa) (w 0x21442808b2103e2 0x212414f8bfb0a4e 0x211428587710baa 0x11b402584510676)) (q (w 0x21541be88e71096 0x6741df4283842a 0x11441f9879b092e 0x214c42a8857008a) (w 0xc9e236804b1096 0x3e40a686450781 0x2fec18481851092 0x1ef428080c10106)))))) (q (q (q (q (q (w 0x23b4073867907b2 0xfbc14183270682 0x11442c682150cb2 0x2134236833b080e) (w 0x212c02588430ff6 0x392060c853108a 0x1e6c333861f05f6 0x7e41a783f10462)) (q (w 0x85414180c110ae 0x12c236884508a2 0x76a060c84b008a 0x14c424484e1002e) (w 0xc3419088410562 0x213c4d18851170a 0x2114060868714d2 0xf9c1f883ed10a6))) (q (q (w 0x1ef43cd80fd07e6 0x21341df819f0342 0x163422880451086 0x1ca419d84bf097a) (w 0x2154203865906fa 0x212c3b88857042a 0x396025846d1092 0x1c3421c84330921)) (q (w 0x3045fd89a30b16 0xf9c1f88853108a 0xec40d0879b07e6 0x1140b18843109a) (w 0x8542c680e5093a 0x212c19d84510752 0xec207cc04b08da 0x2fec13c40fd842a)))) (q (q (q (w 0x1e6c1f388450182 0x30c24b80fd033a 0x39424e804501f2 0x212c236804b08a2) (w 0xa5c2f640c1842a 0xa040a885db0972 0x191404781d081cb 0x1b5c4c0876501ca)) (q (w 0x45425e801d06a2 0x114419d836b082a 0x19641be89c30dfa 0xa3442740e5880e) (w 0x214429d837309e6 0x2d3458e8abb108a 0x17f442080e51092 0x213423680c30926))) (q (q (w 0x212c02588430ff6 0x30441383a1063a 0x66433e884481cb 0x1274060831d1346) (w 0x175c27c81eb09f2 0x213438684390866 0x1141d081631086 0x215c072849d0182)) (q (w 0x12c236884b0676 0x214a07cc37d1386 0xf7407c83ef0336 0x212c025846d08a2) (w 0xec207cc0c110ae 0x30424d8045033a 0xfcc1e7885281fb 0x11b422880fd0f36))))) (q (q (q (q (w 0x3f6060884b0096 0x12f44e1849f0a5d 0xcec1be859507e2 0x210c42689a308a2) (w 0x263a0a8c8510096 0xf9c04682850dd2 0x14ec0a8867d108a 0x236413804b0a02)) (q (w 0xc74046859b16e9 0x2362fe88570742 0xbec30f826b0955 0x214c50b85a10c62) (w 0x114425804b07ca 0xbec30f41518182 0x285c2d0863110ee 0xa244d185948333))) (q (q (w 0xdcc1c488510a76 0x18320cdc8270182 0x15ec2cd88510a76 0x66c4ae83bb109e) (w 0x21140cc885307de 0x1e6c03d83dd02a2 0x212407e846d011a 0x215c02280e501f2)) (q (w 0x114442580c1104e 0x236425804b08da 0x126c08c84fb03e1 0xd6418b86f3164e) (w 0x114442a88e7053e 0x270c42183a1109a 0x175419d84c906fa 0x12c236884b0ee2)))) (q (q (q (w 0x39606084930892 0x21440e48bc70cd9 0x1bcc59384f901ca 0xd6454483170e42) (w 0x132447389c3053e 0xcec1be84511092 0x124c2ea84490ee2 0x210c426846d10aa)) (q (w 0x3041d0884b0096 0x159c33a40e5811a 0x2343b888490182 0x11b4025845107ba) (w 0x7cc4d140f99096 0x212406084f9178e 0x11b4046884b0ee2 0x3f607c88530096))) (q (q (w 0x21440f98377109d 0x270c39480e50bfa 0x3f41cc8a2106fa 0xc5c3798a890e66) (w 0x3e4171884507c6 0x11443b88849104e 0x11b419d84c9109a 0xe84046884b0096)) (q (w 0xeea072c8430182 0x1ec072838d0b2e 0xb8c42283e70f36 0x21241ee80f910a6) (w 0x12c236877108a2 0x209c060884b008a 0xd5c4254045811a 0xdf2046c04b108a))))))) (q (q (q (w 0x23fc20d40c19386 0x3e626c82b681cb 0x4c207ec9790da1 0x149c150403d807a) (w 0x25ec1cc415191ce 0x66e2be860c8333 0x8ea0edc6eb0819 0x3cc5f341eb84ba)) (q (w 0xae461541f18106 0x7e61af845483e7 0xf5210ac58905d9 0xc2204cc099122e) (w 0x53c38442318112 0x1e943ce8b610477 0x8ee11d88e084d7 0xa429289f90a01))) (q (q (w 0x184035817284f3 0x226411d88608503 0xa2622c84068507 0x1eb2146c19d1795) (w 0xa5e3cd87ab1616 0x2845f582cf179d 0x20bc214831b0812 0x45c01880291762)) (q (w 0xff452942e381ae 0x10a4512831b05c6 0x2ec40508beb105e 0x35c08b80310052) (w 0xbee44b88cc85c7 0x22ac23980fd08a9 0x316c18440fd918a 0x193c7b1061b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,14647012050793696149510),(3,119861197004935),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,767611684168065468537604784168),(22,118761685377159),(25,309517352276665844811805614114),(29,986406526094942232),(30,55616823422429918951276679),(33,65289410557456870878118033),(34,1777718),(37,442401),(41,12765556774403601195019),(44,128100688592944),(47,1062963875027443851),(50,16980582641),(54,43433863675930),(63,61662153550824910076674192),(64,10551947481162623344662),(67,32989308600346),(69,827030392408698227366784401425),(70,131955220480054),(76,7822351843439678726283),(79,13825605775),(80,14362542231),(83,614088687900872197106937569428),(86,9596829718),(89,1040450275071164439),(91,7674638252319962136712),(92,4612100399624912068634),(93,111611974123661),(96,371),(97,1753174),(99,50032745381907),(100,1085470876638576673),(101,2028471242300489109506482273075206),(102,119861331779730),(103,534854176828936409132123234440),(104,846764701413171340),(108,247617327665806401165731299357),(110,132506990534801),(114,309521583221999196218746953783),(115,9150666051479267893455),(118,4787230564173652286278411616493708),(119,64080005226082965445083276),(120,43433863675926),(122,16617317561419301641822431885672923142),(123,63777177821239),(124,30239925518358),(126,614088985557097674036037812246),(133,118477903405421912725274630),(137,13577312604388663763017),(138,1540281106246066246),(155,534850550051423518200377278598),(160,14631010331),(161,1058470171944542347),(162,129206173704365),(168,1896143544348737592),(169,1121528812595183789),(170,1825580289944514897476308764278790),(174,8043627180838777684114),(175,1585329197751664657),(176,8043627180838777618570),(178,1711436585998450748),(182,62871116281940435107168392),(193,1288149350664634390),(194,157232310468622),(195,157232310435854),(196,157231907782670),(198,10470228001),(199,63173200185417748205248656),(201,534853270134576201759936684176),(204,381),(205,563012083009773610),(210,80273610948643),(213,247723820377620494),(214,24830951459),(215,91819019944070),(216,94018043199622),(217,1540279456911474743),(218,124804368777350),(219,9187406389748275994639),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(228,194620672491619),(231,1540281106246066198),(232,1288079525166710798),(236,1116978477884383260),(237,335),(238,10847144907794660253702),(239,10847144912193310744582),(240,127008761233542),(241,15436406918),(243,101166680875153),(245,508963386433069073),(248,157240565883023),(249,1121516168143847481),(250,108208048306936699987476518),(252,48384350765078),(253,2454419179369554933787916356501510),(262,103366442352694),(265,1085485721589457035),(266,29319845736436971480891424),(267,91282754872015455441510438),(268,10994736874783114616842),(269,14905446625006609326090),(271,11544125578),(272,15704883371),(273,15704875146),(277,1414190210337841178),(279,168798166894700920821188868643951332343842),(280,25840670916625),(281,454633859402235799525011484646539853447182),(282,986403781007876235),(283,14362542103),(284,1414162722144362522),(285,3357676757270472687638),(286,132505379938449),(287,61661120465599488792330378),(295,11142090152090762821673),(301,3367566349224661081091790417276970943113256970),(306,62265066808017147323080719),(309,539785381483531246807770382352),(312,2176963524517500731407),(316,69823546689003105281040519),(317,139104328319009),(320,914318695823736971),(321,8043212806786535129110),(322,1585320401054597152),(323,119857237172282),(324,47834259308566),(326,5792971277609987088523),(327,1044962121573064870),(328,1040449725315334286),(331,108207494967642893318479888),(332,127243722429311588778786836),(333,1585320401323098144),(334,1693419988130136120),(335,1693419988130267224),(336,1693419988130267192),(337,1657386792527724592),(338,1657386792527921232),(342,1711436585126035516),(344,119850391568398),(345,515045322516402917370529644678),(353,62478746148991615148611040426968285238),(363,1288077325875019790),(367,1711436585663037500),(369,9187514494283557757079),(374,1585320401323032608),(381,1135043459901522009),(386,1711436585662906428),(388,2147663886),(390,2147663889),(391,129758144544949),(394,29922832695026112912244742),(395,14794739153262386675778),(402,130306826453197),(403,1116971880478408726),(406,2170472873465361624845278261821454),(408,12027664488512367419398),(409,69823509840560302735933586),(410,12027736550504451858438),(413,53332488683552),(420,30790016974870),(421,1049465170840576134),(422,1035947225669755014),(425,129206643695786),(432,8523368657784717525126),(435,48384350666807),(436,413),(437,50033685356566),(438,14020088496555383291949),(439,136355549880457),(442,66528238829624),(444,931039717331005828323848421448),(445,432),(446,420),(447,1062978720112394410),(448,12175256455500821782538),(449,12175328513094859710474),(450,12175328519691929477130),(460,416),(461,8707921672962785812686),(462,8634062632476437233868),(465,108203325476540737525309487),(469,8006841799972263157775),(470,15200626076826045120544),(480,117269494288334069109948482),(482,53199119357155448965939336),(483,1504246261309063182),(484,1504246261309030414),(485,1504245711217672206),(486,16980541597),(487,139104865886413),(496,65288340659811394471993479),(500,131955220938833),(508,12987016787981905813536),(509,262473514573395310948597170186),(512,1085494517279621265),(514,131955422773392),(515,428),(518,424),(520,128102769434758),(521,2535566149850446600698311792255010),(523,2147696662),(526,12470404365078758055954),(528,1121523315976560841),(531,544999334170386520),(545,68727597629496),(546,101716369547403),(552,53332220182560),(553,1540279456911474758),(554,1540279456911474710),(555,1540279456911376406),(562,7933045819780329840787),(571,136353804386393),(573,1288079525166628878),(575,16617317561419301641935026824428068870),(576,1116976276981882938),(577,138555177099433),(580,58830784872486),(583,702641815480746017),(584,7785431122),(586,508960090381549647),(588,103915124400182),(592,981883686357368922),(594,16712081577),(595,1558296054712647754),(596,1558296054712647706),(598,1558295504352788506),(601,53332488618016),(604,32989308665882),(605,1040449725315375251),(609,657604719695413281),(611,138553096110173),(613,4464621029226963460152),(615,8523413693781327315083),(616,265742617738952726),(618,562982392705556506),(619,138548935098401),(620,311),(621,1288082823701569558),(622,9298240006267967348906),(623,851274898848587872),(625,409871001766641678),(626,3209985700644520198158),(627,481918149437308975),(630,2535548808413768866215935795871778),(632,9187564043223227007144),(634,206716307021912),(635,463901001410535438),(638,1288077325875019802),(639,1884387),(640,1917155),(647,14351864157160289263626),(648,436899196801646618),(649,32989308706842),(653,614090803520885369427733446712),(655,119857237147681),(656,12322934001327489499150),(666,8523364152535823220878),(667,50031738748950),(668,2028404386284037923462673126735878),(669,128646484713515),(671,463901001343385614),(673,50583642456090),(674,12986944727088460570656),(675,69823436013043914066174088),(676,50583642497050),(679,20605326094559365978830136352985849884),(680,9150666052579047956630),(681,8855486620552029077654),(682,623996742093032377854448730280),(685,8195009662498192237714924686901287),(686,11142887389280432676878),(688,136904701575337),(690,32439284351002),(699,123314123386405015691821122),(704,1067469673812541582),(705,116009685147786),(711,11544125595),(713,463919145969901590),(714,58830449360938),(718,12987052816778924843040),(719,968387729405624455),(721,1745010702),(723,48384350666774),(725,9150666051479267508390),(728,7785300018),(729,103915124400275),(731,596749969571990183645884940344),(732,11585037196439035723823),(733,114905475383328),(734,136349643178034),(735,50031738748942),(736,8276094665860160089353458796740640),(737,83569326424090),(739,481918149437284378),(744,1012721393541574235948188811274),(745,127008761258150),(756,247607957310063223079140941863),(760,106394622747093496196890656),(761,3394610777814538043406),(762,53332488609809),(765,138554908500148),(767,15089733922307694616582),(768,138554908508349),(769,8043744234841502384150),(770,544988887064903712),(771,85216111026218),(772,3367548648892260790728930442054176270729756678),(773,85216178167863),(774,59380809392170),(777,1117012560395837527),(779,1121523865061097589),(781,1139543210634641553),(783,98967590600758),(785,70730204160226475337531478),(786,1053968761339985958),(787,13208413754460539248678),(788,113812741693455),(793,1504313881341321230),(794,1396148323836420134),(795,13208922725539660644399),(796,129207784661199),(797,100953386305342292403806222),(798,1080977166172635168),(799,537328847686436063783228153996),(800,32439351566358),(801,1053928081825996833),(802,14351864145614343323654),(803,1035945575932190859),(804,14499438098204019736582),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,481917599413035034),(810,3449143),(811,203424282624101),(812,3514655),(813,3547451),(817,65288783476248604570755208),(818,1080977166776803382),(819,1085494517682217105),(821,136349106503713),(823,3383583),(827,1612347497450889254),(830,1040455773166665935),(832,113253321924623),(834,4280040989702083723286),(844,129758144512172),(849,26599578080275080573018134),(854,3547447),(859,37783396389387154447810586),(864,262466865186225991416331493382),(866,1040450275608019079),(867,10551947481162623344672),(869,98967590600800),(870,3187015),(871,1558295504688332859),(872,12987052816778656350240),(873,118207567044679),(876,15052993570294320398402),(877,80273610948709),(879,1035908187906162790),(885,3481935),(886,3514703),(888,12766061198457352970266),(890,1080944184179867760),(892,14698496147),(893,120410416038027),(894,3449175),(896,3514711),(901,3514715),(906,1116991675178483832),(907,8671005666816961405067),(911,1116972981198831736),(914,981902930159517831),(916,3449191),(920,101716369547318),(923,129207784521866),(925,1040450824827379878),(927,8523382166934332252302),(932,657601420891447347),(933,1053922586415644778),(935,1085496716772876433),(937,129757607059595),(938,14351864159359312551942),(939,1080943082922696719),(940,1040455773166624934),(943,1117027412192166038),(952,563003285842886688),(953,1040449725651321031),(954,1040455773166624902),(958,68727597662268),(959,65894057876142730685055054),(961,968388282986668167),(962,1080943079298834479),(963,563013732344275036),(967,623996742093032377856596467912),(968,10201727009),(969,10470162465),(972,70126183868681498328629382),(977,1134992876125462556),(986,85772108308513),(994,14942159963120948363279),(1004,9298276004824792498293),(1010,9298276025712023183453),(1019,977399330801049742),(1020,124806650757288),(1022,80273610948662),(1024,80273610948666),(1028,8855491110951476633678),(1029,3209985700644520198170),(1031,981864992377716826),(1033,1288061931168702478),(1034,76473708761179823164465352),(1037,8080619704192298385422),(1040,129207314784410),(1042,1135006073687965820),(1044,127008760782983),(1045,128658363768967),(1046,1121524407836917814),(1047,114363102060679),(1048,126450280030247),(1052,259997331267128355574866067462),(1053,98967590600871),(1055,113259361722383),(1070,136353803870266),(1093,1288072927291637782),(1097,1117024663345430617),(1098,98967590625448),(1119,9150666051479267647654),(1127,79172421287985),(1130,119311240405195),(1132,1360149213027319825),(1137,113260167282715),(1138,1058459725644046478),(1139,3449209),(1140,6443196443),(1142,119311441690777),(1144,126458467762203),(1145,9298240006267967250602),(1148,12987052816778052313120),(1149,1139544862251368652),(1152,896308694488260742),(1157,129207314825423),(1158,9150666051479267770566),(1159,972895730972352647),(1160,977397681265098894),(1161,13577312604388730871887),(1163,116562259992721),(1164,3547423),(1170,98967590600762),(1171,932355637073027214),(1172,9298244509318241452204),(1173,131951059796017),(1174,810742502202212376),(1175,11142315338119512449038),(1176,7637848342013284106256),(1178,14020088512500382261301),(1179,118211527385238),(1181,1288082823433101326),(1182,1666470962965135410),(1185,1121523864993988761),(1187,3514721),(1188,1053941280395296874),(1189,37782510941179011878092822),(1190,707150362641645626),(1192,2842939),(1193,3416379),(1195,1134987379708313724),(1196,80273610948704),(1199,120410416455834),(1201,1396217593001721878),(1202,1292580927314640918),(1204,1292565532406898710),(1206,927840490828922958),(1207,9150566928848098377817),(1208,123314123386407213708361757),(1209,3547439),(1210,1396148323769171990),(1211,136353803870262),(1213,3416445),(1214,1121530462063755417),(1215,297135834677144667480610062360),(1216,14315123807345938333762),(1217,67133518578305132504567109716080394274),(1218,1414163272303042586),(1219,3416411),(1220,968388282987126926),(1225,936862535235272838),(1227,1035941169227751463),(1229,120410617774219),(1230,13208413754460270542886),(1231,8043753311868604825746),(1232,1612398074985766950),(1233,128658296299574),(1234,435806883542358030672054009992),(1237,118211795427475),(1238,9150670557827942449320),(1239,126454307012635),(1241,129207314391179),(1244,129206173802669),(1245,1135039063399211180),(1246,131955691233424),(1247,1040445877024571527),(1248,94909310618605151255388186),(1249,3449203),(1250,6494024117452704669832),(1252,120410617381010),(1253,8080646800016091431062),(1254,810742502202146832),(1255,1035947767102824487),(1256,136904768684185),(1259,113812742193233),(1260,6383294111765882896523),(1262,2170465435547780508135207559380998),(1263,139104597401773),(1264,3416435),(1265,11142315338119445266446),(1266,455612715245090992391564951686),(1269,1666400589724663858),(1270,231453774987314),(1271,1396148323836420118),(1273,11544125583),(1274,132505379938511),(1275,136905372663977),(1276,1058466322848465038),(1277,8892393606303452627088),(1278,129207784038539),(1279,139104395829436),(1280,1139543212648317117),(1281,15052930516600733884422),(1282,1121528813870317752),(1283,13355929156955920621615),(1284,16980541501),(1285,139104597450987),(1286,8892398125847945208020),(1288,1666385743700254775),(1289,846763051944411281),(1292,1117024664621293736),(1294,827020117424760862824603811854),(1296,3416427),(1297,1035926881885814886),(1298,134704537428114),(1299,9334831712004035788945),(1300,1053959970750283865),(1301,3357676757270472687630),(1302,134704805863570),(1303,1288149350664634382),(1304,14631002247),(1305,1135043459364593742),(1306,1058466323049865370),(1307,139104932765884),(1309,65289927187896921448718471),(1310,1040449725315760270),(1311,13651576987534247272498),(1312,1630433370859986986),(1314,14630174747),(1315,563012083009732650),(1316,9150670557827942711496),(1317,7563885732483294199953),(1318,7859033637662647066764),(1319,8080646800015419990166),(1320,9335174025161289031864),(1321,9187577558973267247304),(1327,932353984919879819),(1328,118210990121095),(1329,1058466322915647686),(1331,9664118799),(1333,968367938397724810),(1334,113256140496911),(1338,55617266144289887205113992),(1341,16980517037),(1342,1053962723422486732),(1343,9334867740801054752921),(1344,940910601039015841510602686524),(1345,132506990739625),(1346,13356005721448725102666),(1348,122408351372412926619615298),(1349,123315045737123898500644930),(1350,1288061931168702486),(1352,1040449725517127830),(1353,12765709902292852490266),(1354,136903694917813),(1355,262466865186225991416331452422),(1356,7896156809390994923666),(1357,8080601732130087682126),(1359,1040445877024596103),(1360,810742502202245148),(1361,1288055334098911249),(1363,1396163716999209010),(1365,563003285641101341),(1366,129207314800787),(1367,55616491349509745386070151),(1371,118761685926023),(1372,114363102478471),(1374,932356186828890247),(1375,1040450275608486038),(1377,8486475169637500305608),(1378,1058466322915647623),(1379,1085487920612253835),(1380,75263491412736369298186390),(1382,132506990731433),(1384,1080962878159519856),(1385,11585037213481465954351),(1386,1085496717511073962),(1387,129207314825421),(1388,13651032017342168522807),(1389,132506990280809),(1390,9298244509318241558704),(1391,9298212975316300472413),(1394,57495520299320238845096499909224529946),(1395,203426094538802),(1397,132505043869801),(1398,5838848023),(1399,132506722099345),(1400,11437526291494759424041),(1401,1040450275608510671),(1403,65288783422205408773849233),(1405,767614100285683728870908674075),(1406,14698102867),(1409,1040451375187288265),(1410,247614305056154502556540813318),(1411,98967926169768),(1412,85768417001505),(1415,9298240006262598221958),(1417,79171347234849),(1418,1103511116020621519),(1419,100949475365906288218857486),(1420,132503232192683),(1422,129207314858189),(1425,10552672637123050078222),(1426,113253590360079),(1428,8855364976073895190575),(1429,129207314800794),(1431,55616380669045303061651592),(1432,8670956114573656211590),(1434,9335174029561080512725),(1435,37782510941179011878010897),(1436,1139543212648358057),(1437,136354072559643),(1438,98967925956720),(1439,747788327321254800621033611302),(1440,537328848756432790100636803217),(1442,981888633891168346),(1444,1139543212648317100),(1445,2068998919981883390543564107759622),(1446,120410886234317),(1447,14698496027),(1448,1058466323519676623),(1449,508960090113040416),(1450,138553095847963),(1453,75264524642109967228846280),(1454,1058459725174284427),(1456,10552519474048621871126),(1457,14462706768234112671750),(1458,103915124400267),(1459,132506722107537),(1461,10552519508133482332182),(1462,136903762043084),(1463,544997684231733304),(1464,8523373161384681005198),(1465,6789194545029046280331),(1466,16980476061),(1467,65289853400915678338375816),(1468,2158003661430264906565246617357488003359393888857611157510),(1470,8670987639219748421766),(1471,963853889651286074),(1473,118211593576471),(1475,1085484072322023622),(1476,1139543212648169617),(1477,1058466322848006279),(1479,981903480452710598),(1480,8296332496021207130562548075782162),(1481,1044962120431689863),(1482,846849518089044367295929499720),(1485,70427898814747242860322966),(1487,3394610782212584636438),(1489,118761684885527),(1491,8855419053355559501905),(1493,64987289796530653948436616),(1496,113813212414094),(1498,14698102859),(1499,1035907082286850064),(1502,1080990361922691111),(1503,1504253408134668358),(1507,1085496717980950733),(1508,8523382168583667310797),(1510,851274898848587915),(1512,1504246261309030447),(1514,34155733468823776454246414),(1515,8523382168583599734931),(1516,9187564045425672847533),(1517,127558852821160),(1519,9298280541962477666508),(1520,1504245711217672239),(1521,1121523315238314134),(1522,136905572950073),(1525,136903761952921),(1528,508960090314432537),(1529,1139539912234213546),(1532,101716369547399),(1533,1058466323519627468),(1534,14698012811),(1537,139104396075196),(1540,119856968712215),(1541,1288072927291588630),(1542,1085497266461343889),(1544,72845344589573134576918664),(1547,1396146123604934675),(1551,131956025983003),(1554,1121514518004048022),(1557,1121516168144158866),(1558,1062978718434410635),(1562,120410953392282),(1564,103365435662481),(1565,707149814161375293),(1566,119860592492571),(1567,119857170497679),(1571,64986551913254707258335368),(1572,9298140911124588765262),(1573,12618036865563303231567),(1574,1080917242319331386),(1576,435807185773817442327222927495),(1577,12322906976431257542670),(1580,1504311682318065711),(1582,128658296299578),(1584,1932087675817869326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2202714 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc239830d0f4d 0x102c079832703f2 0x8fa0fcc2e30186 0x7e40c587931532) (w 0x12bc5d880050142 0x45c014803107b6 0x27bc42e41f981ae 0x25dc0c5813b0572)) (q (w 0x2a1447d82fa847f 0x8fc07e85f109f6 0x1ab451084551126 0xdec1cc87130e02) (w 0x10fc21e8369080e 0x7e41fe89170876 0x30c20580f305c6 0x2ec44fc80230142))) (q (q (w 0xf6c1b9882f07ba 0x35c08b80290062 0x45c018802f04f2 0xdcc10a40a181ae) (w 0xc441783db07ba 0x28421640318052 0x11ec3c240a181ae 0xc6260803081fb)) (q (w 0x27ba0fcca2b10da 0x212442f896f03e6 0x1954389828503f2 0x9ac339866f0112) (w 0xf740798b610506 0xf6c1b9845d121e 0x4443c884610052 0x420580a101ae)))) (q (q (q (w 0x44448789bd1416 0x11845c780d7145a 0x5ca0f9c0a108ba 0x50425441f9833e) (w 0x2e7c4304215898e 0x128c4c2423f85da 0x9ae425828310c2 0x215c5aa898510d9)) (q (w 0xb8411f826b0982 0x1c4c10a819f02ba 0x19bc1ee8953130e 0x102c5b089930ce2) (w 0x8565c7843f0002 0x203c1cb80ad07b5 0x16c0fc4215842a 0x130c1cb83db00c6))) (q (q (w 0x26f44c9423f8f26 0x43c11f82151416 0x35c51680f303e6 0x11742308b8f087e) (w 0x275c15241f38142 0x15ec294874d0106 0x15c438f83690612 0x6d45058b350dea)) (q (w 0x13045cf8800842b 0x203c511821512ae 0x6fc0e0836112b2 0x3cc0878a6b037a) (w 0x2e3c06b8a2d0816 0x856050845d08c2 0x226c3e3847f10bd 0xc42668873101a))))) (q (q (q (q (w 0x105c259845116aa 0x3cc141801301e6 0xdcc0f9878307ba 0x444230802907b6) (w 0x102c05080d7042a 0x1d642b5862a8027 0x25bc2284031966a 0x8ec240423f9132)) (q (w 0xf6c1b980f308a2 0xc41418029047e 0xff41ed83730026 0x4443c1802907ba) (w 0x28b420580f3042a 0x11742308b8f01ae 0x4e2c181f30142 0x18bc18182f91349))) (q (q (w 0x444011802913be 0xf3424740238316 0x17ca011c023021e 0xdcc1ec88010106) (w 0x6d4587857907fa 0x256440789570982 0x8c079810f14d6 0x28b423081f30026)) (q (w 0x1efa011c0d70142 0x53c2894031832a 0x8ee0ca87c6842b 0x62c10a82e102b9) (w 0x10fc018823b0f6a 0x4c02580d70046 0x28422e8461171e 0x26144a884ac842b)))) (q (q (q (w 0x57443082e1029e 0xdcc10a8899031a 0x8c088802907b6 0x102c009818b0096) (w 0x11845c7843f01ae 0x7cc5ae80a108ba 0x27e2009c0a108c2 0x6d42bc402397fa)) (q (w 0xe4c01480230362 0x118406b801313f2 0x1d242ee40138142 0x1d2c3fe86df09f6) (w 0x8e06b840b0052 0x1bd436f81eb0021 0x8c1ed40118ffa 0x160c3ac837d1386))) (q (q (w 0x28423080130a02 0x124430b87b08363 0xa5c27d86270a4e 0xdf439481eb0f5a) (w 0x65c0c341f383aa 0x8563d788ad0eae 0x1ab40ea896303e5 0x65c11841f386f6)) (q (w 0xc22118c7ab1152 0x7cc025823b94ce 0x101c32c82150462 0x1404c80010eea) (w 0x102c0798b870362 0x140420f846108ba 0x8ea04cc0130142 0x85408781f30f22)))))) (q (q (q (q (q (w 0x3cc00080110462 0x196422e80d70816 0xe542c18759080e 0x28400985010132) (w 0xf6426180ac8023 0x3cc00889f5105e 0xe5420f846101ae 0xf62008c0a10132)) (q (w 0x245c1be89c30046 0x1d6420f84610022 0x140404c83950b06 0x78a008c0a10026) (w 0x4c280802f0eea 0xa340c140238142 0x16c1ed409996c2 0xa1a02dc1730502))) (q (q (w 0x147c0c484a904e2 0x62c025805b0282 0x18c52f405b8132 0x101c32c870b00b6) (w 0x3cc00281110002 0x2e3c21f80d70816 0x284008845d08c2 0xdf413e89ec80b7)) (q (w 0x1d2c36f880109f6 0x16c1cf8abd0ffa 0x2e3c18e80d70816 0x1d64008845d08c2) (w 0x4c28080a10046 0x1eb401987b28023 0x1e743cf87a90f2a 0x8e4fa882e8027)))) (q (q (q (w 0x16e22f84871221 0x168a04cc01108c5 0x149c3118637029e 0x25cc2ae82570b9a) (w 0x27f41be837b0e52 0x11241e8808309fe 0x2302050caf3046a 0x227443287ab166e)) (q (w 0x2c4c43040ad9152 0x75415b827d0313 0x19641188b610096 0x6c61be8655080e) (w 0x405083d707fa 0x1342050caf3046a 0x213c44e8865029e 0x21a44ce886a83e7))) (q (q (w 0xadc293827d13a2 0x210210ac1d50a2a 0x85402588490a6e 0xdf4394865503e6) (w 0x2bcc190800101e6 0x45c0888011046a 0x252c42b41f3800a 0x12c42588491082)) (q (w 0x3cc05081f2842b 0x1408b80990022 0x440f984628133 0x7e2050c005022e) (w 0x284109831f01d6 0x264035838b00c2 0x18600281170222 0x16a035c07703f1))))) (q (q (q (q (w 0x48c476806b00c6 0x14088811700c2 0x99c5e6815c80c3 0x18c03b81e7016a) (w 0x20fc2d1409982b2 0x4f40f9c0010143 0x266476819f0132 0x49c04c806b11d9)) (q (w 0x45c07981230252 0x26603080050222 0x101c61e86ed0791 0x4050c83f0142) (w 0x2091c4630642 0x3cc23085230362 0x18408b80f30246 0x266a091c0050132))) (q (q (w 0xc7c1f48123083e 0x11c020820303ee 0x44408b806100d6 0x1cc137406b800a) (w 0x2dcc5b2817100ea 0x4440cf812500d6 0x2764222406b800a 0x4440cf806b0276)) (q (w 0x6c2035c099000a 0x25cc1bd41239606 0x428084cf0aba 0x67c03a8176824f) (w 0xe3c598812683ef 0x95c07584b7000a 0x48418580e9001a 0x1dc0bb4127833e)))) (q (q (q (w 0x84c091831e8427 0x94a091c19f01e6 0x1bb44b983c9132e 0x48a109c40706f6) (w 0x30e4000883f024e 0x18408b81f7001a 0x1ac07580e90132 0x84a091c0050222)) (q (w 0x95c0ff83710642 0x2ef412388d8824f 0x26cc10b855d052e 0x25cc1be8729107e) (w 0x3f459f41f786f6 0x85405684f703aa 0xdec32c897303ee 0x49c1028527080e))) (q (q (w 0xbe400280f303c6 0x1014000883f16ca 0xcf42a340fd87d2 0x3f62028b6501fa) (w 0x26cc1c7822100dd 0xf1c3bf887a824f 0xdcc20386ed143a 0x20fc04f822100de)) (q (w 0x2820fbc3e90002 0xeec2b6890d0642 0x15840fb839100de 0xfa4202809f0002) (w 0x25cc0408b3e80df 0xdec3c28b290cb2 0x2b427b81d5080e 0xc7c093821500de))))))) (q (q (q (q (q (q (w 0x27c41f83e901fa 0xbd417c80f30002 0x264030811716ca 0x444075811f0242) (w 0x1ac091816f000a 0x21ec6248a8080df 0xc84376877b0792 0xb845c7840706d2)) (q (w 0x12dc2ba83dd05f2 0x2dc04180671376 0x1bc13389c5016a 0xbe417a8b6502de) (w 0x1ac08f80eb0246 0x14088819f022e 0x7ca033c09900c2 0x5a4222813b0082))) (q (q (w 0x4f40cf82f516ca 0x1be025830880d7 0x20609e8c3903e5 0x4f4050c0f30b45) (w 0x3f609e85a2816f 0x441f80b700cd 0xc1c05a40b780c2 0x3a40ae411f824a)) (q (w 0x2dc08f81e7001a 0x20402e8063033e 0x264033815900d6 0x3cc002811100c2) (w 0x1ae2a5894280cf 0x11e02380410805 0x78c18f89b31605 0x11c09d820501d6)))) (q (q (q (w 0x2b742e6859711da 0xc2c17c80051506 0x11e0cf82cb04d2 0xc7c561843f0275) (w 0x14fc056408191da 0x15d41ee820700de 0x165c1c889b30776 0x564093406f80ee)) (q (w 0x1dc608809f0362 0x15042a682030102 0x70c1658269008e 0x5e2040c001033e) (w 0x12433188ed00ee 0x1fa04cc0e9000a 0x3407480990632 0x67c5b9826d04c6))) (q (q (w 0x20fc050407f96ca 0x5c409e8063016a 0x494222826300ea 0x2045b2807f0242) (w 0x67c03080670002 0x3cc00281170222 0xae4320880080c3 0x184079810f0ffa)) (q (w 0x1f412189fa80cf 0x1fc07e817080ff 0x2fe417a83c5107e 0x403381170052) (w 0x494090819f01e6 0x136415a4067860e 0x45c3ac8a2303aa 0x24398883b0ff2))))) (q (q (q (q (w 0x1fe16382b901e6 0x111a040c10f037d 0x20408b80230bee 0x44000807f14f6) (w 0x48416782c700ce 0x3042011c0610252 0x1552033c1a104da 0x26b42d289ad0b2e)) (q (w 0x26617c89fe80ff 0x1f418582cf01dd 0xc3c58c889505ea 0x13da050c597063a) (w 0x3c511800904ca 0xbc40b040ad8c3e 0x95c1368001015a 0xe241d785cb02a6))) (q (q (w 0x2b541bf83b30722 0x165c18e89f70142 0xbc42c781768143 0xebc1bf83b7038e) (w 0x2b62cb83191492 0xd2c2348139046d 0x14005806100de 0x264000821f107e)) (q (w 0x17240e182030402 0xdfc0568b19135a 0x29244fa83ff075e 0x165c18e83190142) (w 0x413284e2800b 0xebc4b685cb04da 0x15cc19083730712 0x2456a880f0a4a)))) (q (q (q (w 0x3441d800f0ff2 0x1be2cb8acd112a 0x6fc01186c51639 0x34407780ed043a) (w 0xbd403e830b048a 0x2b3418e806f04c6 0x63a037c597000a 0x71c2e5830b07fe)) (q (w 0x1d4c10f409985e2 0x17140bb8bdb0aea 0x165c56683af076e 0x582050c2f1038e) (w 0x87c56a85750766 0x17c61640ad8b2e 0xbc40e38597015a 0x1403780990142))) (q (q (w 0x1a411140058b2e 0x144a02fc2f502ee 0xa82037c7e9027e 0x1bc4304099855e) (w 0x1fa409f85c280df 0x2860c581a10346 0xd32056c2330791 0x4455f40b788b6)) (q (w 0x55c0ba40ed95e6 0x3f65a88b8681df 0x30418883131421 0x3b41a080fc8183) (w 0x30442c40fd8726 0x5340c240c19086 0x177c5f241118122 0x47e2d8834906d6)))))) (q (q (q (q (q (w 0x48e3e480fb082d 0x49625b86f902b5 0x30a093c0cb08a9 0x4a6190834106ce) (w 0x143a0a9c1951161 0x56e060806d00aa 0x13c0a480191695 0xc2420b828908e2)) (q (w 0x5c6060841506d6 0xc6c20f84411585 0x11cc368418f8c02 0x78e23a8284838f) (w 0xf020f9c91906f5 0x19641f181110a1e 0x30420384510676 0x19241f18b6283ef))) (q (q (w 0x1bb408283c70796 0x7fe06084070612 0x8063f881911159 0xc7a101c2e105b1) (w 0x85625a8b1d0846 0x2b210bc06d0001 0x952056c4070dda 0xfec327855f003e)) (q (w 0x7e06083a70db2 0xa10ec0c113b9 0x30432640038182 0x88e060864e8443) (w 0xc5a118c0c10ba1 0x3044c042338182 0x8ee06086d8846b 0x192211fc0c10c89)))) (q (q (q (w 0x3045c842658182 0x9be06085fe84d7 0x182213cc0c11511 0x30454542818182) (w 0xa1e06084ec8507 0x143a146c0c10f89 0x30429c42978182 0xb8e0608754855f)) (q (w 0x25c217dc0c10bd1 0x3040aa43038182 0xc1e0608b7882ab 0x362186c0c10aed) (w 0x3042e040d98182 0xc46060832c861f 0x8ba019c0c10065 0x3041e0422f8182))) (q (q (w 0x3d606080f48627 0x96a18bc0c10825 0x3042a7425b8182 0x18600580608183) (w 0x3b206cc19101b1 0xb5412843198666 0x4244b284fc864f 0xcce27f8142865b)) (q (w 0x1eb45db84890f55 0xc8420386591546 0xe5456383db0f26 0x1bec0318159027a) (w 0x1e7219ec0010666 0x2a8c53387ad0ca6 0x42038659030a 0xccc37d813d0697))))) (q (q (q (q (w 0x1b9c2bf8380869b 0x21041118a070b2a 0x268c42888530a76 0x288408481030ff6) (w 0xb84318434f8732 0x281c16e88570af6 0x214429d89c11082 0x196c0ac813d1346)) (q (w 0x1bec1cc8a2106f6 0x122216ec0010666 0x754111852b1406 0x21a443287ff0c6e) (w 0x250c46243578ca6 0xa0461c8af10aa6 0x8e412482b905c2 0x159431a827d0a26))) (q (q (w 0x219c3f787cf03aa 0xd5c40c88b51176 0x30c16e810101f6 0x3cc0c28015069e) (w 0x25cc356865b0e52 0xdec1be84170cb2 0x12741de834d080e 0x40ac813d009a)) (q (w 0xa0637d8333067a 0xd5a16ec6470df5 0x219c04981d5182e 0x1ab426885a310ca) (w 0xd361be872906f6 0x1fbc12c823904b5 0x157440c88b510ce 0x404082817f06ae)))) (q (q (q (w 0x1ca416e8449069a 0xdec1be89730cb6 0xcf4140804b0402 0x402683bd0666) (w 0xa0637d8159027a 0xb763ef819110c1 0x56409e85a304e2 0x30c02581090002)) (q (w 0x18c1ca8281147a 0x282404343338df6 0x2894196853b1082 0x400584b10816) (w 0xccc1ed8321027a 0xe541408a3d0186 0x21a19ec6fb00c6 0x1f74420885705d6))) (q (q (w 0x105a1a6c0010a76 0x4f419e834d0212 0x28f4061833302b2 0x1bec03183950502) (w 0xcb4205890a867b 0xccc1ed8321027a 0xe5419e8a3d0186 0xcb614086fb00c6)) (q (w 0x212c302861110a9 0x16045fd8b15065a 0x50c2ba83530a32 0x30c1ee8333067a) (w 0xa0451e83db07ae 0xe5437d806900c6 0x1a45568b7c80d3 0x50e37c8069036a)))))))) (q (q (q (q (q (q (q (w 0x9844128bf914e9 0xe403d80b504ce 0x22c426b81970f66 0x76c50e42818316) (w 0xcb6060886c83b7 0xcce0c888231172 0x232a19ec3ff0e9d 0x65c3d9833d0666)) (q (w 0x16cc06843339162 0x2d419ec9570082 0x6543ea818b0502 0x22c40cb87b300f6) (w 0xccc000428189ae 0x23041d188ca8667 0x28c010882b00ce 0x1ecc26b82810002))) (q (q (w 0xdf439488c7032e 0x233445888570666 0xa8c2af82508043 0x41f28097078e) (w 0x8412b826d1196 0x10344b9874d0dd6 0xccc463837b06d2 0x215c0cb87b3110e)) (q (w 0xcb400040219162 0x208c45c826d1196 0x26c19e406790ae 0x245c0338281017e) (w 0x1ec0c8831d0316 0x1ecc0ca87d509ae 0x17ea033c8b1032e 0x119c30a81350556)))) (q (q (q (w 0x19c010848d059e 0x62c45881950faa 0xc7c19f89568043 0x255a033c0eb01a6) (w 0x4cc18f80271356 0x11a423380670086 0x84476818b09ae 0x22c2010c1530faa)) (q (w 0x84021c7b3032e 0x2dbc369899c8043 0xd441d480ca80cf 0x78c19d804f0032) (w 0x1c4c0ca893b09fa 0x3fc22a865906d2 0xb6a07fc4070e02 0xab20a9c2d900aa))) (q (q (w 0x1f0a0f1c2e90456 0x2322140c8850582 0xe4c0a142a3892a 0x65c3d74143958a) (w 0x1e417e81788557 0xb445f5813a85fb 0xc761f2881a85a3 0x1522117c22f0c19)) (q (w 0x5fc0be81cf09d6 0xca46308406839f 0xf1c1d284b2865b 0xcce20386ed07be) (w 0xcea085c2650215 0x8d219ec23508f2 0x44414b81f708f2 0x3c219fc4070cb2))))) (q (q (q (q (w 0x46c15b434f81f6 0x46e356827d0c6a 0x96a1abc2b90c81 0x15944b982e5041e) (w 0x304268837b0a26 0xe6c2e5425b8096 0x2f642cc84ff181a 0x194c3e7825b0fa2)) (q (w 0x98400087bf029e 0x1edc3e5804b044a 0x3221afc1630f8e 0x129449682c905e2) (w 0x96c17485128593 0xc2a12dc04b0182 0x96a166c267059a 0x43df8361829e))) (q (q (w 0x1f2c1af82c90fa2 0x58c3c887c70f6e 0xb260ca87b50076 0x53c13e84c10d6d) (w 0xb8417c87bf0faa 0x7ec082864086bf 0x53c3e987b70f96 0xdc612d800083f7)) (q (w 0x1f4400083610061 0x58c3db87cb0192 0x32602587b506be 0x58c3db87cb06e1) (w 0xec3e3814f0f6a 0xff43e14361832a 0x13042f081fb0b6e 0x194c3e78c030faa)))) (q (q (q (w 0xd843e8826d0002 0x1ed41af8791029e 0x1f4c06482b90096 0x65401d87c70592) (w 0x1424325403b8062 0x82410785d9047e 0xc54064c1a904fa 0x82410782ae83f7)) (q (w 0xdec32d82db010e 0xc2c0f384de810f 0x62c4308357055f 0x12c01d87c901f6) (w 0xb6e13e85bc8593 0x120c1abc83101f1 0x3ec00082db04fa 0xbe4025803b0f92))) (q (q (w 0xec430818b0616 0x190443042c98592 0x12c07d82c90572 0x192a164c03b0f92) (w 0x96c14382e30412 0xb6e02580c104fa 0xb6c1bd81d30235 0x20443e4804b057a)) (q (w 0xa2c00088ad114e 0x2184320803b10c2 0x99c13086cb01f6 0x12c0b182c904da) (w 0xee0c6803b0f92 0x1e4208dc2650db9 0x7643f8403b8076 0x2c942d1418d8fea)))))) (q (q (q (q (q (w 0x1840de41d989a2 0x2f4440442bd821e 0x17843bd86ed05be 0x30b40ed8369080e) (w 0x6f419089c50002 0x12dc066800708d6 0xf741fb83b5075e 0x304405a80bf0106)) (q (w 0x1e02088ed00f6 0x22bc3f282a31109 0x1e246846d000e 0x1a066c2970b45) (w 0xfdc1d7823d096e 0x3ac0b7863f11da 0xaf409881690272 0xb2c17082f9188e))) (q (q (w 0xec1338c390082 0x24dc18f40078316 0x48405a80bd00f6 0xc2c0ae80eb0256) (w 0x38417e800e817b 0xc7c19b80a283b7 0x11a40bb807b00e6 0x4bc090802d187e)) (q (w 0x76c0ae80bd01d6 0x28e17c830b058e 0x5dc16380791049 0xbd441241db8616) (w 0x43401042a385e2 0x2f2010cc3f00c6 0x2094010807901a2 0xa8c18581db058e)))) (q (q (q (w 0x62c01d80070146 0x34403180bc8043 0x28e03c817702c2 0x2d1418582c70942) (w 0x1b2c17a80a2817b 0x2f426082af058e 0x1c0c5803b0042 0xb6097802c8043)) (q (w 0x1e401c8179078a 0x5e2051c6cb12b2 0xb603c81bf005a 0x2fc11e88bf0a35) (w 0xae40bc80eb0256 0x3cc4b481f0817b 0x2a40b388ed0266 0x249441d80bd00f6))) (q (q (w 0xae401687f917f2 0x55c18582c7059e 0x23b452740a982b2 0x1d2c0118ad50e6e) (w 0x412d86530dea 0x249444a86db034a 0x58c02587f917f2 0x55c09e803b058e)) (q (w 0x31440df40bd82b2 0x28c27580a9017a 0x1c025815702b2 0x62c18582c70042) (w 0xcdc15940a38076 0x2fe418f846906ba 0x3ac097812b0242 0x284c03d807900e6))))) (q (q (q (q (w 0xec18580a302ee 0x1f642d840a38316 0x102c2fd897d04fa 0x2a430584b48153) (w 0xbc417a89250602 0x8405182e105f2 0x86003803b0096 0x2c5458784f1031d)) (q (w 0x25f418b86010e96 0x1b6c13e82cf0002 0x1c52051c009034a 0xa8c49280a30efa) (w 0xbc417a8b650b66 0x12c01d82e105f2 0x2e8a051c021000e 0xdd41a485b108da))) (q (q (w 0x2a6492827d0bc2 0x1bd431780230ebd 0x405488250182 0x2438a86db034a) (w 0x58c0258445124a 0xb1c16782b9000e 0xec0c580a30616 0xe401683c48153)) (q (w 0x5640bb402d837e 0xec0548079005a 0xb60c580a30616 0x28c01680e101dd) (w 0x582016c18b0076 0x28e005800f00f2 0x574075812f133d 0x2a618582c70146)))) (q (q (q (w 0x694568814f06e1 0x203c0df88010db6 0x2a408780610046 0x58c18582c70146) (w 0xb4003818b0076 0x24940a780b88047 0xbc417a8b450546 0xb401182e105f2)) (q (w 0x2aba010c0070042 0x2bc0684023821e 0x1cc0bc402d988e 0x3a4011802d0382) (w 0x23cc3a54023858e 0x12c06080330c3a 0x1fe4583892502c6 0x3c00681a50db6))) (q (q (w 0x8c016cb3d0012 0x9b4003818b0076 0x1ce010800104c2 0x403982f10059) (w 0x1c010826d04c2 0x860bd8640800f 0xb655081910d95 0x135a039ca7b04f5)) (q (w 0x4fc03980a389aa 0xb4025819110c2 0x2a601d80071872 0x12c2218b8313dd) (w 0x62c130830b0572 0x3da05cc37b0d5a 0x187405c840b0f46 0xc2c16787f30096))))))) (q (q (q (q (q (q (w 0xb40c587df04c2 0x2a4003803b1872 0x2f627583748173 0xb405c80730fe9) (w 0x2a4003803b1872 0x19c07982b480e7 0x15443cc406783aa 0x2d2459c84fe8153)) (q (w 0x1cc13d82fe8173 0x190c45540f7800e 0x48432982dc8243 0x38c21f89c90282) (w 0x2e447680cf0276 0x3dc00082ff0c36 0xb413380410596 0x1c01d804b0316))) (q (q (w 0xc5c000402d80e6 0x1f5c3f5827d0173 0x1bc02581911612 0x26e2067c04b0242) (w 0x101c0be86ed0c66 0x64458487e30a26 0x33c2e583dd00de 0x98402582e1181a)) (q (w 0xbdc00384d70482 0x50207bc073005a 0x17ec12d89ab1392 0xb3c4be80010c02) (w 0x1f5c3f5818d0fe2 0x1c01d81911612 0x3dc039802d05ee 0xb84003804b00de)))) (q (q (q (w 0x2834067402d80e6 0x8f42e585cd014e 0xaa415384d712fa 0xbcc00381c505c2) (w 0xec163826d0616 0x111a037c02d0316 0x1fca039c4c7083e 0x1cc3be88af0322)) (q (w 0x135c4be806f090e 0xb8417982a9054e 0x1c0c5826d0616 0x1be01d802d058e) (w 0x644037897d0319 0x1c01d802d058e 0x4f457e8140805b 0x177c13e825b0b62))) (q (q (w 0x1bc100804b005a 0x1fac3eb8b090002 0x1bc13d80070322 0x9ec051402d800e) (w 0xb43f48861027e 0x1e003806f0096 0x74c32582e30199 0x94c1078209039a)) (q (w 0xb61bd897304a2 0x229c43087a70112 0x95c145804b1022 0xb1c178830b0002) (w 0xec00387930316 0x1e54016879c80df 0xa2c02581970f52 0x43403081c080e7))))) (q (q (q (q (w 0xb1c0c98135121e 0x167c4f240a381d2 0x20c41f80a300b6 0xb1c0e2800101d2) (w 0x95c000806f00e6 0x1c3c982f10616 0x16e0c5803b058e 0x43c5fc803d0011)) (q (w 0x43403084c2807b 0x1be00387930076 0xb2c09881fd0615 0x2eac480846480e7) (w 0x36c039800f00fa 0x174518806f0986 0xec0c5817502f2 0x3e02d80070f26))) (q (q (w 0x2940cb825d1159 0x20fc1f483690cbe 0x173c2ba83d70026 0x1c405d83b70772) (w 0x4f4289818880bb 0x4d4476805d02e6 0x87c04e82cb03fa 0x4025800b0b66)) (q (w 0xdc03782f905c2 0x3c17a803d0822 0xec02d80070f26 0x4142d140378316) (w 0x21843d380870112 0x65c289879c80bb 0xda43b584f500ba 0x19ac03b8173027a)))) (q (q (q (w 0x4d4236848d11da 0x130c5b2844503ca 0xb84000804b006e 0x3c17a803d00de) (w 0xec02d80070f26 0xc0409840378316 0xbd401e806f006e 0x1e4c01d818b001e)) (q (w 0x130a007c05b000e 0xde3c9815902ae 0xdc0fc80bb096d 0xec0c582f5007a) (w 0x3c02d80070f26 0x9c4e5831e80e3 0x1f44768133007e 0x5e401b810f007a))) (q (q (w 0x62c007807102ea 0x16c00387930076 0x298403f831e801f 0xc2c165812f0d8a) (w 0x11b414e4037821e 0x243c08a3b11ce 0xb8417a8301060a 0x3ac02d818b006e)) (q (w 0x1c3c9803b001e 0x1e0201ec61d0bfa 0x2d94182804702a2 0x17c122403f85c2) (w 0x24dc18f80050b4a 0xc2c097844500ea 0xf403784c3007e 0x62c07585b713ea)))))) (q (q (q (q (q (w 0x1e4c01d800f01c2 0x65c3654005800e 0xf61348263139a 0x26004800d0985) (w 0x229c025802100b9 0xb2c18582e110c2 0xf4000800903ca 0xec00780e10316)) (q (w 0x3602d80070f26 0xd6c14b84c50469 0x56415085a31132 0x5dc3b58437027a) (w 0x13403a836906ea 0x3417a80370986 0x204445387a70112 0x3ac0c58005017a))) (q (q (w 0xf4000800f01c2 0xec003879300b6 0x178430e804b0bfa 0x15ec56d829e800b) (w 0x178418282df09d6 0xb841b4876b0ef6 0xf400282b90616 0x360c5800700b6)) (q (w 0x1ab40bd8247056d 0xdec02e802d050e 0x22443088a71022 0x34430827d0f4e) (w 0xafc15d830b05c2 0x40c580050572 0x12c003805b007a 0xc2c1658008800b)))) (q (q (q (w 0x1e4c0c582f914f6 0xbd4004400d807a 0x19ac167806b0616 0xf40068043000a) (w 0x3c070805b0316 0x1600387930076 0x274416782bd1735 0x9c208400d891a)) (q (w 0x202010c13908d2 0x34004802100c2 0x62c24682cf13a2 0xec00780e100b6) (w 0x1ba006c0070f26 0x12da01bc03b021e 0xc2c0b4842b071e 0xd8c18f804903fa))) (q (q (w 0x4e4075846708d2 0x384261818b006e 0x1c3c9803b001e 0xf40138468807b) (w 0xdc01d818b0272 0x17ac1728298804f 0xdf415d8273007b 0x20444538861005a)) (q (w 0x15741c48144807f 0x72c01a8523013e 0xeac1bd897304a6 0x84a01ac00104ae) (w 0xd1c1a183e9107e 0xdc07580350642 0x122c2ab812d11da 0x95c0068005004e))))) (q (q (q (q (w 0xbd40c5830b0002 0x16c00780e10012 0xd601d80070f26 0xfa021c3910289) (w 0x4c0cb803f8112 0x95c30e804b0086 0xc2c01a84c30002 0x16c0c5800905ea)) (q (w 0x1e4c00780e101be 0x9c476800d0cd6 0x1e9a009c0070076 0x9c43ce4035807e) (w 0xfe0cb817f02fa 0xb417d82bb0079 0x6a4129837d0f3a 0xb61bd897304a2))) (q (q (w 0x13d401a803f032e 0x19ac12b83690ed6 0x164102403d88da 0x94c01681cb07e6) (w 0xdec3b5897309ea 0x12c01a82ab06d2 0xfe2f0829e805b 0x24d415682790375)) (q (w 0x1dec01f85330b6a 0x9643d487950ed6 0x794155819706d2 0xb43c2830b05c2) (w 0x11b4096804b007a 0x37c006866b004e 0x4c0008007001e 0x24ac002818b0076)))) (q (q (q (w 0x4b4236866b005a 0x9c0098001007a 0x37c002800d0076 0xb60258007001e) (w 0x20fc2cf8b710151 0x401e802d0106 0xdc00280df0096 0x1c3c980eb001a)) (q (w 0x3c01d8027025a 0xf2459440138026 0x20fc20382130dda 0x14362834307d2) (w 0x4bc2348321000e 0xdc01d800f0026 0x5dc54d877e804f 0xb61f4883f0792))) (q (q (w 0x19c01681971261 0xdf437686ad0e52 0x62c224840706f6 0xc84155866b0f26) (w 0x11a401384c300ea 0xae401b800d0096 0x4002812f0602 0x38400982cb0012)) (q (w 0x1e4c02d803b001e 0x233c01a4009800e 0x3433580df0002 0x1400488ad0096) (w 0x302004c00f000e 0x2184453881102c6 0x1c02587930012 0x360008005115a))))))))) (q (q (q (q (q (q (q (q (w 0x1ea43ca80c10f39 0x341558001032e 0x1e4c0b180050012 0x25fa002c04b000e) (w 0x36c525400783d2 0x3844d58467063e 0x1fdc2354009821a 0x3540b9400d88d2)) (q (w 0x45a007c0e1165e 0x2b7c24a40138052 0x235444088c3096e 0x3ac0b48917047a) (w 0x4c09c813108da 0x1405a80bf001e 0xb2c133804105f2 0x62c17a82f11292))) (q (q (w 0x227c56f80e4801f 0xc7c21d8027896a 0x30c009816d06ca 0x219c1708851000a) (w 0x252413382f9118e 0x9a009c2f505e2 0xb44462801301ae 0x5ac03d813b0262)) (q (w 0xb2c020800f02de 0xbd443388c71292 0x62c17082f905e2 0x3e42880050186) (w 0x302c009c3d91101 0x115c1908175027a 0x11b407986590e02 0x43318131080e)))) (q (q (q (w 0xc2c05880ab015e 0x1e44a482c701d2 0x30e400280c30316 0x3a40bc4027801e) (w 0x30e40c581e71292 0x5e2014c027001e 0xb600780270316 0x18c1908b930e95)) (q (w 0x22ec37681770792 0x230c50c84cb080e 0xf7448b823d1102 0x4ac1e280bf0106) (w 0x2524130802d01d6 0xae416782c7118a 0x14061818b0052 0x344013800f1872))) (q (q (w 0x3e0c5800f004e 0x3e00781950f9d 0x190c00781970f59 0x9e1678a04801f) (w 0xa620b8ba30a85 0x2a343a580610fdd 0x119c55b80f3021a 0x219c13e85b10816)) (q (w 0x25f42ef84070cb2 0x2144007848d059e 0x434030874a805b 0xf3201ac467156e) (w 0x27ac2d888c70bbe 0xe644f080350816 0xd6428886704fa 0x192c3478af10431))))) (q (q (q (q (w 0x14417382970442 0x4042b285130472 0x136c409813f020a 0xd43f7403784fa) (w 0x22d440c8867006e 0x1ab448c8851001e 0xb4462837b0cb6 0xee20585b0806b)) (q (w 0x41400186e50709 0x7dc0a3814b03fe 0x2204036809701e2 0x22d440c80010cfa) (w 0x14042248851001e 0x23b41d0848708da 0xf6433850b006a 0x1e1c05b832515bd))) (q (q (w 0x15ec2f08ab907a6 0xfd452488c70f1e 0x23b401688c5102a 0xfe01e80350916) (w 0x1fbc136813d1681 0x401b87ad00da 0x1ab432d83dd07ce 0x22041bd84511232)) (q (w 0x22d440c8867007e 0xb44628851001e 0xfe01a88ed08da 0x219c1e680370fdd) (w 0x2464356865b118e 0x109c1bd85df0bc2 0xf445d803f1186 0x214400788b51032)))) (q (q (q (w 0xd4236802d118a 0x4240078416805b 0xd6428802d1122 0xee42fc80650b51) (w 0x18c431780eb0486 0xbe453f817502ee 0x4f409f87ef033e 0x1a01ac867006a)) (q (w 0x78c15b859d05ca 0x25ec32a8713130a 0x19c4339866f12a6 0x9f408484fd1016) (w 0xba41b68232800f 0xde162897f0d66 0xdc14982950609 0x7a42378471006f))) (q (q (w 0x27bc15b859d0536 0x19bc4bd86550e26 0xf613e86710ce6 0x103c2f3846f0d09) (w 0x3c238833a807f 0x3e2020c02d1122 0x664020803703d2 0xd4463803f0232)) (q (w 0x2244084886704fa 0x206445a8851005a 0xadc00b8220807f 0x1c7417486ad0376) (w 0x167415f82bb02ca 0xf416b8199007e 0x46400381470296 0x219c13e8035118e)))))) (q (q (q (q (q (w 0x214401688910212 0xd2440c88b5001e 0x2144084886704fa 0x2003c02d1122) (w 0x2064186826f0126 0xf60168891116a 0xa141a880190195 0x42435181b3007f)) (q (w 0x1c0440584e5009e 0x9f455386ab128e 0x2064272880b007a 0x219c13e800f116a) (w 0x1334016889110a2 0x10601a88c7000e 0x2144007803d09f9 0x219c0f9802d1122))) (q (q (w 0xd44638007099a 0xf0c1ee8012807b 0x1c4c22b82850642 0x3c339866f0dfa) (w 0xfc22b40138106 0x101c38089470366 0xf400984fd0296 0xb44488109001e)) (q (w 0x214443388b51032 0xd44638007099a 0x115c1a882848027 0xf62668283061a) (w 0xfe42881d30001 0x261417482e50ca1 0x7a401e803f04de 0x195437e8713056e)))) (q (q (q (w 0x19c4339866f12a6 0x1c020801305ae 0x219c13e8035118e 0x42400788b51032) (w 0x1e428802d1122 0xd9a009c09504dd 0x140433e402d81fe 0x7d201ac0ed090a)) (q (w 0xad423182b90642 0xada008c0f30022 0x1ab4433827d01f6 0xd445d81d506f6) (w 0x400387cf10a2 0x22d440c802c806b 0x28a444887cf10a2 0xd3a016c007006a))) (q (q (w 0x1c3e78851001e 0x3e000802d1102 0x231442882c10c81 0x219c00387cf001e) (w 0x1c3e7885101f6 0xb60a48416800f 0xd602a80570b29 0x9aa01ec1ed049d)) (q (w 0x49a01fc103089e 0xd4400c804f0752 0x105c184833b0e02 0x180c44c84070b4e) (w 0x661b5880d1136 0xd445ca86cd0625 0xcec2288701022a 0x3c4554041880e))))) (q (q (q (q (w 0x61402b832c801f 0xf8c6258b050122 0x246437e86eb177e 0x103419d8451020e) (w 0xca42c9837b06fa 0x11e3b887d48087 0x1260ee82210d15 0x168a026c8e91131)) (q (w 0x1a2413280910296 0x27bc15b82bf03ba 0x1661bd86ad04fa 0x88a02dc10912e9) (w 0x14441868103020e 0x22f2020c04102e2 0x114202ec87f16a6 0x69c12a405f87de))) (q (q (w 0x14c2df40618352 0x212c4208a450082 0x27840d684070e16 0x132020c4150732) (w 0x10408484fd02e2 0x19644f08657035a 0x30c20a84070732 0x14e4bb808c8083)) (q (w 0x1c8a031c29505bd 0x36442440678446 0x21343fd88410fba 0x23e419f406b9096) (w 0x1514431886b1082 0x22a037c407128e 0x1bc430407188da 0xe406b811680df)))) (q (q (q (w 0x1d6201cc13b026a 0x10fc0ae4073835e 0x119c58180090856 0x3b442e4009833a) (w 0x249c486407588da 0x1de2d181290106 0x1ee1ef84cd05d9 0x114448c86ed00e1)) (q (w 0x1c61f3837b080e 0x1f628285071225 0x23e411d8479061d 0x72c292407b80f6) (w 0x4140c3407f80b6 0xc2400984168103 0x41408082228027 0xe9436040138026))) (q (q (w 0x542a486cf0206 0xb7c1698a3e802b 0xc7a043c13d0bc2 0x22ba045c9171312) (w 0x50a046c8c9063a 0xa2048c1c707ba 0xa6260877108da 0x27e387833309a5)) (q (w 0x1f603e83690e99 0x202051cc4d10b5 0x2db45ef4081812a 0x25627f8bc7186a) (w 0x10a052ca011805 0xdcc5f04043861a 0x27e21b809e814f 0x122054cb6b0001))))))) (q (q (q (q (q (q (w 0x2a2024c1e9034e 0x1f22054c4070cb2 0x11b42468c09008e 0x1f540a78028808f) (w 0x18541678c090f92 0x119c20585db0bbe 0x3cc1be89c3008e 0x19643638000808f)) (q (w 0x316400040ab880e 0x30245d3848d08d2 0x101c37680ab1132 0x3ec023806501e6) (w 0x24010406584fa 0x250c3f182e1033e 0x36428982cf091a 0x21ec4028c3d0f86))) (q (q (w 0x30c032887910fa 0x2a4079810901f6 0x8607880008013 0x1b1409b80d31855) (w 0x2f8c167856108ce 0x7dc06187bf08da 0x84079810901f6 0x1ffc430885f10b6)) (q (w 0x162004c00910c6 0x30f40a3880d002e 0x14dc5b582b71676 0x101c32c8309082e) (w 0x19613e837d0caa 0xaec4c186530035 0x36401482ef0372 0x2ac442887d10f6)))) (q (q (q (w 0x99411086c30d12 0x6a41148051052e 0x53c2df85650a26 0xdf44e186550a16) (w 0x6e082810104fa 0x11e42f18bd506f1 0x1b8439a823b066a 0x25c036833304de)) (q (w 0x226443c88f90002 0x6c451880d1136 0x19408481050186 0xda43b587130a16) (w 0xc4c19e401b8012 0x444037802d047e 0x216c47c85450102 0x1ffc435886110be))) (q (q (w 0x1964004801b10c6 0x261b484070e26 0x6e52282171089 0xf9c29e8b670f35) (w 0x14642283dd0cca 0x22aa004c0090035 0x119c4768ad70172 0x229c40889eb0816)) (q (w 0x102c49e401b84fa 0x4f43f484b505f2 0x404b806d1026 0x424061801b1162) (w 0x6e430827d01e6 0x105c445814700b1 0x19644e180810036 0x9f4203837d0b7a))))) (q (q (q (q (w 0x142c45788611022 0x10dc269401b8012 0x1f40198b5307f2 0x24bc0e6822d04be) (w 0x7fc1c284e713c6 0x52c373870f0d3a 0xccc409826f05c6 0x404b806100da)) (q (w 0x1c4c32c89730067 0xda4203837b00e2 0x42424e850b04fa 0x26202cc1050202) (w 0x1545b382550a4e 0xc1c11183dd0146 0x1ffc431807b0bc2 0x2ed45f0406591f2))) (q (q (w 0xf3c31e406f8642 0x1bc234846d11da 0x1b409e806510da 0x25cc3ce8001164a) (w 0x1c4389876b0dda 0x4041b4840706f6 0x1efc43580f3020a 0x6c08480c300b2)) (q (w 0x1dca00dc0fb0012 0x1662338469083e 0x19a00dc01b0041 0xa1c2ec81c9041e) (w 0x21f44438a33062e 0xdf44e1827d100a 0x824146898280cb 0x19642b281850ca6)))) (q (q (q (w 0x195457889c3080e 0x17e2033c27d06fa 0xbe40cf862f14fe 0x19c09e88e3186a) (w 0x30c3e1800100ca 0x424080810501f6 0x21f444280090a16 0x19e00d880510b6)) (q (w 0xbe461c8a7f12d9 0x8940ee8065107e 0x9940cf864b0d12 0xaec1408017047e) (w 0x4f40a388e3057e 0x105c1a482b7009e 0xdf432a80670612 0x21f442d880504fa))) (q (q (w 0x6e285801b110a 0x12344be8ae708cd 0x1f2413e8065859e 0x9f4019406790c2) (w 0xda4389849d0a16 0x1964040837b12e6 0xce0618071080e 0x11a400080a318b1)) (q (w 0x1efc167848d140a 0x3ec06180670066 0x2407981090202 0xdf44e184070dda) (w 0x12415b40338036 0x12613e89ef028e 0x1f0a019c0330041 0x42407d80c300ca)))))) (q (q (q (q (q (w 0x19642d827d01e6 0xc2c16681b712d9 0x79c0d082d905c2 0x5c024883f049a) (w 0xadc02788e30572 0x194184841713de 0x196c019885b04fa 0xdf41bd86551386)) (q (w 0x1b200dc01b0a16 0x1ff41c78001169e 0x1b1402c8467084a 0xce0798045108a) (w 0x29f4398843f0071 0x29ec5c481a3073a 0xf9c42b879b079e 0x16742d782c307ba))) (q (q (w 0x14c4bb82370c0a 0x2428580330186 0x1c4c47c876b008a 0x2154422884b06d2) (w 0x6c42280210036 0x24645a781848067 0x43408bd10dde 0xc8421287fd071e)) (q (w 0x1b1402c846908ce 0x8ea01cc051108a 0x11c4227803f177e 0x12cc22886ed08de) (w 0x3cc01c80c3080e 0x1fec42688450012 0x212c0198051008a 0x6c42280210036)))) (q (q (q (w 0xbe42f08b228013 0x27427c8a130bae 0x6145178b3b0cfa 0x12ec06986591386) (w 0x1c94203837d0016 0x2a4421d840b0632 0x30c148808301da 0x2e00480f30212)) (q (w 0x27ca00dc1b500e5 0x2fec2ab83530386 0xa3c39d80fd14c6 0x6c414802b0a02) (w 0xa44005806917ae 0x42406180ed0682 0x132005c00901e6 0xd0423683d90b76))) (q (q (w 0x11cc00c401b81da 0x6c0618417009a 0xc2420b80831676 0x39a010c00b0012) (w 0xf643d3850107fa 0xd04041808913f2 0x18a422840338612 0x401980398612)) (q (w 0x24076834108da 0xfe09480388067 0x16f43f480eb1875 0x9f409f873f09ce) (w 0x2cac43087a71156 0x2bf40d94051827a 0x20c044805080a7 0x840048309082e))))) (q (q (q (q (w 0xb12028c0010016 0xf414682930d6a 0x51c108881f09ce 0x11cc23a827d13de) (w 0x1c01f80c310ba 0x19544b9813d1656 0xdf41bd8309082e 0x2c01080330012)) (q (w 0x1efa005c0510002 0x12340418c0903a2 0x3ec06180ed0522 0xc32010c0f30212) (w 0x9bc450824b075a 0xae400b8a050092 0x203423689ef00b6 0x10400c804d10be))) (q (q (w 0x13c00d80c30cae 0x8418484170106 0xda400483bd0a16 0x270c32a84070cb2) (w 0x2f2200bc00b06fa 0x11b45b680670b76 0x42407d80c301da 0xdf44e1800901e6)) (q (w 0x14d200cc0170016 0x1cfa00dc0ed090a 0x1e9c45882e1146e 0x9f4044831709ce) (w 0x218440888a70002 0xb12010c083001e 0x7a4149823f0d5e 0x51c02d84e7034e)))) (q (q (q (w 0x12d2019c27d13de 0xb3c39f8615087a 0x2240198b7f0f3a 0x11b423a80010126) (w 0x30c0078021007e 0x2cac28084210036 0x105c041804f027a 0x195400b80190612)) (q (w 0x2400585fd06fa 0x5e02088488017 0x2c140d180850f35 0xa7c15c8359026a) (w 0x38c22385df053a 0xce418f84530846 0xf643fe83870642 0x213404189bf07ae))) (q (q (w 0xf7403480450ff6 0x24bc0ef89e28033 0x52c132868915da 0x21441d48019030a) (w 0x25dc30280910b3a 0x40c05980171096 0xef428580f3020e 0xda43b587130ff6)) (q (w 0x101c38086591082 0x3b4061837b12e6 0x2c42a8009008a 0x169c19080388033) (w 0x6442589770037 0x2402280ed0186 0x67c10640198016 0x17bc39f40218932)))))))) (q (q (q (q (w 0x2aac3cd88570073 0xe41a6403d82be 0x21043ee813f14ce 0x124427c86390106) (w 0x204c041803d089a 0x212c2ef80210fba 0x274400b8615105a 0xef428580b3059e)) (q (w 0x196442083690e26 0x2407680c3080e 0x2c02280190ac2 0x861678020802f) (w 0x843de84750035 0x5c54687dd1096 0x101c32c80190ac2 0x210402280ed0186))) (q (q (w 0x2742004c0090016 0x2ddc23b400b891a 0xc7c1b781bd08da 0x14742d583450252) (w 0x72c15c85250ba6 0x4240c5805b13de 0x30c1be86550a02 0x1da00bc04b000a)) (q (w 0x102c3ce84b5027a 0x1d443081b3032e 0x14040848b4d002e 0x1406184070e02) (w 0x5e03480090096 0x4a414484150c25 0x1fa00cc1090642 0x1d41b5401b8a02)))) (w 0x6400d802190be 0x30c1be86550212 0x5c004804b000a 0x2f))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1787947744971800582),(2,1761313),(3,15704342625),(4,1892384),(5,136904768675993),(6,968387732626915470),(7,16712024170),(8,59489240974911546821687636308655530022),(9,123615579906902096089448458),(10,57491260978446982744628228552099291151),(11,1117024664688582863),(12,74961924193767594220249143),(15,27587058931361017744600553770188536797335793025034),(16,74961924193767586703818774),(17,532371043084753985566204436625),(19,1121528813870317721),(20,7932662954980949622810),(22,50029926727699),(24,83569393745953),(25,3456778859088557796752815347297493027781689350),(26,58830448975883),(27,4237311748844727271663978747025173324639780888),(29,14160920626),(33,8275478164164698871879740156035104),(34,1777718),(35,5111783780154174600900460169854999),(37,442401),(38,14630518811),(41,12618559319404029075511),(45,1396163717200535590),(46,72544035606949261717733408),(47,508960090112991264),(48,166029410197518),(49,14020088505350335438901),(50,13651712124107216052247),(52,14698537099),(53,14631010358),(54,43433863675930),(58,1117019715073155130),(61,1010265462141227400649450840096),(63,93700274433818188128411703),(67,940946263575440282887901372443),(69,7933054828629254611086),(70,614090803115345220282978926606),(74,623997044324491785114255810714),(79,67793143044010040792711340059611332622),(80,88520417607739),(81,1080977166776803386),(82,139104396075234),(83,1504313881274138671),(86,2028466291749552971558727704526862),(96,2515298595527008082401833766887452),(97,1753174),(99,50032745381907),(100,61478782627287066269870273448305115142),(101,2028471242300489109506482273075206),(108,3689785713937504026653),(110,132506990534801),(119,8080520668986196787347),(120,43433863675926),(122,2028481147634191950828891317288966),(133,212942008510136900825406062598),(137,13577312604388663763017),(141,1472695771055865862),(143,75258989970290332513222678),(145,684599923609698330),(146,120410080510090),(148,1040445326731444279),(160,14631010331),(169,1414163272303001611),(170,222846737750257574251306500102),(173,963141228878316783730038145047),(193,1288149350664634390),(194,157232310468622),(205,563012083009773610),(213,247723820377620494),(216,1035947770726703126),(217,1540279456911474743),(219,9187406389748275994639),(221,14905419600110310195234),(228,194620672491619),(231,12618009845614806048783),(236,927771762962415638),(240,127008761233542),(243,101166680875153),(245,508963386433069073),(251,2028481148239097785172451578347543),(253,503627707215119127851786525068929511014406),(257,1414234190802993194),(266,8670956120623050604691),(269,14905446625006609326090),(270,264949393471234821048244518918),(272,1823976541990764550),(273,1841990940500246534),(277,1414190210337841178),(279,2515283741154743727621145616498722),(280,123623216985037856403734538),(282,1747451636638908488),(285,1837523629186318408),(287,1751918947952836614),(311,1842004685469474822),(323,309515235143798960622326333474),(324,47834259308566),(326,1823983689890152463),(331,1751930493898776586),(338,1657386792527921232),(343,55617081712879596664397920),(344,119850391568398),(365,18777373827514944277312637676661473286),(367,1711436585663037500),(385,15052993577442286829597),(388,2147663886),(390,15052993577442018517068),(391,1010265462141132823407404638240),(392,264950301936689651470370619406),(393,14315123814493904920648),(394,29922832695026112912244742),(395,309517352276634317415055220770),(403,91276150149420264703877134),(408,12027664488512367419398),(409,436892599731879950),(413,53332488683552),(420,30790016974870),(421,128652524388378),(427,8485934649710546903062),(435,48384350666807),(436,413),(437,50033685356566),(445,432),(446,420),(448,12175256455500821782538),(449,12175328513094859710474),(450,12175328519691929477130),(460,416),(470,15200626076826045120544),(496,65288340659811394471993479),(508,12987016787981905813536),(509,262473514573395310948597170186),(512,1085494517279621265),(515,428),(523,2147696662),(526,12470404365078758055954),(586,508960090381549647),(594,16712081577),(595,1558296054712647754),(601,53332488618016),(604,32989308665882),(616,265742617738952726),(620,311),(622,9298240006267967348906),(635,463901001410535438),(638,1288077325875019802),(639,1884387),(640,1917155),(648,436899196801646618),(649,32989308706842),(656,12322934001327489499150),(667,50031738748950),(669,128646484713515),(671,463901001343385614),(681,8855486620552029077654),(685,8195009662498192237714924686901287),(688,136904701575337),(690,32439284351002),(714,58830449360938),(721,1745010702),(728,7785300018),(729,103915124400275),(732,11585037196439035723823),(739,481918149437284378),(762,53332488609809),(765,138554908500148),(771,85216111026218),(774,59380809392170),(786,1053968761339985958),(787,13208413754460539248678),(794,1396148323836420134),(795,13208922725539660644399),(796,129207784661199),(797,100953386305342292403806222),(805,14315123789751604543522),(809,481917599413035034),(810,3449143),(811,203424282624101),(812,3514655),(813,3547451),(819,1085494517682217105),(827,1612347497450889254),(832,113253321924623),(844,129758144512172),(886,3514703),(888,12766061198457352970266),(896,3514711),(901,3514715),(907,8671005666816961405067),(916,3449191),(923,129207784521866),(1024,80273610948666),(1033,1288061931168702478),(1040,129207314784410),(1048,126450280030247),(1052,259997331267128355574866067462),(1070,136353803870266),(1132,1360149213027319825),(1138,1058459725644046478),(1142,119311441690777),(1144,126458467762203),(1160,977397681265098894),(1170,98967590600762),(1172,9298244509318241452204),(1175,11142315338119512449038),(1190,707150362641645626),(1199,120410416455834),(1206,927840490828922958),(1209,3547439),(1227,1035941169227751463),(1232,1612398074985766950),(1233,128658296299574),(1239,126454307012635),(1241,129207314391179),(1249,3449203),(1255,1035947767102824487),(1265,11142315338119445266446),(1271,1396148323836420118),(1276,1058466322848465038),(1296,3416427),(1299,9334831712004035788945),(1306,1058466323049865370),(1312,1630433370859986986),(1314,14630174747),(1315,563012083009732650),(1318,7859033637662647066764),(1320,9335174025161289031864),(1321,9187577558973267247304),(1331,9664118799),(1334,113256140496911),(1353,12765709902292852490266),(1354,136903694917813),(1355,262466865186225991416331452422),(1359,1040445877024596103),(1361,1288055334098911249),(1380,75263491412736369298186390),(1385,11585037213481465954351),(1388,13651032017342168522807),(1394,57495520299320238845096499909224529946),(1397,132505043869801),(1399,132506722099345),(1400,11437526291494759424041),(1403,65288783422205408773849233),(1405,767614100285683728870908674075),(1412,85768417001505),(1419,100949475365906288218857486),(1422,129207314858189),(1426,113253590360079),(1429,129207314800794),(1434,9335174029561080512725),(1453,75264524642109967228846280),(1462,136903762043084),(1466,16980476061),(1477,1058466322848006279),(1502,1080990361922691111),(1512,1504246261309030447),(1520,1504245711217672239),(1528,508960090314432537),(1529,1139539912234213546),(1540,119856968712215),(1541,1288072927291588630),(1551,131956025983003),(1554,1121514518004048022),(1564,103365435662481),(1577,12322906976431257542670),(1582,128658296299578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2202714 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xa5451a80c90c0d 0x74c0e6840b0832 0x270c02d85dd0bb2 0x9f41be83490caa) (w 0x26c4a6401b8212 0x1e7409489f91656 0x1d44308b09032e 0x30c00d849d0096)) (q (w 0x2e2a01cc04b000a 0x13e401c403d8136 0x5c00080090c72 0xdf432a807e802f) (w 0x2402580050186 0xa540c882da8073 0x2b642ec88a11132 0x74c0e6803909f2))) (q (q (w 0x9f402d89ef034e 0x270c32b86550212 0x12c00280c306fa 0x6401080398012) (w 0x14061804b0212 0x5e00080170012 0x4a40a5811d0065 0x140400785250ca6)) (q (w 0x72c08489ef0bfa 0xdf432a805b03a6 0x3e02580050186 0x3c31c84f90035) (w 0x2402580050186 0x16cc0ba400f8002 0x200423680e10ac2 0x12c0c583450252)))) (q (q (q (w 0x244409c40198012 0xbc012802b1592 0x6200dc52503c2 0x62c00d8345129a) (w 0xb3c034849d0012 0x12dc01e894c8033 0x1e7400c85010726 0x21840188b09032e)) (q (w 0x5c24e8009001e 0x11c401b80c0801f 0x228444c819109d6 0xa24218811d082a) (w 0xc8409481a7039a 0x42401c805b13de 0xda43bd85fd0002 0xdf44e186570caa))) (q (q (w 0x14061800f002e 0xa9200cc0090096 0x9fc0a6801f0a4e 0xb3c2d184a70c32) (w 0x11b42378289023e 0x73c27784eb08e2 0x21841b584150062 0x643ff885f10d2)) (q (w 0x1c2c4e189730cae 0xdf41bd874d0e02 0x12c0848369080e 0xef400480050186) (w 0x3e00780170002 0x94449781c90191 0xdec4b9837d1386 0x91c101830a802f))))) (q (q (q (q (w 0xa542ec401984ae 0x6449780170392 0x74c0e6826f0e46 0x196c15c81ab00b6) (w 0x51c32a89c312e6 0xdf41bd834902fa 0x62c285827d03b2 0x14061804b0212)) (q (w 0x32a00bc00f0012 0xc8c19581b3074a 0x101c3808367092a 0x177c2d8401b80ae) (w 0xb3c0aa861504fe 0x11b442e844b0656 0x148402b801b17a2 0xc40ec84070dda))) (q (q (w 0x2c9443083e50322 0x218c3ff885b10d2 0x30c0258109002e 0x6e0078009000a) (w 0xdac0a4846f0159 0x216c59288610146 0x6c0ec88630ffe 0x30c0258109002e)) (q (w 0x40078009000a 0x884391855a801f 0xb640a3826f0412 0x9f428985b902a6) (w 0xdec32d837d1386 0xc9a00bc1d3034e 0x6400b84d102fa 0xae402d8001002f)))) (q (q (q (w 0xd2432a89730cb6 0x4240c5837d06f6 0x12c13e80050186 0x3ba00cc50b0012) (w 0x2a7c40080e10b66 0x6e03483fd0cce 0x14045ad885d00a5 0x4f413684010e02)) (q (w 0x1e7400d885b1816 0x1964084818b032e 0x12c00280c3080e 0x218458480310002) (w 0x7e004800f0032 0x10fc526807907c1 0x12d418f88010876 0x7c4d98b1d042a))) (q (q (w 0x6c42d8c0b027a 0xc400081090316 0x65c3ce826d0802 0x2c242038659001e) (w 0x14061801910c2 0x217200dc0090096 0x217a00fc46d004e 0x12c084801b06d6)) (q (w 0x2184018801f0186 0x24002800f0032 0x25cc0c580168013 0xd2415c837b0cb6) (w 0x195402d827d0212 0x12c00280c306fa 0x14ec5238856801f 0x5e4d1885110a6)))))) (q (q (q (q (q (w 0x2302003c0071155 0x69c0ea88b3062e 0x5c13e865315f6 0x25cc1be86550422) (w 0x2dd4092401786f6 0x18342b4857b06e6 0x2884108884f1346 0x1a400480170732)) (q (w 0x1eac51385a88033 0x257c3f688d916ea 0x4f409f8bbd03aa 0x6413e865315f6) (w 0x25cc1be86550422 0x6e004801706f6 0x1eaa00cc019000d 0x7543f688d90342))) (q (q (w 0x194c57d813f177a 0x84400d801904fa 0x25cc1be8655000e 0x1f7200cc00906f6) (w 0x1834409857b16ea 0x6e108884f0d02 0x1741fc8097013d 0x2ef40ea89970026)) (q (w 0x4fc0a581a71062 0x6c13e865315f6 0xda438982110032 0xdf432a84070cb2) (w 0x5c30e837b12e6 0x4e24e8009000e 0x12c00781d500b5 0x1b22007c0050186)))) (q (q (q (w 0x31413b82ef0442 0x171c1158093011e 0x18340b1853715a6 0x1ac4248a450562) (w 0x196c108884f0ff6 0xdf432a800f06f6 0x273c57d40198012 0x6413e865315a6)) (q (w 0x5c30e800f0026 0xdec32a89730cb6 0x1c108800906fa 0x2dd452084b68027) (w 0x4e0098000802f 0x17742ec84350839 0x227401488c08033 0x9f407d80468037))) (q (q (w 0xc8461287d0803f 0x1b9c1c28be10a42 0x194030833304de 0x3cc0c0810501f6) (w 0xdf44e184070dda 0x860a5837b12e6 0x960788997056d 0xa54442803b0119)) (q (w 0x8240f683150576 0x75429f84f70c6a 0x1c8c37b80190392 0x604030826f0042) (w 0x270c2ac814b028e 0x41424e837b12e6 0x18e401281090186 0x195413e801309fe))))) (q (q (q (q (w 0x86004800106fa 0x2bc44b681b71109 0xa4c185864b04c2 0x18d40d18c390572) (w 0x23c1708209052e 0x21f44cb87c30f42 0x6142898565100a 0x3ec010806d1546)) (q (w 0x40098639004a 0xdf432a84070cb2 0x8613e800909fe 0x95c18582f909b9) (w 0x81c15c81a309ee 0x18d43d281811812 0x273c0f582b715f6 0x53c4788c1f0282))) (q (q (w 0x25cc1be86550002 0x9f400484ff06f6 0x154c528800c804f 0x7c03281e517e6) (w 0x2400985fd058a 0xa615c80fb01e6 0x21f44428af10c95 0x3641c18ae48057)) (q (w 0x232445b88a3075a 0xbc57881fa805f 0x1b0c37282930052 0x8fc00186350d5e) (w 0x81c104824d0492 0x20c04780c30352 0x144c2b28101020a 0x1b420b818509fa)))) (q (q (q (w 0x156413e8021004e 0x19641b480010026 0x270c32a84070e16 0x2bdc157400386fa) (w 0x13dc410825711da 0x4fc01381810fd2 0x1e9c0508013027a 0xae445488ad03d6)) (q (w 0x3ec3e480f30c6a 0x16c061827d06ae 0xdf432a80011062 0x2bc445740218012) (w 0xa5c35a80290c96 0xa4c10382090c72 0x21ec041808f051a 0x1b40c285130aca))) (q (q (w 0xd5c06181010042 0x13fc13e805b0c6a 0x195420386590026 0x2044453837d1386) (w 0x2400080031062 0x2114340863a8007 0x409e8a450c72 0x2cd42fd8a528043)) (q (w 0x9e18d8a9508ce 0x88a014c47d00bd 0xa411d83fb018e 0x22c217802710aa) (w 0x212428880150186 0x24c04788e50c72 0x21143cd80f30106 0x1b45518417030a))))))) (q (q (q (q (q (q (w 0x1964376870b0042 0x156427f8045080e 0x1fec42680090002 0x4c001884b10a6) (w 0x426c800e8007 0x2302001c003001f 0x22cc4d78317002e 0x2bec0d389cf03aa)) (q (w 0x194c13e813d029e 0x25cc1be86550422 0x241cc8a2106f6 0x2bac53340138002) (w 0x44f186770d02 0x10c07a810a802b 0xe0442b80f1061e 0x9bc3ee86e7002e))) (q (q (w 0x53c0a58147148a 0x1fec426813d027e 0x18341d383690e26 0xe645108211109e) (w 0x37442240178012 0x75c00b806d0696 0x15ec3948973002a 0x18341be837b0b2a)) (q (w 0x213c00082111346 0xc00380090026 0x10c4219833a802b 0x6ec14a85b1083a) (w 0x13dc31a820903da 0x140c0e481d50a7e 0x88439186f70032 0x4140c0806104de)))) (q (q (q (w 0x51c0a5814f04fa 0x25cc1be89c30caa 0x18e44e7401786f6 0x660008025056e) (w 0x195400c8109002d 0x42ac814f06fa 0x19200bc27d09fe 0xdf400f89c30c72)) (q (w 0x5c08480c300da 0x5400084ff014a 0x145a00cc0090006 0x6c19085151072) (w 0xa4c0158639001a 0xa5c041824d0c6a 0x6a41078209030a 0x144c32c86550e52))) (q (q (w 0x13fc203837d0aca 0x3cc000806d04fa 0x42406181050202 0xc27f80a50032) (w 0x105c0048015002e 0x360048015002e 0x15ec00e80a70add 0x5e03d808704de)) (q (w 0x25406182310085 0x3c4199801710aa 0x291431c88450d02 0x1fec426813d0296) (w 0x215c1b4877b0e26 0x1bb432c84ff014a 0x213c1be89c3080e 0x1bc41eb40178002))))) (q (q (q (q (w 0x20c31c83fd1092 0x2a8c0c288450f36 0x1964385801700da 0x13fc052840710ae) (w 0x2400a800d0002 0x4c003400d8006 0x15ec03140079096 0x18d40f685710c96)) (q (w 0x13dc10382d50412 0xa5c143877b0caa 0x22c41b4837d14da 0x29431c83571062) (w 0x229c0a5804d0002 0x2427f88a91022 0x34003884b04fa 0x30e415740138006))) (q (q (w 0x1e9c15c819f04da 0xbac55186350fd2 0x48c32c865505c2 0x22c4203837d0972) (w 0x4c00080a51062 0xc27f827d000e 0x3c004800d1096 0x40408d83308007)) (q (w 0x8ba003c109020a 0x9d410e400d8336 0xc2415b809304fe 0x1efa007c37d0caa) (w 0x42407d80c30016 0x14b4435800d001e 0x18dc31286270a4e 0x1ca443387ff10c6)))) (q (q (q (w 0x219442081d506fa 0xc43480010012 0x34197821c8017 0x1894296827f04ea) (w 0x218c0ea8637056e 0x219c42088650ffe 0x41be87290caa 0x2c00280c30212)) (q (w 0x24001884110d2 0x1c0a6834a8017 0x21043ff83bd15de 0xc442748c52801b) (w 0x3442d8b2503ee 0x219c43087ff10c6 0x149c00584070dda 0x21040ea862506aa))) (q (q (w 0xdf4394863710ca 0xd2a006c0030012 0xef45778007006a 0x149c62e88670ffe) (w 0x21040ea862506aa 0xdf4394863710ca 0xc0c2fa40078012 0x554111869d04be)) (q (w 0xd4105815b03de 0x2c94036853f09ee 0xd54006800710b6 0x218c0ea86370c4a) (w 0x219c43088650ffe 0x2c2d7837d0e52 0x404082800918ba 0x1e00080031082)))))) (q (q (q (q (q (w 0x2242938aef0f39 0x40048637164a 0xdf439480070612 0x18da003c00b0006) (w 0xc2c17c89290a4e 0x75415a82b903ce 0x4243ce800104da 0x1406181971612)) (q (w 0x1ca400580070316 0x24432837d0caa 0x1e00188611082 0x15411382210435) (w 0x4140c0853f09ee 0xa411a400b8202 0x10bc013851110d6 0x18e4476808b10be))) (q (q (w 0x23c59288e5052e 0x1e7400581850106 0x21943ff886303d6 0x13fc003855910c2) (w 0x24203865910d2 0x1efc08480c301e6 0x4001884101f6 0x3e0088026801b)) (q (w 0xfac011830d0185 0xc2c19d84b3124a 0x44c17c83131872 0x218c34c857b0b5a) (w 0x6841b4874d10d2 0x2db4007401183ce 0xb04061886b0116 0xae400887bf17e2)))) (q (q (q (w 0xad4472823f0446 0x40ea81b10126 0x2cac42f8183005a 0x218442088650ffe) (w 0x196443484ff000e 0xdf43948655080e 0xc240278083027a 0x24001800d082e)) (q (w 0x465928000801f 0xc0068309001e 0x105427584a6801b 0x1cdc42f837306d6) (w 0x13fc00387170c72 0x42400484070e16 0x3442080050186 0x2c5a007c00310c2))) (q (q (w 0x30c007885b0022 0x101c376800d000a 0x2184004886510d2 0x23c54b400d8006) (w 0x21b40c285111526 0x18e4052800b10be 0x21943ff83bd0002 0x13fc003855910c2)) (q (w 0x101c3858659001a 0x210408081050012 0x2c036400f8006 0x1ffc007885b0002) (w 0xc420800910ca 0xf62005c0070ab2 0x2bbc1fe85271342 0x75459280890f3a))))) (q (q (w 0x2c18480830002 0x24432837d0e52 0x2e00680031082 0x24942f084a510d5) (w 0xb84178857b05be 0xae40f3830b0d32 0xdf43bd8655056a 0x9b40ea886d06d2)) (q (w 0x4243ce8001014a 0x1406181971612 0x13fc006800b0316 0x21040048865000e) (w 0x310c2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h55 h57 h59 h61 h95 h96 h97 h110 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2202714 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3986 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),Z2056,Z3087⟩,⟨⟨(R Z298 u66 66),Z4109,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u57 Z1254 57),Z2242,Z3493⟩,⟨(R u15 Z524 15),(R u96 (R u95 Z1633 95) 96),(R (R (R Z2539 u97 97) u114 114) u121 121),Z3722⟩,⟨(R u15 Z735 15),Z1874,Z2757,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1071 u87 87) u93 93),Z2094,(R Z3198 u61 61)⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4129,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u82 Z1325 82),Z2283,Z3566⟩,⟨Z594,Z1746,(R Z2644 u123 123),Z3773⟩,⟨(R u96 Z817 96),Z1905,Z2793,Z3906⟩⟩,⟨⟨⟨Z184,(R (R Z4034 u91 91) u93 93),Z184,Z184⟩,(R u82 Z1120 82),(R u98 Z2157 98),(R u63 Z3270 63)⟩,⟨⟨Z406,Z4157,Z406,Z406⟩,Z1404,Z2332,Z3596⟩,⟨(R u15 Z622 15),Z1789,Z2680,Z3809⟩,⟨(R u82 Z903 82),Z1962,Z2898,Z3926⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4056 u93 93) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1222 96),Z2211,Z3395⟩,⟨Z486,Z1500,(R u63 (R u15 Z2398 15) 63),Z3651⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1828 98),Z2719,Z3841⟩,⟨(R (R Z964 u87 87) u91 91),Z2014,(R u57 Z2966 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,(R Z2063 u112 112),(R Z3096 u59 59)⟩,⟨⟨(R u15 Z308 15),Z4114,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R (R Z1287 u91 91) u93 93) u121 121),Z2257,Z3500⟩,⟨(R u15 Z531 15),(R u96 (R u95 Z1640 95) 96),(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨(R (R u15 Z750 15) u31 31),Z1881,Z2767,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4018 u87 87) u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),(R (R Z2114 u97 97) u121 121),Z3221⟩,⟨⟨Z380,(R Z4135 u112 112),Z380,Z380⟩,(R u82 Z1332 82),(R Z2299 u61 61),Z3577⟩,⟨Z601,Z1763,Z2652,Z3787⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R Z2802 u114 114),Z3910⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4040 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1132,Z2170,Z3319⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1433 96),Z2341,Z3603⟩,⟨(R u15 Z631 15),(R Z1794 u97 97),Z2690,Z3817⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1983 u55 55),(R (R Z2907 u119 119) u128 128),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4061 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1226 96),(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨Z497,Z1509,Z2446,Z3680⟩,⟨Z703,(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61),Z3854⟩,⟨(R u18 Z972 18),Z2021,(R u57 Z2972 57),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3999 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1038,(R u57 Z2070 57),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z315 15),Z4119,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u18 Z1297 18),Z2269,Z3525⟩,⟨(R (R Z559 u79 79) u91 91),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u15 Z781 15),Z1888,Z2778,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),(R u34 Z2119 34),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z395,(R Z4140 u112 112),Z395,Z395⟩,(R (R Z1363 u31 31) u59 59),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3582⟩,⟨Z612,Z1768,Z2656,Z3794⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z2870,Z3916⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4045 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1153 u31 31) u55 55),Z2185,Z3328⟩,⟨(R u65 Z437 65),Z1440,Z2345,Z3633⟩,⟨Z637,(R u34 Z1800 34),(R Z2694 u114 114),Z3829⟩,⟨Z926,Z1991,(R u57 Z2920 57),Z3936⟩⟩,⟨⟨⟨Z247,Z4081,Z247,Z247⟩,Z1235,Z2228,Z3462⟩,⟨(R Z510 u66 66),(R u96 Z1538 96),Z2456,Z3697⟩,⟨Z718,Z1850,(R (R Z2748 u119 119) u125 125),Z3861⟩,⟨(R u18 Z985 18),Z2029,Z3004,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1046,(R u57 Z2080 57),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z330,(R Z4124 u112 112),Z330,Z330⟩,Z1311,(R Z2274 u112 112),Z3542⟩,⟨Z565,(R u98 Z1735 98),Z2623,Z3762⟩,⟨Z790,Z1898,Z2783,(R Z3900 u87 87)⟩⟩,⟨⟨⟨Z172,(R Z4029 u87 87),Z172,Z172⟩,(R u82 Z1113 82),(R u34 Z2134 34),(R u63 Z3265 63)⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,Z1394,(R (R Z2327 u110 110) u125 125),Z3591⟩,⟨Z616,Z1778,Z2671,Z3803⟩,⟨(R u18 Z891 18),(R u98 Z1950 98),(R Z2881 u55 55),Z3921⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4051 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1186,(R Z2196 u59 59),Z3337⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),(R u63 Z2390 63),Z3641⟩,⟨Z653,(R u34 Z1811 34),Z2700,Z3833⟩,⟨Z937,(R (R Z2009 u111 111) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨Z287,Z4104,Z287,Z287⟩,(R u57 Z1245 57),Z2235,Z3467⟩,⟨(R u15 Z517 15),(R u96 Z1542 96),Z2488,Z3716⟩,⟨(R Z723 u110 110),Z1860,(R (R Z2752 u119 119) u125 125),Z3868⟩,⟨(R u82 Z1000 82),Z2043,(R (R Z3015 u114 114) u121 121),(R Z3982 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),(R Z2059 u112 112),(R Z3092 u59 59)⟩,⟨⟨Z300,Z4110,Z300,Z300⟩,Z1256,Z2247,Z3495⟩,⟨(R u15 Z525 15),(R u96 (R u95 Z1634 95) 96),(R u34 (R u18 Z2551 18) 34),Z3724⟩,⟨(R (R u15 Z747 15) u31 31),Z1875,Z2761,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4015,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1075 u87 87) u93 93),Z2097,(R Z3199 u61 61)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4131,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u82 Z1328 82),Z2285,Z3572⟩,⟨Z595,Z1751,(R (R Z2645 u119 119) u123 123),Z3774⟩,⟨(R u96 Z820 96),(R u34 Z1906 34),Z2794,Z3907⟩⟩,⟨⟨⟨Z185,(R Z4036 u91 91),Z185,Z185⟩,(R u82 Z1121 82),(R u98 Z2158 98),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1415 u32 32),Z2333,Z3598⟩,⟨Z624,Z1790,Z2681,Z3810⟩,⟨(R u82 Z906 82),Z1965,Z2901,Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4057 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1223 96),(R (R Z2217 u111 111) u123 123),Z3397⟩,⟨Z489,Z1506,(R u63 Z2399 63),Z3661⟩,⟨Z671,(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨(R (R Z969 u87 87) u91 91),Z2016,(R u57 Z2968 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z2064,Z3111⟩,⟨⟨(R u15 Z309 15),(R Z4115 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1288,Z2258,Z3505⟩,⟨Z536,(R (R u96 Z1658 96) u128 128),Z2594,Z3739⟩,⟨Z777,Z1882,Z2768,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4020 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),(R (R Z2115 u97 97) u121 121),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z382,(R Z4136 u112 112),Z382,Z382⟩,(R u82 Z1334 82),(R Z2300 u61 61),Z3578⟩,⟨Z605,Z1764,Z2653,Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R Z2804 u114 114),Z3912⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4041 u91 91) u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1135,Z2172,Z3321⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1437 96),Z2342,Z3613⟩,⟨(R u15 Z632 15),(R Z1795 u97 97),Z2691,Z3823⟩,⟨Z917,(R Z1984 u55 55),(R (R Z2909 u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4063 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3451⟩,⟨Z498,Z1510,Z2448,Z3684⟩,⟨Z705,(R u98 Z1839 98),Z2732,Z3858⟩,⟨(R u18 Z974 18),Z2025,Z2978,Z3953⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4000 u112 112),Z88,Z88⟩,Z1039,(R u57 Z2074 57),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z317 15),Z4120,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1299 18),(R Z2270 u112 112),Z3538⟩,⟨(R (R Z561 u79 79) u91 91),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨(R u15 Z782 15),Z1892,Z2779,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4025 u87 87) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),(R u34 Z2122 34),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z399,Z4141,Z399,Z399⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2324 u110 110) u111 111),Z3585⟩,⟨Z613,Z1769,Z2664,Z3799⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),Z2871,Z3917⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4046 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2191 u59 59),Z3331⟩,⟨(R u65 Z441 65),Z1453,Z2354,Z3635⟩,⟨Z638,(R u34 Z1801 34),(R Z2696 u114 114),Z3830⟩,⟨Z934,(R (R Z2005 u111 111) u119 119),(R u57 Z2922 57),Z3938⟩⟩,⟨⟨⟨Z275,Z4083,Z275,Z275⟩,Z1236,Z2229,Z3463⟩,⟨Z512,(R u96 Z1539 96),Z2458,Z3703⟩,⟨(R Z719 u110 110),Z1852,(R Z2749 u119 119),Z3863⟩,⟨(R u82 Z997 82),Z2031,Z3007,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1048,(R u57 Z2083 57),(R Z3123 u128 128)⟩,⟨⟨Z333,Z4125,Z333,Z333⟩,(R u82 Z1316 82),(R Z2275 u112 112),Z3543⟩,⟨Z571,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3763⟩,⟨Z795,(R Z1900 u97 97),Z2787,(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z174,(R Z4030 u87 87),Z174,Z174⟩,(R u82 Z1114 82),(R u98 Z2145 98),(R u63 Z3266 63)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,Z1398,(R (R Z2328 u111 111) u125 125),Z3593⟩,⟨Z617,Z1779,Z2673,Z3805⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1955 u110 110),(R Z2883 u55 55),(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4053 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1189,Z2198,Z3339⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u15 Z2392 15) 63),Z3642⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1813 34),Z2706,Z3835⟩,⟨Z938,(R (R Z2010 u111 111) u119 119),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z288,(R Z4105 u112 112),Z288,Z288⟩,Z1247,Z2236,Z3488⟩,⟨(R u15 Z518 15),Z1545,(R u57 Z2499 57),Z3718⟩,⟨(R u15 Z725 15),Z1866,Z2753,Z3873⟩,⟨(R u82 Z1007 82),Z2044,(R (R Z3016 u114 114) u121 121),(R Z3983 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3993,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,(R Z2061 u112 112),(R Z3093 u59 59)⟩,⟨⟨(R u15 Z302 15),Z4112,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R (R Z1283 u91 91) u93 93) u121 121),Z2252,Z3496⟩,⟨(R u15 Z529 15),(R u96 (R u95 Z1635 95) 96),(R u34 (R u18 Z2557 18) 34),Z3725⟩,⟨(R (R u15 Z748 15) u31 31),Z1877,Z2762,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,Z2103,(R Z3200 u61 61)⟩,⟨⟨Z376,Z4132,Z376,Z376⟩,(R u82 Z1329 82),Z2294,Z3574⟩,⟨Z599,Z1752,(R (R Z2646 u119 119) u123 123),Z3784⟩,⟨Z830,(R u34 Z1910 34),Z2795,Z3908⟩⟩,⟨⟨⟨Z186,(R Z4038 u91 91),Z186,Z186⟩,Z1126,(R u98 Z2163 98),Z3317⟩,⟨⟨(R u1 Z420 1),Z4160,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1420 u32 32),Z2337,Z3601⟩,⟨Z628,Z1791,Z2682,Z3813⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),Z2904,Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4059 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,(R Z2218 u111 111),Z3399⟩,⟨Z491,Z1507,(R u63 (R u15 Z2401 15) 63),Z3665⟩,⟨Z694,(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3848⟩,⟨Z970,Z2019,(R u57 Z2969 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3997,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,Z2065,Z3112⟩,⟨⟨Z310,Z4116,Z310,Z310⟩,(R u18 Z1290 18),Z2259,Z3519⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),Z2597,Z3745⟩,⟨(R u15 Z778 15),Z1886,Z2773,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4022 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),(R (R Z2116 u97 97) u121 121),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z389,(R Z4137 u112 112),Z389,Z389⟩,Z1337,(R Z2302 u61 61),Z3579⟩,⟨Z606,Z1765,Z2654,Z3792⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R Z2805 u114 114),Z3913⟩⟩,⟨⟨⟨Z194,(R Z4042 u91 91),Z194,Z194⟩,Z1141,Z2174,Z3325⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1438 96),Z2343,Z3620⟩,⟨(R u15 Z633 15),(R Z1796 u97 97),Z2692,Z3826⟩,⟨Z922,Z1985,(R (R Z2910 u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4064 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1228 96),Z2223,Z3452⟩,⟨Z504,(R Z1521 u32 32),Z2450,Z3686⟩,⟨Z711,(R u98 Z1840 98),Z2733,Z3859⟩,⟨(R u18 Z981 18),Z2026,Z2991,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4003,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1043,(R u57 Z2076 57),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z318 15),Z4122,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u18 Z1303 18),(R Z2271 u112 112),Z3539⟩,⟨(R (R Z563 u79 79) u91 91),(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3759⟩,⟨(R u15 Z784 15),Z1893,Z2781,Z3898⟩⟩,⟨⟨⟨Z139,(R Z4026 u87 87),Z139,Z139⟩,(R u82 Z1107 82),(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,(R (R Z1366 u31 31) u59 59),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3586⟩,⟨Z614,Z1770,Z2665,Z3800⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z2872,Z3918⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4048 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2193 u59 59),Z3333⟩,⟨(R u65 Z443 65),Z1455,(R u63 Z2385 63),Z3637⟩,⟨Z643,(R u34 Z1802 34),(R Z2697 u114 114),Z3831⟩,⟨Z935,(R Z2006 u111 111),(R u57 Z2932 57),Z3939⟩⟩,⟨⟨⟨Z281,(R Z4085 u112 112),Z281,Z281⟩,(R u57 Z1239 57),Z2230,Z3464⟩,⟨(R u15 Z513 15),(R u96 Z1540 96),Z2459,Z3704⟩,⟨(R Z720 u110 110),Z1854,(R (R Z2750 u119 119) u125 125),Z3864⟩,⟨(R u82 Z998 82),Z2040,Z3010,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1059,Z2086,Z3177⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4127,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u82 Z1319 82),Z2276,Z3545⟩,⟨Z584,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3764⟩,⟨Z814,(R Z1901 u97 97),Z2788,(R Z3902 u93 93)⟩⟩,⟨⟨⟨Z175,(R Z4032 u87 87),Z175,Z175⟩,(R u82 Z1115 82),(R u98 Z2151 98),(R u63 Z3267 63)⟩,⟨⟨Z404,Z4154,Z404,Z404⟩,Z1402,Z2330,Z3594⟩,⟨Z618,Z1780,Z2678,Z3806⟩,⟨(R u82 Z901 82),Z1958,(R Z2884 u55 55),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4054 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,Z2200,Z3341⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3644⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1826 98),Z2707,Z3837⟩,⟨Z940,Z2011,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,(R u57 Z1248 57),Z2240,Z3489⟩,⟨(R u15 Z519 15),Z1546,Z2511,Z3719⟩,⟨(R u15 Z726 15),Z1867,Z2755,Z3874⟩,⟨(R u82 Z1008 82),Z2047,Z3071,(R Z3984 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R Z2062 u112 112),(R Z3094 u59 59)⟩,⟨⟨(R u15 Z305 15),Z4113,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1286 u93 93) u121 121),Z2253,Z3498⟩,⟨(R u15 Z530 15),(R u96 (R u95 Z1637 95) 96),(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨(R (R u15 Z749 15) u31 31),Z1880,Z2763,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4017 u87 87) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),(R (R Z2111 u97 97) u121 121),(R Z3201 u61 61)⟩,⟨⟨Z377,(R Z4133 u112 112),Z377,Z377⟩,(R u82 Z1331 82),(R Z2297 u61 61),Z3575⟩,⟨Z600,Z1754,Z2647,Z3786⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),Z2799,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z187,(R Z4039 u91 91),Z187,Z187⟩,Z1130,(R Z2166 u110 110),Z3318⟩,⟨⟨(R u1 Z421 1),Z4161,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1432 96),Z2339,Z3602⟩,⟨(R u15 Z630 15),Z1792,Z2683,Z3816⟩,⟨(R u82 Z910 82),(R Z1982 u55 55),(R (R Z2906 u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4060 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1225 96),(R (R Z2219 u111 111) u123 123),Z3424⟩,⟨Z492,Z1508,(R u63 (R u15 Z2402 15) 63),Z3670⟩,⟨Z702,(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3849⟩,⟨(R u18 Z971 18),Z2020,(R u57 Z2971 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R u57 Z2067 57),Z3113⟩,⟨⟨(R u15 Z314 15),Z4118,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1293 18),Z2265,Z3524⟩,⟨Z547,(R u34 (R u1 Z1666 1) 34),Z2598,Z3749⟩,⟨(R u15 Z779 15),Z1887,Z2776,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2117,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z391,(R Z4139 u112 112),Z391,Z391⟩,Z1349,Z2320,Z3581⟩,⟨Z607,Z1766,Z2655,Z3793⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),Z2859,Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4044 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1151 u31 31) u55 55),Z2179,Z3327⟩,⟨(R u65 Z434 65),(R u96 Z1439 96),Z2344,Z3632⟩,⟨(R u15 Z634 15),Z1799,Z2693,Z3827⟩,⟨Z924,Z1988,(R Z2911 u128 128),Z3935⟩⟩,⟨⟨⟨Z244,Z4079,Z244,Z244⟩,(R Z1231 u87 87),Z2224,Z3460⟩,⟨(R Z509 u66 66),(R Z1526 u32 32),Z2453,Z3688⟩,⟨Z714,(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125),Z3860⟩,⟨(R u18 Z983 18),Z2028,Z3003,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1044,Z2077,(R Z3121 u123 123)⟩,⟨⟨(R u15 Z320 15),Z4123,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u18 Z1306 18),(R Z2272 u112 112),Z3540⟩,⟨(R (R Z564 u79 79) u91 91),(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3760⟩,⟨(R u15 Z786 15),Z1894,Z2782,Z3899⟩⟩,⟨⟨⟨Z141,(R Z4028 u87 87),Z141,Z141⟩,(R u82 Z1109 82),(R u34 Z2128 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,(R (R Z1367 u31 31) u59 59),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3589⟩,⟨Z615,Z1777,Z2670,Z3801⟩,⟨(R u18 Z890 18),(R u98 Z1944 98),(R Z2880 u55 55),Z3920⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4049 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R Z2195 u59 59),Z3335⟩,⟨(R u65 Z447 65),Z1464,(R u63 Z2388 63),Z3639⟩,⟨Z651,(R u34 Z1810 34),(R Z2699 u114 114),Z3832⟩,⟨Z936,(R (R Z2008 u111 111) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨Z282,Z4103,Z282,Z282⟩,(R u57 Z1242 57),Z2233,Z3465⟩,⟨Z515,(R u96 Z1541 96),Z2460,Z3706⟩,⟨(R Z721 u110 110),Z1855,(R Z2751 u125 125),Z3866⟩,⟨(R u82 Z999 82),Z2041,(R (R Z3013 u114 114) u121 121),(R Z3981 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1070 u87 87) u93 93),Z2091,Z3194⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4128,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R u82 Z1323 82),Z2281,Z3560⟩,⟨Z593,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2643 u119 119),Z3765⟩,⟨(R u96 Z815 96),(R Z1903 u97 97),Z2789,Z3904⟩⟩,⟨⟨⟨Z176,(R Z4033 u87 87),Z176,Z176⟩,(R u82 Z1119 82),(R u98 Z2152 98),(R u63 Z3269 63)⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,Z1403,Z2331,Z3595⟩,⟨(R u15 Z621 15),Z1781,Z2679,Z3808⟩,⟨(R u82 Z902 82),Z1959,Z2897,(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4055 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1208 u32 32),Z2205,Z3392⟩,⟨Z459,(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3649⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1827 98),Z2710,Z3840⟩,⟨Z941,Z2013,Z2965,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4108,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u57 Z1251 57),Z2241,Z3491⟩,⟨Z522,(R Z1551 u93 93),(R (R (R Z2538 u97 97) u114 114) u121 121),Z3721⟩,⟨(R u15 Z729 15),Z1868,Z2756,Z3875⟩,⟨(R u82 Z1009 82),Z2053,Z3085,(R Z3985 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
