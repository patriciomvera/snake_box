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
private def s2209567 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279021593) (lf 136904835915977) (lf 117657408552976)) (node (lf 82209907429036952849072136) (lf 963883583378350214) (lf 112434676557187076642734132) (lf 14630469678)) (node (lf 1288047087359016974) (lf 114912858316945) (lf 3424537) (lf 138554169589866)) (node (lf 94569476931722) (lf 14564270233) (lf 3424599) (lf 94569476931722))) (node (node (lf 10134610055) (lf 1548349) (lf 129758144512202) (lf 119856968712216)) (node (lf 10182981059645553156114) (lf 50033081278475) (lf 136905641238745) (lf 16643981366)) (node (lf 10805780625) (lf 50033618214931) (lf 3309863) (lf 10805780625)) (node (lf 1360113478899417102) (lf 51133398229021) (lf 3211625) (lf 1360113478899417102))) (node (node (lf 5033517067) (lf 1548473) (lf 139104127639725) (lf 10469810204)) (node (lf 1253401) (lf 7315497035) (lf 16980541676) (lf 16912449603)) (node (lf 30239724216359) (lf 1761367) (lf 3211577) (lf 30239724216359)) (node (lf 32439284441139) (lf 1859683) (lf 3539315) (lf 32439284441139))) (node (node (lf 918828891648401546) (lf 14228750536) (lf 132507057660081) (lf 14631067738)) (node (lf 120407060603027) (lf 114912858300559) (lf 3326211) (lf 14630559834)) (node (lf 12416524455) (lf 66526426882133) (lf 3342661) (lf 12416524455)) (node (lf 16443187381) (lf 127558852821190) (lf 3359103) (lf 16443187381)))) (node (node (node (lf 1204363) (lf 136901614280857) (lf 136905372803241) (lf 131951059927056)) (node (lf 1812127763) (lf 7047028807) (lf 139104664330421) (lf 16107044910)) (node (lf 1288081172219478030) (lf 14027448465) (lf 3440927) (lf 1288081172219478030)) (node (lf 7315365933) (lf 50033349713947) (lf 3359067) (lf 7315365933))) (node (node (lf 13355901063) (lf 68723570860077) (lf 129207784521898) (lf 131951596797976)) (node (lf 1677910035) (lf 129206509478091) (lf 136905574121656) (lf 14362001466)) (node (lf 352291) (lf 120410953375891) (lf 3408175) (lf 352291)) (node (lf 26941189365777) (lf 6376087631) (lf 3457387) (lf 26941189365777))) (node (node (lf 10403045515) (lf 1450145) (lf 139104127393965) (lf 136349911810076)) (node (lf 101715631349911) (lf 15906480331) (lf 139104597409980) (lf 126457662455886)) (node (lf 88858040197222780681601030) (lf 12617996333166656897094) (lf 3473723) (lf 88858040197222780681601030)) (node (lf 3959873587) (lf 15705333922) (lf 3375481) (lf 3959873587))) (node (node (lf 3154255887) (lf 56630687948871) (lf 132506990543024) (lf 15704809578)) (node (lf 85835946946058649289785356) (lf 114363102445710) (lf 3482023) (lf 136354072559706)) (node (lf 15637881001) (lf 66526426882073) (lf 3162443) (lf 15637881001)) (node (lf 30239992635415) (lf 127008761233574) (lf 3473791) (lf 30239992635415)))) (node (node (node (lf 4764803079) (lf 136901614182553) (lf 1117020816129196200) (lf 10200834072)) (node (lf 5570453523) (lf 15638012103) (lf 138554908508340) (lf 548918)) (node (lf 2214797329) (lf 14027399313) (lf 3178789) (lf 2214797329)) (node (lf 15906250925) (lf 12765570287405265141786) (lf 3318163) (lf 15906250925))) (node (node (lf 40133852274697) (lf 11658900734477227950124) (lf 62129722712109) (lf 10940022812)) (node (lf 3691175955) (lf 120410416439435) (lf 70926889558077) (lf 15704342586)) (node (lf 1400995) (lf 1744981) (lf 3522863) (lf 1400995)) (node (lf 62125695688721) (lf 778319) (lf 3441009) (lf 62125695688721))) (node (node (lf 13624369291) (lf 581699) (lf 1974385) (lf 442403)) (node (lf 1946378251) (lf 1695823) (lf 8658067569) (lf 138552290541646)) (node (lf 1384489) (lf 119311441748167) (lf 3309885) (lf 1384489)) (node (lf 3825639475) (lf 1892455) (lf 3473785) (lf 3825639475))) (node (node (lf 3154239495) (lf 98530627489893313900199942) (lf 203417436569650) (lf 16644333688)) (node (lf 720662262378037388) (lf 62127843434569) (lf 3391755) (lf 16643981413)) (node (lf 58827026571307) (lf 14564384969) (lf 3408207) (lf 58827026571307)) (node (lf 1396146124410372118) (lf 66527500755017) (lf 83572547584016) (lf 1396146124410372118)))) (node (node (node (lf 2617434119) (lf 1414163272303001642) (lf 1630362445917470762) (lf 10201022488)) (node (lf 14161207443) (lf 15638143177) (lf 13872528070710125199416) (lf 827446)) (node (lf 10805813393) (lf 50033618231379) (lf 3309861) (lf 10805813393)) (node (lf 26941189349391) (lf 14698561690) (lf 3342691) (lf 26941189349391))) (node (node (lf 2885804043) (lf 12684992669) (lf 139104396091627) (lf 10469531676)) (node (lf 118207768879239) (lf 1053955576194228362) (lf 14020102025498824900668) (lf 14362001475)) (node (lf 1482921) (lf 14564368595) (lf 3473719) (lf 1482921)) (node (lf 11879653521) (lf 1769632) (lf 3359091) (lf 11879653521))) (node (node (lf 24740957921293) (lf 11953940565911115726914) (lf 13577380161132188794928) (lf 1335363)) (node (lf 3959644179) (lf 12322848423588720623630) (lf 3187075) (lf 128657222615126)) (node (lf 3825606697) (lf 118761685926038) (lf 3195205) (lf 3825606697)) (node (lf 7852204085) (lf 1612345848116297766) (lf 3375485) (lf 7852204085))) (node (node (lf 44531361882121) (lf 127007486189767) (lf 8389599349) (lf 475182)) (node (lf 2214813719) (lf 62127843385361) (lf 3490065) (lf 136354877866086)) (node (lf 58827026554891) (lf 136903762043033) (lf 3178833) (lf 58827026554891)) (node (lf 31339772715033) (lf 108807751488355205353373736) (lf 9664053264) (lf 31339772715033))))) (node (node (node (node (lf 1138823) (lf 11511025036863824265240) (lf 136904835915945) (lf 119856431841296)) (node (lf 97317584773263) (lf 1035941177416278150) (lf 139104933028053) (lf 827438)) (node (lf 1288081172622163990) (lf 14027448521) (lf 3490073) (lf 136355548954736)) (node (lf 3288703019) (lf 16711884953) (lf 3473751) (lf 3288703019))) (node (node (lf 11208351879) (lf 33539064504349) (lf 129758144512170) (lf 10201374744)) (node (lf 99516339658901) (lf 99739700883462732043010058) (lf 136905641238713) (lf 16912449590)) (node (lf 1319065) (lf 5839151123) (lf 3162411) (lf 1319065)) (node (lf 1360113478899384334) (lf 68725718605853) (lf 3309929) (lf 1360113478899384334))) (node (node (lf 80396297311661228071944203) (lf 1548465) (lf 139104396091597) (lf 126454307012636)) (node (lf 84628054144109948558278664) (lf 6241787981) (lf 139104597409980) (lf 117661569302606)) (node (lf 56628540153895) (lf 48934106587207) (lf 3359035) (lf 56628540153895)) (node (lf 3691421747) (lf 7181492323) (lf 3277173) (lf 3691421747))) (node (node (lf 1171471) (lf 1630279) (lf 132506789224625) (lf 1335397)) (node (lf 120407060603019) (lf 114363102478534) (lf 3350935) (lf 126458467762266)) (node (lf 15637749927) (lf 48934106603545) (lf 3162439) (lf 15637749927)) (node (lf 16443220149) (lf 127558852821158) (lf 3383707) (lf 16443220149)))) (node (node (node (lf 1335435) (lf 12416524441) (lf 132506789159081) (lf 136349106503696)) (node (lf 3422740499) (lf 5973352521) (lf 138555110105300) (lf 16643981358)) (node (lf 1318945) (lf 16174948557) (lf 3473695) (lf 1318945)) (node (lf 11879686315) (lf 12765570287955625001034) (lf 3391835) (lf 11879686315))) (node (node (lf 13356032135) (lf 68723570860061) (lf 1941613) (lf 136349643374616)) (node (lf 3691192343) (lf 113813212455051) (lf 136905573990584) (lf 14630469690)) (node (lf 417827) (lf 981902380739747986) (lf 3440943) (lf 417827)) (node (lf 62125695688749) (lf 778331) (lf 3506539) (lf 62125695688749))) (node (node (lf 11476787339) (lf 12685090977) (lf 1080994218401956012) (lf 138548935098396)) (node (lf 7969822190145161576596) (lf 15906513101) (lf 1056863) (lf 128656685744206)) (node (lf 88859811084653856798556166) (lf 12617996333166656897046) (lf 3506491) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 827491) (lf 3408249) (lf 3691405331))) (node (node (lf 5301739535) (lf 47834057990151) (lf 132506722107568) (lf 16107044899)) (node (lf 85837127537679366701088780) (lf 113813011087502) (lf 3514795) (lf 138553095848026)) (node (lf 1400875) (lf 66526426865689) (lf 3244363) (lf 1400875)) (node (lf 1396146674501828646) (lf 1908841) (lf 3506559) (lf 1396146674501828646)))) (node (node (node (lf 1543626759) (lf 1116994424494424216) (lf 1117024664621220008) (lf 10939990040)) (node (lf 82814444134824463330082835) (lf 13490512009) (lf 2039929) (lf 13825065014)) (node (lf 18143888220177) (lf 16174948497) (lf 3195173) (lf 18143888220177)) (node (lf 12684992653) (lf 120410684874907) (lf 3514795) (lf 12684992653))) (node (node (lf 900812294652502150) (lf 11658900734476825231388) (lf 68726792478765) (lf 10469359644)) (node (lf 5838659603) (lf 129206509461643) (lf 70926889361469) (lf 16107044922)) (node (lf 1859747) (lf 6241820755) (lf 3359031) (lf 1859747)) (node (lf 62125695672337) (lf 14564335777) (lf 3457393) (lf 62125695672337))) (node (node (lf 13624500363) (lf 614467) (lf 70926083956785) (lf 1335350)) (node (lf 3959660571) (lf 44535523139655) (lf 8658034801) (lf 119861129461846)) (node (lf 3288670247) (lf 119311441748119) (lf 3350935) (lf 3288670247)) (node (lf 3557187605) (lf 57731273482279) (lf 3539321) (lf 3557187605))) (node (node (lf 5301985295) (lf 98531217785703672605851654) (lf 203417436438578) (lf 16912449571)) (node (lf 846764701413228692) (lf 44535523123217) (lf 3457291) (lf 16912449637)) (node (lf 58827831877675) (lf 16711885015) (lf 3457359) (lf 58827831877675)) (node (lf 1515577) (lf 66527500754985) (lf 85771570872336) (lf 1515577)))) (node (node (node (lf 4764917767) (lf 1414163272303001626) (lf 1630362445917274154) (lf 10201096216)) (node (lf 14161240211) (lf 1663051) (lf 13872528070710125068344) (lf 15435874358)) (node (lf 10805813393) (lf 5839167571) (lf 3326245) (lf 10805813393)) (node (lf 26941189316623) (lf 14698496154) (lf 3359079) (lf 26941189316623))) (node (node (lf 5033287691) (lf 16980091053) (lf 132507057873101) (lf 113260167282716)) (node (lf 83573018345606) (lf 1053962173263995018) (lf 14020102025498824769596) (lf 15704342595)) (node (lf 1482925) (lf 16443416787) (lf 3506487) (lf 1482925)) (node (lf 16174686377) (lf 1704096) (lf 3391859) (lf 16174686377))) (node (node (lf 42333143965709) (lf 1679561) (lf 13577380161131920359472) (lf 13825761358)) (node (lf 6107127827) (lf 12322848423588720590862) (lf 3195139) (lf 131955757547606)) (node (lf 7046832169) (lf 118761685827734) (lf 3227973) (lf 7046832169)) (node (lf 7852236853) (lf 1612345848116068390) (lf 3391869) (lf 7852236853))) (node (node (lf 44533509398537) (lf 127008023060679) (lf 8121131093) (lf 548910)) (node (lf 2214813711) (lf 12396716465226540220488) (lf 3424531) (lf 138553901154406)) (node (lf 58827831861259) (lf 16711885013) (lf 3211601) (lf 58827831861259)) (node (lf 66524279136297) (lf 136905372803303) (lf 9664118800) (lf 66524279136297))))) (node (node (node (node (lf 1204359) (lf 12416622745) (lf 128108608430249) (lf 126453501706256)) (node (lf 7674638256168252850312) (lf 1035945575462789254) (lf 139104933028021) (lf 15435874350)) (node (lf 1288081172622163982) (lf 132505178595529) (lf 3391773) (lf 138554572243056)) (node (lf 4094009387) (lf 9150562459341049888920) (lf 3490135) (lf 4094009387))) (node (node (lf 13355835527) (lf 68723570860085) (lf 129758144315562) (lf 126454038577176)) (node (lf 117108525703317) (lf 99740291233316286277107722) (lf 136904835801273) (lf 548922)) (node (lf 1319057) (lf 6107586579) (lf 3309867) (lf 1319057)) (node (lf 1360112928808026126) (lf 68725718556701) (lf 3359083) (lf 1360112928808026126))) (node (node (lf 10403029131) (lf 1548449) (lf 139104396091565) (lf 128653330300956)) (node (lf 84628054252200188107210772) (lf 5436448781) (lf 16980541628) (lf 119860592590926)) (node (lf 30239724199943) (lf 48934106488855) (lf 3391803) (lf 30239724199943)) (node (lf 3959857203) (lf 106993846205060452603936802) (lf 3342709) (lf 3959857203))) (node (node (lf 1140973579) (lf 47834058006599) (lf 132506990739664) (lf 15436374118)) (node (lf 85772310036618) (lf 936862535504150670) (lf 3416479) (lf 128657491050586)) (node (lf 15637815465) (lf 66526426882121) (lf 3211591) (lf 15637815465)) (node (lf 31339772796967) (lf 1044962122311188646) (lf 3408255) (lf 31339772796967)))) (node (node (node (lf 1335443) (lf 16711622825) (lf 136904835670185) (lf 138548129792016)) (node (lf 3422773267) (lf 14027399367) (lf 138555110105268) (lf 16912449582)) (node (lf 2214830105) (lf 14027432081) (lf 3490079) (lf 2214830105)) (node (lf 12684992683) (lf 12765570287955625000986) (lf 3490139) (lf 12684992683))) (node (node (lf 13745036271623) (lf 68723570810909) (lf 68727060930667) (lf 138548666662936)) (node (lf 5838675991) (lf 129207314784459) (lf 136904768684216) (lf 827450)) (node (lf 811043) (lf 117661972979858) (lf 3457327) (lf 811043)) (node (lf 26941189333009) (lf 6376054863) (lf 3285391) (lf 26941189333009))) (node (node (lf 13624270987) (lf 12685025441) (lf 1135037413930401964) (lf 376867)) (node (lf 1269787) (lf 14027432077) (lf 25636634718) (lf 131955220676686)) (node (lf 127004935774343) (lf 12617996333166656798742) (lf 3522875) (lf 127004935774343)) (node (lf 3959840787) (lf 860261) (lf 3424633) (lf 3959840787))) (node (node (lf 43433863553039) (lf 56630151012359) (lf 7852417075) (lf 16107462768)) (node (lf 85837127663781805736280084) (lf 1712209) (lf 3547567) (lf 15704342629)) (node (lf 32438747504683) (lf 14564384981) (lf 3293515) (lf 32438747504683)) (node (lf 1396146674501828630) (lf 66528037642343) (lf 3539327) (lf 1396146674501828630)))) (node (node (node (lf 2617368583) (lf 33539064422427) (lf 1925227) (lf 10200924184)) (node (lf 14161191059) (lf 14564335817) (lf 70926621122617) (lf 14362001462)) (node (lf 88521223381137) (lf 8855378520966094717072) (lf 3227941) (lf 88521223381137)) (node (lf 15906349229) (lf 14698561738) (lf 3162467) (lf 15906349229))) (node (node (lf 1138699) (lf 12685058205) (lf 68727060930637) (lf 10469425180)) (node (lf 3691175943) (lf 129207314768011) (lf 68727329366109) (lf 16643981370)) (node (lf 10773348927599370633250) (lf 7852433491) (lf 3408183) (lf 10773348927599370633250)) (node (lf 11879686289) (lf 1769680) (lf 3482023) (lf 11879686289))) (node (node (lf 1155085) (lf 680003) (lf 13577380161132188991568) (lf 475171)) (node (lf 6107144219) (lf 52232104534087) (lf 1729453183732744304) (lf 14362124374)) (node (lf 3825541159) (lf 118211661586583) (lf 3547567) (lf 3825541159)) (node (lf 7852171315) (lf 57731273252903) (lf 3187075) (lf 7852171315))) (node (node (lf 79174434898054) (lf 98531217821732469624815622) (lf 203416228479026) (lf 16912769148)) (node (lf 846764701413228684) (lf 62127843434513) (lf 3244301) (lf 128658296356966)) (node (lf 32438747488267) (lf 14564384921) (lf 3490127) (lf 32438747488267)) (node (lf 31339772813337) (lf 66528037642313) (lf 9663963152) (lf 31339772813337)))) (node (node (node (lf 4765048839) (lf 1414163272302936090) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 15944596496403) (lf 50033081294923) (lf 13872496542763149099064) (lf 15704342582)) (node (lf 1319069) (lf 6107603027) (lf 3162407) (lf 1319069)) (node (lf 25841409253391) (lf 68725718605909) (lf 3424615) (lf 25841409253391))) (node (node (lf 2885902347) (lf 16980091037) (lf 132507057873069) (lf 117658213859356)) (node (lf 117657945956498) (lf 1679437) (lf 14020102025498287898684) (lf 16107044931)) (node (lf 98967590600866) (lf 16443449557) (lf 3522871) (lf 98967590600866)) (node (lf 16174686353) (lf 14497218720) (lf 3424627) (lf 16174686353))) (node (node (lf 9887797121271134789642) (lf 1745097) (lf 132507057856721) (lf 14362001443)) (node (lf 3959644171) (lf 12322848423038629232654) (lf 3260675) (lf 136353804124246)) (node (lf 7046897705) (lf 118211594469526) (lf 3260741) (lf 7046897705)) (node (lf 7852171285) (lf 1612345298024710182) (lf 3416479) (lf 7852171285))) (node (node (lf 82208726765350394861289480) (lf 127008023109831) (lf 8121131061) (lf 13825065006)) (node (lf 2214780943) (lf 14027448525) (lf 3178773) (lf 131957099724906)) (node (lf 90067113590792198824411146) (lf 14564368537) (lf 3244369) (lf 90067113590792198824411146)) (node (lf 66524279136281) (lf 132506789404873) (lf 9664151568) (lf 66524279136281))))) (node (node (node (node (lf 1335431) (lf 16711622837) (lf 136905372803273) (lf 128652524994576)) (node (lf 1812111379) (lf 5436416071) (lf 136905641074869) (lf 15704342574)) (node (lf 1288081172622131214) (lf 16174948559) (lf 3408159) (lf 138555109113976)) (node (lf 4094042157) (lf 1794139) (lf 3539287) (lf 4094042157))) (node (node (lf 11208417415) (lf 33539064438813) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 1237015) (lf 120410416455883) (lf 136905574121688) (lf 13825065018)) (node (lf 319523) (lf 120410953392339) (lf 3359023) (lf 319523)) (node (lf 1450033) (lf 6376087639) (lf 3391851) (lf 1450033))) (node (node (lf 11476770955) (lf 1515681) (lf 132507057627309) (lf 131951865233436)) (node (lf 84628054252200188107210760) (lf 14027432139) (lf 16980476092) (lf 13825253454)) (node (lf 56628540203047) (lf 47834326425623) (lf 3440955) (lf 56628540203047)) (node (lf 32439284424723) (lf 15436898466) (lf 3252619) (lf 32439284424723))) (node (node (lf 1140973575) (lf 56630151028807) (lf 132506990739632) (lf 15704342563)) (node (lf 1286173) (lf 114363102478478) (lf 3449251) (lf 131956025983066)) (node (lf 12416524425) (lf 48934106505241) (lf 3342663) (lf 12416524425)) (node (lf 31339772698647) (lf 127558852591782) (lf 3441023) (lf 31339772698647)))) (node (node (node (lf 89070240874630) (lf 16711622809) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 5570256915) (lf 14564270279) (lf 136355885252788) (lf 475190)) (node (lf 2214830097) (lf 16174948553) (lf 3522847) (lf 2214830097)) (node (lf 15906218155) (lf 12765570287955624935450) (lf 3539291) (lf 15906218155))) (node (node (lf 22541666230281) (lf 68723570745373) (lf 62129722712141) (lf 10469269532)) (node (lf 47832447000599) (lf 129207314800843) (lf 2072701) (lf 15435874362)) (node (lf 1368227) (lf 119860996235410) (lf 3506479) (lf 1368227)) (node (lf 62125695688745) (lf 778327) (lf 3375473) (lf 62125695688745))) (node (node (lf 11476885643) (lf 103366442483872) (lf 1135039063399170220) (lf 1335342)) (node (lf 1946378259) (lf 1062963875027697804) (lf 8658067577) (lf 136353267253326)) (node (lf 92370185240710) (lf 12617996332616565440534) (lf 3277117) (lf 92370185240710)) (node (lf 1482805) (lf 958565) (lf 3449251) (lf 1482805))) (node (node (lf 5301723147) (lf 56630687883271) (lf 203417436569682) (lf 16643981347)) (node (lf 85837127663781805736280076) (lf 62127843434573) (lf 3383707) (lf 16107044965)) (node (lf 25841543503883) (lf 119311441764505) (lf 3342667) (lf 25841543503883)) (node (lf 1396146674501730326) (lf 62129454243913) (lf 3309953) (lf 1396146674501730326)))) (node (node (node (lf 4764852231) (lf 32439015923739) (lf 1630362445917470794) (lf 10200989720)) (node (lf 10403111059) (lf 15638077641) (lf 13872528070710125199448) (lf 14630469686)) (node (lf 10805813401) (lf 1728595) (lf 3260709) (lf 10805813401)) (node (lf 26941189349415) (lf 120410617757850) (lf 3309923) (lf 26941189349415))) (node (node (lf 1812062219) (lf 16980091061) (lf 68727060930605) (lf 10469457948)) (node (lf 5838921751) (lf 981897982156300426) (lf 14020102025498824900700) (lf 16912449594)) (node (lf 1417385) (lf 5704933397) (lf 3424567) (lf 1417385)) (node (lf 16174686381) (lf 14497218720) (lf 3539313) (lf 16174686381))) (node (node (lf 15944059559947) (lf 811075) (lf 13577380161132188991536) (lf 1335354)) (node (lf 50031738724379) (lf 12322848423588720623686) (lf 3162371) (lf 126458199326806)) (node (lf 7046766631) (lf 118761685926086) (lf 3178821) (lf 7046766631)) (node (lf 4094107701) (lf 1612345848116297798) (lf 3219847) (lf 4094107701))) (node (node (lf 1187857) (lf 118211393167559) (lf 2007157) (lf 442414)) (node (lf 846764701413179532) (lf 62127843418129) (lf 3457297) (lf 131956831289446)) (node (lf 58827831894059) (lf 119311441666201) (lf 3539279) (lf 58827831894059)) (node (lf 66524279136309) (lf 66528037642281) (lf 10939924496) (lf 66524279136309)))) (node (node (node (lf 13355786375) (lf 1414162721943142426) (lf 130307900334283) (lf 117657945423896)) (node (lf 46731190542357) (lf 58829979639883) (lf 13872528070709319761976) (lf 16107044918)) (node (lf 10805780625) (lf 6107619411) (lf 3211559) (lf 10805780625)) (node (lf 1360113478899417126) (lf 51133398294557) (lf 3457383) (lf 1360113478899417126))) (node (node (lf 5033385995) (lf 139100905906333) (lf 139104127639757) (lf 119857237147676)) (node (lf 117657945956486) (lf 5436448843) (lf 139104664527037) (lf 16643981379)) (node (lf 1368103) (lf 14564368533) (lf 3178809) (lf 1368103)) (node (lf 1080961228892078224) (lf 14497218720) (lf 3506547) (lf 1080961228892078224))) (node (node (lf 774704907479523466) (lf 1745101) (lf 132507057856689) (lf 14362632278)) (node (lf 6107389979) (lf 114912858300615) (lf 3293443) (lf 138552827412566)) (node (lf 11879653543) (lf 1777753) (lf 3293509) (lf 11879653543)) (node (lf 12685090997) (lf 128108608643271) (lf 3441021) (lf 12685090997))) (node (node (lf 82209907429036952849072140) (lf 118211393151111) (lf 8389566549) (lf 14362001454)) (node (lf 1812127759) (lf 132505178595533) (lf 3277077) (lf 136355146301546)) (node (lf 90068884532266470469812234) (lf 16711885001) (lf 3293521) (lf 90068884532266470469812234)) (node (lf 66524279119897) (lf 132506789404841) (lf 113259361976336) (lf 66524279119897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a384c29504c1 0x1a40d0470b84c6 0x1c3e2f1859a8e1b 0x40a388c5cf0a55) (w 0xc04173471381be 0x17362e785cc8603 0x149a1bbc37704c1 0xfb424b45278bc6)) (q (w 0x1b8c06f86ae8e2b 0x13bc2f084cc8e2f 0x1c6e2f185e08e33 0x1c541eb870f0b91) (w 0x178c2a1471d87da 0x1c7e274859e8a87 0x1c6c2e4472187ba 0xe52391c4cd0e37))) (q (q (w 0x58c2094725855e 0x1ca601082e88e4f 0xba4384c2c70e11 0x1cb62f185ae8e57) (w 0x13b428745e18bc2 0x13e2398c1050e5f 0x51c0cf44f98b26 0x149e29385ae8e67)) (q (w 0x17b239ac5eb0999 0x143e28784cd09da 0x1cde29685b50a15 0x41205cc0b906b5) (w 0x1cac175473981be 0x1cee0bb81a08e57 0xd6a39ec30905d1 0x166a39fc28d052a)))) (q (q (q (w 0x1cdc082459b8e5a 0x1d0621c84648e5b 0xeec3a1c3390e11 0x1d161cd83990772) (w 0xde425647478246 0x13be27785d886f3 0x15d23a4c5b50ae5 0x1d2e29785758b26)) (q (w 0x1622273c4e70a6d 0x13ac2a545898bc6 0x1d3e2ee85448e9b 0x1d342c647518a0e) (w 0x1986330800e8e9b 0x3a2c4c5890bb1 0x138c2b046578cae 0xb8a3a9c51b04b2))) (q (q (w 0x179c266475584fa 0x98417e83ba8bcf 0x1d5e1dc838106fa 0xdda3acc2a70735) (w 0x13a4296436f86de 0x1d6e17e826086ef 0x1d761d883af0d85 0x14ea299c5e30a65)) (q (w 0x14340f7875f89d6 0x16062e785808ec3 0x1d961a687638a12 0x7c23b3c4e70a11) (w 0x1da60e4850d0ebe 0x17a2329c653001d 0x1334296876b8b6a 0x14c23b6c1a30a5b))))) (q (q (q (q (w 0x7240f8453189da 0x1dc62ee85da8edf 0x1a4a275c4eb0a19 0x197c09e47738eae) (w 0x1dd62ab82588cbf 0x146a33ac6750279 0xe6a271c13509c6 0x2641cc451b8562)) (q (w 0x1de63a785348eef 0x86a3bdc1f10436 0x17742c5477d8392 0x1e063b381008eff) (w 0x1e0e36883070e09 0xb6c3c2c7490a15 0x1b6c1fd86d68f0f 0x1e2e38f85828f13))) (q (q (w 0x68c29bc7110a6d 0x18b426886288e23 0x19f43c381068f1b 0x1e461d7867e8f1f) (w 0xba4171804d00e9 0x1e563b281068f27 0xec433e47978cfe 0xebc1d586d28f33)) (q (w 0x1e7615883948f37 0xf6a3cfc3ab0dd1 0xec436747a187da 0x193e327800e8f47) (w 0x41a32dc65b001d 0x17aa3d2c1a30e6e 0x143628685eb8b26 0x11aa3d3c50f020d)))) (q (q (q (w 0x16ca3d4c2950532 0x65421245b389d2 0xb2c22747ab831a 0x16962f185a48f5b) (w 0x5dc10e47af8b92 0x4ec10947b18456 0x173c2de47b3826e 0xaea3dac5470b7b)) (q (w 0x178c2dc47b7858e 0x1ee623c84ba8bc7 0x1eee34b81470dc5 0x1ef62dd85dd0a69) (w 0x127a277c4ef0b71 0x14dc0f545b98b92 0x14dc0d247bf834a 0x1f062ea84d68a6f))) (q (q (w 0x1f0e09a80010a22 0x16ea0bcc17102f2 0x178c2e447c58bba 0x136426b80008f8f) (w 0x1366146828489af 0x8623e4c47908e5 0x14a427285450392 0xbac26c82e68f97)) (q (w 0x1f362ee852889b3 0x7240f647cf8a8a 0x1ad40bb868a8fa3 0x1f5602581808fa7) (w 0x87a3ebc30504c1 0x13b42a647d98392 0xf1e09983c689db 0x11ca274c4e90a71)))))) (q (q (q (q (q (w 0xfb424f454d8f7a 0x1f6e21c84228f7b 0x13023eec47708e1 0x15143ec47df88ee) (w 0x1f8611084c48a8b 0x1de40f547e388ee 0x1f9e21c84c08fcb 0x123a3f4c1c908e9)) (q (w 0x1e040f647eb867a 0x16ea3c0c1fd0156 0x16d42d445bb8f9a 0x13a6274859e8b53) (w 0x169a3f6c1770835 0x1fc629a87ef8bba 0x112a3f9c33b0659 0x13b410c47f588c2))) (q (q (w 0x149e29381a08fef 0x11aa2d3c7cd0b4d 0x13942a247cd834e 0x15a22a2c52909cb) (w 0xc1c1da45698baa 0x1ef626587bc8ff3 0xd6413b836d04c1 0x10b422c427786ba)) (q (w 0x16762e7859c8ff7 0xb9a3fec27d05d5 0x1d0c1ad47ff8092 0x11a40b284108e87) (w 0xcf4130480188ca 0xdb41b882609007 0x201e13f835c900b 0x982404c30708d1)))) (q (q (q (w 0x1f1c239480b86fe 0x1242406c4790936 0x203e25384ad03c2 0xd5a3bcc77903d9) (w 0xfac256481185be 0x12ac0b4840e9027 0xc0c3ad4815894e 0x10a40c787ac8eb7)) (q (w 0x184c00747ad8842 0x1f640e487788c27 0x43e085568ef3 0x71c3e1455784b2) (w 0xc3c13047c18382 0x97c1c283b8902f 0x1d4c09a481984b6 0xeec14a83b88ea7))) (q (q (w 0x207619e84c09037 0xe5240fc32d0729 0xdbc05c48218672 0xdbe15782e28173) (w 0x208e25381690955 0x209633b80690bf5 0x209e1d780ad0205 0xeea414c5dd0a0d)) (q (w 0x126a415c125061a 0x11e438dc4cd0e36 0x20be3bf85e4905b 0xbe0178201018d) (w 0x20c614e82a10aad 0x20ce14b828d07cd 0x209c41ac7510439 0x14415c483781a6))))) (q (q (q (q (w 0x41a41cc399072a 0xc5241dc1ed0ece 0x9741da83b90236 0x6ec233483d84be) (w 0x21062168416907f 0x7e00f82930065 0x41a019c3fb08d5 0x20a42c54293904a)) (q (w 0xc8418c85568b17 0xe041be82608633 0x202e1bd880a9053 0xe3a40bc30b102d) (w 0x982421c29f01aa 0x111e3d48467088e 0x183a422c0d30205 0xd72423c5f1021e))) (q (q (w 0x8c3c9484984fa 0x1443ff484b85d2 0x133428681048fff 0x213621f84208a1b) (w 0x1d7e0f6875f0b09 0x40c427c76703d9 0x1a2421c868c90a3 0x41a429c4d3099e)) (q (w 0x40a42ac34b0ec6 0x17ac2c247658eca 0x215e1a685eb899a 0x179242cc5e50999) (w 0x12dc26685db0bba 0x15862b082588bb7 0x167a2f2c5d90971 0xfb41eb84cd0ed6)))) (q (q (q (w 0x48c3ab459f8d12 0x11542cd83d68ed7 0x16162c985848b37 0x17b242bc0b710ad) (w 0x133410f885b89da 0x14f62aa853c90bb 0x155626681ed0bda 0xa61ab802906b1)) (q (w 0x217e173802505c5 0x7c2430c22b0435 0xa0c1ab48638a7a 0xd7c1ab48658052) (w 0x21a61b9881490cf 0x1c52435c3730769 0x2dc08147238e46 0x21be16583b490db))) (q (q (w 0xf5a2f0c5e10999 0x4842fc487187da 0x21d62c0834a90e7 0x100c1f181610959) (w 0x156e2ad82588807 0xf841f1802b0501 0x1c9c1f4487787d6 0xfec253472787c2)) (q (w 0x21ee091861490f3 0xe5243ec67703fa 0x46c2fc487f855a 0x220e05686149103) (w 0xbb417a8881077d 0x157e2af82589103 0xf5c1ee815707f1 0x21961b9886482af))))))) (q (q (q (q (q (q (w 0x1632442c0df0cf1 0x216c266458d8b26 0x221e05b81ec90b7 0x1a12444c7230d11) (w 0x2224342459f8b3e 0x222e06b86789113 0x108c2108053056d 0x216e42d821a856f)) (q (w 0xbb417a8873076d 0x21ce05b8676876f 0x20be266882f0719 0x412446c27d06ad) (w 0x224606a888f80d6 0xd6c2b9826305b5 0x1e9c2f480a70b6a 0x224e0358573899a))) (q (q (w 0x1e1e03587870209 0xb6c44ac06b0bf1 0x53a44bc2ed0626 0x4cc1e4414f825e) (w 0x60609881808793 0x9d238ac4d30e29 0x94c152427584a2 0xa8e12982a2854b)) (q (w 0xfe20bfc12902fd 0xf3c24043f9879a 0x52609381488903 0x52a0bec12902f9) (w 0x944139414b824e 0x9c6128827084e7 0x1c4a1e2c12d0789 0x134c38e47138756)))) (q (q (q (w 0x1f5609887d48e3b 0x20c20bcc12902f1 0x95418c425384a6 0x1e1e1d887868633) (w 0x1e5a3c7c7990f1d 0x44438947978f22 0x137e26f80009063 0x2270c4e10001)) (q (w 0x137400044db89b6 0x137627980428003 0x24a021c4f10085 0x144409a409389f6) (w 0x13ce289813489e3 0x4d227dc5150269 0x146409a45118a2e 0x144e2ac8258826b))) (q (q (w 0x133212cc55d04b1 0x17a426645158bda 0x13562f784d4899b 0x10a282c5dd0a09) (w 0x173c28040438bba 0x24e2e780928a03 0x137227bc5b509ed 0x164c28144dd8b6a)) (q (w 0x145e2ea85948a07 0x147228cc5d50ac5 0x1754291451d8baa 0x136e2eb84da8a47) (w 0x144a279c5d709e5 0x171c27d45138bae 0x15662e3855a89f7 0x1442000c5ad0001))))) (q (q (q (q (w 0x16b412c45118b5a 0x156e2c8856c84b3 0x137a2aec5910afd 0x16442af44df8b22) (w 0x13862a984e08abf 0x3a097c12f001d 0x4c400741338266 0x154e32c800e8263)) (q (w 0x3a2b1c663001d 0x19b4007456d8cca 0x1646318800e8aff 0x3a2c9c671001d) (w 0x17dc00745958cd2 0x1e003813c801f 0x4f2005c00b0279 0x95c1e2400d801a))) (q (q (w 0xb2c3fa413d8796 0x16b61d7886c878b 0x215a2dac10d106d 0x1e2c1eb45c7875e) (w 0xd941b0855e8b9f 0xd9613182e286c3 0x64409b841108d5 0x35c4304411889a)) (q (w 0x22241d4867c8bab 0x1d4a2ebc30b05fa 0x11621f8c3f107e6 0x14f40f645dd8bc2) (w 0x17a622188008bc3 0xb742f6c7850209 0x18cc03580d50bdf 0x42c092811d0bf2)))) (q (q (q (w 0xaee02682ba8bef 0x1132318c2e905c6 0x1966232846b0322 0x1314331c1950895) (w 0x12f42c4838e8ccb 0x12f611583a301ae 0xbb4189889505b1 0x19b61d188428cd3)) (q (w 0xcaa338c3c110ed 0x46c1dd432b8132 0x193a3fac30d0f17 0x20de005800d000e) (w 0x1ac2f6c5ed05b1 0x7f438d4843910a 0x1ac17a85ec90af 0x18cc06a88268bdb))) (q (q (w 0x42c091811d0c2a 0x21b608885ec90c3 0x21d6284836910e9 0xe622eec42d0bb9) (w 0xb1c1ca4877862e 0x1cd42758102910b 0xe3c1928252912b 0xb5a192c3a9071a)) (q (w 0x16241c6489984c6 0x163c39788608b13 0x226e445831f071a 0x2276103820d106d) (w 0x354413858b0719 0x162e08581230c2a 0x8ac06b85890975 0x227e17a85f88b13)))))) (q (q (q (q (q (w 0xe32450c1fd0931 0x1dfc25d85d508da 0x1c6442c85d90e9e 0x12ea451c0d70456) (w 0x4741dc48a588da 0x4742c58632914f 0x10ac21048a9863e 0xed409283149157)) (q (w 0x2ac0e48850915b 0x185433b887d0cf2 0x222c428c10b0246 0x18ca457c3b91117) (w 0x1a2c1dc88af023a 0x22c6053835a915f 0xc7c43080ad10e9 0x1d7a43ac1230c2a))) (q (q (w 0x19e41a581fd0392 0x18541af88730cee 0xdb433f831f06fa 0x21ce457868b04c2) (w 0x11ba457c26504a5 0x168a459c3c108ee 0x44442a45a38abe 0x125a45ac369015a)) (q (w 0xada338c46f0ce2 0x2b41a548b78872 0x47444586329173 0x22ee03581069117) (w 0xd2420b85a90b05 0xc7c14f82690786 0x22f6157839a8b07 0xf0c38a87af1081)))) (q (q (q (w 0xda443d47af88f2 0xa404b864e90f7 0xe541cc805106b2 0x230613088bf864e) (w 0x1cbc09188270c29 0x42c1cc80cd0a2a 0x2b42f5834a9187 0xc5c09186150bd7)) (q (w 0x230433f887b1186 0x72433b487b8772 0x217c32748c18cf2 0x1a2a1c9c3930ffe) (w 0x193e439868110f6 0x21f40f6846d0935 0x1d2433447ff8cee 0x21ee03581050a16))) (q (q (w 0x21f630a806b1169 0x15d433448c38246 0xc5c46146698e6a 0xc4c43d85f8918b) (w 0x231e45f867e90f7 0x11e442bc8570ced 0xe400b87c29193 0xfdc0e681c50306)) (q (w 0x86c10e82d905ae 0x13b42ba845508b2 0x1c6428a87350b5e 0x1304110842b0cf2) (w 0x1a0c464868d098a 0x736344864d0cf6 0x734465c2ed0775 0x3341ca829b0cfa))))) (q (q (q (q (w 0x44441348cd8732 0xeec18485f9119f 0x33446685150e5e 0x227c0e648cd8732) (w 0xe5414d867d024a 0x23343448399019a 0x14543978826839b 0x3341af88cd0216)) (q (w 0x1cbc467489f8732 0x19dc0fe849b0ba6 0x233606683130bf2 0x33446688510775) (w 0x20e43f3868d08f2 0x1ffc1a548518732 0x142427385810b9a 0xeec08580ad104e))) (q (q (w 0x33444f8851060e 0xcf433f83990c2a 0xd7c1b6833906fa 0x98443986810c9e) (w 0xeac340464f8d16 0x209e45f87908fff 0xdb43c848738ffe 0x193e130864f10e6)) (q (w 0x17e431980d3111d 0x1e460858125023a 0x1622439c5150e5e 0x10d43a945898746) (w 0xf2439348cd886e 0x94c06d810891a3 0x225c1358265068a 0x1cd4334872f0aea)))) (q (q (q (w 0x1ac32686830a2a 0x22ba06dc3130bf2 0x16041a4801b0166 0x179c33480db0f4e) (w 0x17e4035864d0d06 0xdec1dc401b8626 0xd16130864f01b7 0x19e244bc31f0cfd)) (q (w 0x228e31983a31146 0x193c130837b107a 0x19fc18f801a915f 0x19f41a2810b0662) (w 0xdec1da8681115e 0x1ac2b9864f04c2 0xbb433e83450216 0x1a0445783130bf2))) (q (q (w 0x193c130837b076a 0x11040ef88368037 0x208c25584c1098a 0xe8c2c541df8906) (w 0x1a322b9c11d0c66 0x193c1bd81df0036 0xdec456401b84c2 0xd14334864f04c2)) (q (w 0xdec1da867d053e 0x6c343864f04c2 0x474451401b8d02 0xdec0ef868d0b17) (w 0xd142c586808cd3 0x199633284c08b17 0x162c34688a38906 0x1fe434083450cd2)))))))) (q (q (q (q (q (q (q (w 0x984327837b0036 0x162e3c886788037 0x19a614d80cd0735 0x162e28a872f0b15) (w 0x12aa456c67d068a 0x234e19d88af848e 0x204a46ac37b0e4a 0x204e1768455048e)) (q (w 0x10b434684830981 0x1c642d788130856 0x1fe434488d50d0e 0x6c1da8345115a) (w 0x6e327826106f6 0x72408187510ba9 0x209a1a2c0d50156 0x6c3ff826106f6))) (q (q (w 0xe8c1c6401b8c9e 0x22442fc45d581aa 0x1454092872f1027 0x131a413c6330216) (w 0x474413489183c6 0x45c43e85f8904f 0x78c247487d8236 0xee4413867c915b)) (q (w 0xc7c33848278d02 0x16f41af85d70cfe 0x175e00d85e70b9a 0x175c1ba88570c29) (w 0x1a2c23c835f0776 0x130445684c68baf 0x6c16583ba8ce3 0x215e00d825f0ce2)))) (q (q (q (w 0x209c34085d70d1a 0x209e40e86708baf 0xfdc22d81590931 0x22b621684b682b3) (w 0xd6c1ab8099065d 0x235e12e827b11ab 0x23660e483c108e1 0x11aa13dc27b07c1)) (q (w 0x4c27048db837a 0xee16d82d70076 0xf8246ec26307c1 0x108246fc46f0782) (w 0x11d2470c43b055a 0x57c0a748c19182 0x22b623c88ac82bf 0xb62471c2b50735))) (q (q (w 0xa441f148e58536 0xa643a048e787d2 0x26c1964741852a 0xab443f88e98736) (w 0x214430a48eb84be 0x205c1da835f0702 0x1e441dc485184ba 0x1cbc0e686151052)) (q (w 0x19fc32788510a2a 0x12e20e6c2d10d16 0xd8427184350452 0x4f40e285970b32) (w 0x9a41a1846f08e6 0x18541db82d702b2 0x19ec341835f06d2 0x16cc0e684790c9a))))) (q (q (q (q (w 0x16f42e687710aea 0x179c42c8735099a 0xe5414d88510d12 0x1054345867f05a2) (w 0x230c2fc41598c9e 0x19fc3458745024a 0x73618b832d0136 0x193c12e848b02b2)) (q (w 0x175a0acc68d11d6 0xeea1a1c2d1023a 0x206c1a14361902e 0x19fc340831f10fa) (w 0x11e42c486330d16 0x19fc340831f0d1a 0xd820acc1590d16 0x7321a1c25f10e6))) (q (q (w 0xd0c327883904ba 0x97c40f41cd85a2 0x1d1400d82c701c2 0x18cc08e881b0776) (w 0x1a2421684b90456 0x1dc43458479039a 0xe42070c68710b2 0x1a0418f829f01be)) (q (w 0x1a1c42c877f01c2 0x19e4346867f02b2 0x56605688ba81c3 0x9a41a441cd8bf2) (w 0xede46486148687 0x185446f8317113d 0xe0414782991112 0x179c2de83b506be)))) (q (q (q (w 0x10d422a458988f2 0xdb41dc42ef85de 0xc2c00d443586c2 0x2352327c3b5061e) (w 0x19623c8c25d051a 0x11ca1fec25b07fa 0x10d240fc399062e 0xeda2c5c0e10b16)) (q (w 0xede1dc835f06ea 0x1ac447866905b1 0x13ac07083b70216 0x1a3434587350aea) (w 0x3862c5868905ea 0x384340888b0bad 0x1a2c168882b0bf2 0x35434043b78036))) (q (q (w 0x18cc2fc888f01c2 0x206c085811d024a 0x3861db873509d6 0x215a1dbc13d08dd) (w 0x17e22c5c0e11036 0x3342758125111e 0x19c4164839b0e6a 0x97c2c5810b01c2)) (q (w 0x175e221867081c3 0x47431981251025 0x384340873509d6 0x3862c5810b0036) (w 0x13ac09181590c29 0x5662fc810b0e6a 0x3842c583b50622 0x26c15c839a8cd3)))))) (q (q (q (q (q (w 0xcb641c832d0012 0x1cd427581250399 0x19a41c086150216 0x73633f80e10b16) (w 0x162c334c10b1125 0xed418885f905da 0x38607081cd06e2 0x12a20e6c401101d)) (q (w 0xac0a7458b88ee 0x12aa015c3e307c2 0x100c015481386be 0x215e21d842090a3) (w 0x203a13dc40104f5 0x1192439c25d080e 0x23a41ca487d8876 0x11043d584c69117))) (q (q (w 0x131c21f8260913f 0x232610784ac9177 0x53a46fc33b1071 0xd6c1f2802702c2) (w 0x52426f852087cb 0x2136156884c8293 0x23a612e8297101d 0x23ac18688930bf1)) (q (w 0xbd409285f891db 0x13c4291817c91df 0x23c61e3842682fb 0xbb41dc810b11d9) (w 0x19fa476c681076a 0x6c18883b902b2 0x17e444983b511da 0x42c476801b0622)))) (q (q (q (w 0x5661da82ed0772 0xb1c2fc88931115 0xee4085825f061a 0x224e34083b505da) (w 0x23b62f385bd08dd 0x11dc1f286850786 0xc5c19684a7095a 0x20e412e8297051a)) (q (w 0x1a1c1e488930036 0x38416883b502b2 0x33443b41598d02 0x42c05681030696) (w 0xd7c44587090776 0x13ac1c1861506f6 0x19fc34087350b0a 0x566070815906e6))) (q (q (w 0x131a0f1c1e30921 0x100a11fc441047e 0x121423788370782 0x97c00d428d88ee) (w 0x22c01d43e584ba 0x16642af8265069e 0xa840a4403b8b2e 0x22c0a9801903d2)) (q (w 0x9a41a783db05ae 0x11bc239803b027a 0x220422d8455096a 0x1a0c1ce83a30c66) (w 0xbbc18f864d0cf6 0x115447783be8077 0x1c642d7842b0596 0x10841e088c08117))))) (q (q (q (q (w 0x22c18f838b0536 0xec2c681cd0036 0x16142f3859d0b7a 0x1c642d787350aea) (w 0x1a241f2880f07d6 0x1054070868d0c9e 0xbc4129408b82b2 0x22ac25b845508fe)) (q (w 0xd3c1ed80890032 0x22c34283c704d2 0xec1c6838b0536 0x16142c6859d0b7a) (w 0x179c2d785d90aea 0x1a241f587190e6a 0x1934341864f101e 0x1a341f280e1082a))) (q (q (w 0x21aa00cc159063e 0xf7c210403b858e 0xa4400d886f0076 0x203c0ac838711aa) (w 0x38400c867f07ca 0x103c09c84908113 0x193c04488690117 0x19fc40788d50522)) (q (w 0x3840ac83870032 0xf04211401987ca 0x11dc146846f031a 0x6c21f84c70982) (w 0x11041e082b68113 0x129c23b828d08de 0x16f4044825b0802 0x3841c382d10bce)))) (q (q (q (w 0x2260ac831f0032 0x121425582091105 0x6c20688368293 0x19da0a9c43f0882) (w 0x130423b847303d2 0xf6c18f814902a6 0x844441415387d6 0x35c14d8390839b)) (q (w 0x6343198679084e 0x20dc22084c7047e 0xc7c0a484ad039a 0x16742de834f02a6) (w 0x1cd42f385850b1a 0x22434283c704d2 0x640708159063e 0x17e433483b88113))) (q (q (w 0x6c43582ed061a 0x5641c388d50522 0x384044867f07ca 0xee412584c68293) (w 0x21aa0a9c01b087e 0x5641c381530f22 0x384044867f095a 0x226200cc0190292)) (q (w 0x21841dc408985da 0x22446a414982b2 0x15d40a4867f10d6 0xe1c070873509d6) (w 0x56400c8687053e 0xc7c1a1401987ca 0x18541af85ea8113 0xdcc33f831f0706))))))) (q (q (q (q (q (q (w 0x56400c80e10293 0x38640b887c8033 0xe520a9c0ab0205 0x111426141598592) (w 0x82614d8364839b 0x84639283391115 0xf8211fc43b04c1 0xce4392424b84fa)) (q (w 0xa36031810484a7 0x602177c2a71115 0x121c255418f831e 0xbc60db889d106e) (w 0xd0e13f872906b5 0xe2e12e84831029 0xe3613e81df11a9 0x11bc23a81d50901))) (q (q (w 0xefe241826083ab 0x1c921edc4410985 0x228c13043df8676 0x103612f82ee8807) (w 0x19c2146c0cd0519 0xb9a213c261087e 0x12e15984290096 0xe4a23fc2a910ad)) (q (w 0x8c0a743938136 0x12d62898564890f 0x12de11d8237106d 0x50e1f9814307b1) (w 0x41a1f9c1e50931 0x8f426245eb816e 0xc0615483008c9f 0x1f5a334c2a905c5)))) (q (q (q (w 0x2074130472985fe 0xba23c8c4390e82 0xaee13e87550576 0x104640082c90821) (w 0xcba3ebc3ff107d 0x21a642488578672 0x9f41ad80991119 0x26c04b884890fb)) (q (w 0xf8414c87269103 0x16fe2c285be9107 0x198a2ebc25f0bad 0x198e26284c10596) (w 0xa9c3ac83930729 0x1d6618f834a8727 0xa6c13e88970721 0x2222449c2e705d2))) (q (q (w 0xc7c42a489788f2 0x98c3cb4855815a 0xa9c33f82e3015a 0x22661af880b06e6) (w 0x1d6c451c11d0775 0x22ae00c867d07ca 0xf22460c0ad0f4d 0x96c39382e30552)) (q (w 0x1a2c400889691df 0xf943ad837304fa 0x225e1af80190cfa 0x19f41f2875b0775) (w 0x9f447748f38032 0x19f41f2875b1112 0x212a444c68b0032 0xf2423483e90106))))) (q (q (q (q (w 0xb8c15482c90822 0x10ac2ed408385d2 0x11e44448083112e 0xdcc1b888050d16) (w 0x6433e83e50eb6 0x18cc34686810746 0x20e1af88f31156 0xe8c041889b0cfd)) (q (w 0x22ac319868d0d02 0xf943ad83b511e6 0x872041c0190cfa 0x143c146474d8e9a) (w 0xb9c0858351072e 0x201415383bb05c6 0x6433e83e50eb6 0xb9c0318898851b))) (q (q (w 0x202c1c182a70c2a 0x6433e83e50eb6 0x48c1c2484b8216 0x6a444c3e504b6) (w 0x1a2c24588890b12 0xf943ad83bb1096 0xa3433f80190cfa 0x1962245c68d0106)) (q (w 0x6c14c828f06de 0x122c17783e50eb6 0x6433e83e5051a 0xf943ad83b50106) (w 0x41a041c0190cfa 0x2152146c10b015a 0x18541af83bb0216 0x18c1b8867f0702)))) (q (q (q (w 0xf943ad828f05d2 0xf9421380190cfa 0x167a245c1490106 0x224c13186850786) (w 0x19f41f2875b05d2 0x35408280630032 0xeec085811d0c66 0x6433e83e50eb6)) (q (w 0x1cd42c685150e5e 0x122c34381490d16 0x12dc26441498d02 0x11a423281650942) (w 0x1d6c245c80b0886 0x6433e808307ca 0x20c2eb801a8b13 0x1d0431845898b12))) (q (q (w 0x5242c4825b051e 0x6433e83e50eb6 0xf943ad83b50106 0x2302041c0190cfa) (w 0x1854402867f0216 0xa3c17480631052 0xeec1da83930036 0x19f41f2875b0106)) (q (w 0x110c1df40198032 0x12da00dc4c7098a 0x2152041c4c7107e 0x19fc30a806b0222) (w 0x1a2c1af83730706 0x1a240de85f9099e 0xef20a4c01909a2 0x1a1a0a4c1490492)))))) (q (q (q (q (q (w 0xdcc21d867f0b06 0x1344344835f1016 0xed421584cf0d16 0xfec342814908d2) (w 0x1a2c26886890cfa 0xeea0a4c019099e 0x52423583bf8492 0x1a3426886890d02)) (q (w 0x1dfc19241498032 0x1e1c283826d04ce 0x18cc1d180d5111e 0x1934341810b023a) (w 0xfec34283b904db 0xcc4176867d0d02 0x133c345881706f6 0x1a240a483130bf2))) (q (q (w 0xc9600c868d09a2 0x10f434283c910a1 0xbc41dc846704da 0x1a24256820d113a) (w 0x1a2c1bd833109a2 0x17e41928019099e 0x52417688170626 0x1a0434684d10d12)) (q (w 0x21b20a4c0190cfa 0x185431985f901aa 0x9b6091811d024a 0x202c250843f0981) (w 0x17a192c3b505e3 0xb3c44f8425008e 0x12b2023c80b087e 0xc94023805f848e)))) (q (q (q (w 0x9b414d829f0d0e 0x1a041dd811d024a 0x134c34581490cfa 0x1ac42a40478032) (w 0x131c11e86330226 0x20ac33f86150bf2 0x202c1b983830596 0x131a136c67d06be)) (q (w 0xc5443782cf848a 0x9b41dc8125064b 0x6434484d30d16 0x160e055883a87cb) (w 0x7cc30a86770392 0x2324035810f0cf2 0x17c1dc4589895a 0x11c13683e5052e))) (q (q (w 0x1a0434484d30d16 0x173a023c1490032 0x1a1c13480890786 0xfac1fd82f10d0a) (w 0xdcc221867f08ca 0x1a041da835f1016 0x4403e40898cfa 0x1594271827500b2)) (q (w 0x127428985610402 0x73c23b839f05e6 0x20dc264838f05b2 0x173427b87490bee) (w 0x6dc12683d10efe 0x142c14f81a702ca 0x11a440085070a12 0xaf4221888f0d0e))))) (q (q (q (q (w 0x201403580d5084e 0x185431985f906da 0x48c08e81250cfe 0xa641dd810b10ea) (w 0x193433d868307d6 0xeea03ec35f0d16 0x110c402867f10ea 0xed4345807d08ca)) (q (w 0x52433e86810112 0x44c421407d808e 0x8f43438633053e 0xdf430a84c50f22) (w 0xc2c176867d067a 0x22618985f9102e 0x205c241845d0981 0x9b62ba85aa8403))) (q (q (w 0x205c2418201094d 0x12dc1ff83c68403 0x214c26382b70106 0x35443d829f0d0e) (w 0x804345811d0c66 0xc2c04483b90216 0x1a040a4804700fa 0x872023c0190cfa)) (q (w 0x111444e407d89da 0x19fc18f85728107 0x64267868b06e6 0x1a2418386810776) (w 0x226023801909a2 0x1a0433c83450ced 0x18cc09186150216 0xc1c04483bd023a)))) (q (q (q (w 0x1a3402384d10d12 0x160445c40898032 0xc7c0a4c8610a12 0xbf433f86150776) (w 0x1a0440583730706 0x2012178c35f008e 0x21d433f83458bae 0xc1c1dd80890d02)) (q (w 0x1a2c02384d30d12 0xed4178c01905e2 0xfa401380ba873f 0x21f413e83c906b6) (w 0xfa21c6c38b071a 0x120c1c58823090e 0x170c17581d50782 0xd3c12c829b04c6))) (q (q (w 0x1f142c083670722 0x14241d081490efe 0x22a4056831f0a0e 0x1a0c1c6867f10c2) (w 0x1a2c19884af0cf6 0x48c30a875b09a6 0x474319868101aa 0x641cf83070d12)) (q (w 0x11c04482f10772 0x98419c8838808f 0x52622184390113 0x9a434283fb07c1) (w 0x1ac056879704c6 0xd841e485f90216 0x20ac33f88eb0c2a 0x202c1b9838306f6))))))))) (q (q (q (q (q (q (q (q (w 0x134426786890d16 0x34c43641d586be 0x18cc2fc86890cf2 0x185408e81250916) (w 0xdec445829b0706 0x75434683bb06e6 0x96600c80470cfa 0x19fa0a4c149104d)) (q (w 0xdc43a08839118a 0x4942fc814904b6 0x96434584d30d12 0x19f40ea868d0776) (w 0x222a12cc0470032 0x202c1b9837b058e 0x524269868885e3 0x96414a82f10d16))) (q (q (w 0x6433e81d50d1a 0xdec1774149808e 0x524023880b06e6 0x96617e880a83ab) (w 0x141ff82850f25 0x12dc12680e508d6 0xce4262879d0732 0x49408e8261067a)) (q (w 0xc1c1c988050776 0x93412487a8849b 0x1a3434483070776 0x75434584cf09a6) (w 0x52602380190292 0x9a43c741d5876a 0x17a126c67d015a 0x934342828587f6)))) (q (q (q (w 0x185403588bf0cfe 0x17e41dc810b0246 0x134434488170626 0x52402380190d1a) (w 0x9360ea82ed0cfa 0xee409282970649 0x47431981d50b12 0xee409285f90cfa)) (q (w 0x9341008149049a 0x2392100c1d50292 0xc5c28583950e92 0x185417688c3051a) (w 0x11c1dc806b0246 0xc4c2fc867d0292 0x1a2c0ea84d30d12 0x205c46380190402))) (q (q (w 0x80434584d30d12 0x524023801903aa 0x1a340ef8402808f 0xc0c183868909a2) (w 0x7561da82fd0eb6 0x1a2c26987f90d11 0x640a4804703aa 0xa640b284128033)) (q (w 0x9c04c812e808f 0x13c4291817e8293 0xd6c19c872a83ab 0x23320efc80704fe) (w 0x1a5a100c3f507ee 0x11e4350424d853e 0x36406e84e0851b 0x34005865285df))))) (q (q (q (q (w 0x57e011815e85e3 0x1092178c00705e1 0x26c1ca43038596 0x2b43ca409b8736) (w 0xcae19c832a864b 0xbc2198c3090775 0x1821b3c239046a 0x3c607880f30326)) (q (w 0x64e06a83ab0209 0xfa21c6c0a70bc1 0x4fc0d143938792 0xe860e48470873f) (w 0x22e407808b1029 0xd6a1cfc531073d 0xf721f2c3570292 0x149a1fbc1ef09d2))) (q (q (w 0xba2245c7fb02ee 0x1d0c17444b78f6e 0x10ce21984b889d3 0x53a291c1850f85) (w 0x53e1f083e902c6 0x872293c1c903d5 0xce41ad45738f9e 0x86a13fc27f100e)) (q (w 0x1f3c10c45898fca 0x6822d5c1a10b3f 0x63c21045458a8a 0x169c20d418f8852) (w 0xf9a2e7c1a10b87 0x9f41f445e18532 0x53e13e814e8bef 0x201c13f8005065d)))) (q (q (q (w 0x17e61e1846e84ff 0x1a72319c7b508e5 0x6c42fe464d8392 0x19e60e484728ca7) (w 0x94612884b504e1 0x9f43fe84e91091 0x95c1e587c2896b 0xa64148835a89d3)) (q (w 0x19f60a3813c8cf7 0x692156c2ad0735 0x941f4459f8b3e 0xa4417440258046) (w 0x862182c3050cb2 0x178232cc1c1044a 0x9641dd427984f2 0x1ea411f45e18772))) (q (q (w 0x1a0641483bc847f 0x16602b80590f85 0x10a2341c3c308e1 0x17fa342c4230592) (w 0x62343c07300d2 0xbd422d468b8f32 0x1d0603987a68d1b 0x18ea3a1c0b70695)) (q (w 0x191a3c7c6a701a6 0x14523c9c6b301a6 0x1c32b47958fee 0x11323cbc00d0016) (w 0x1136233846b0596 0x1232140c8e70501 0x205c235448d898e 0x1f0e1e483e28f6f)))))) (q (q (q (q (q (w 0xb5a3e7c43908cd 0x83400342d7853e 0xb2440247e5840e 0x201e13486928fef) (w 0xc62407c3c30d35 0x2ea14ec2a1053a 0x982150c3590052 0x1d72188c30d0622)) (q (w 0x205c1fe431986ba 0x22443f3435d84ba 0xfec23343fd8872 0x208e40b83b48fcf) (w 0x68a421c1770831 0x1c84266484b8e96 0xda430c47218786 0xa5c20948518d6a))) (q (q (w 0x97412f831490a7 0x13be27784b884bb 0x1a1a42ac33b065d 0x8fa430c3070626) (w 0x12b422684a9067a 0x1d642df8474847f 0x96c18245bf863e 0x54e0868152860b)) (q (w 0x1f94005800d0b29 0xbc23f2c20d040e 0x1a52436c1bb036e 0x109243ac3af06e6) (w 0x222634e887b82d6 0x16cc1bb87fb0342 0xa4c351850b09a2 0x2b434f84c70222)))) (q (q (q (w 0xc2c16382cb0bf6 0x202c41586170d0e 0x21d433b838304b2 0x34c31a429385da) (w 0x69c14986948ff7 0xa4e1b983bf0486 0xa4e14982490771 0x33406980f50c69)) (q (w 0x1fc082805501eb 0xbc202ac4f909d6 0x1a5a0dac1b50372 0x41439c80cd0e8a) (w 0x134c34782490a1e 0xa4c350886d0d3e 0xc0a27cc1b5104a 0xe7c1f34303858e))) (q (q (w 0x98c134869b0a2a 0x1d6c34a869305b6 0x11c1ba837d05da 0x1cd42ba83b90776) (w 0x69c27c81110c2e 0x1a7c26986770492 0x209414986a110da 0x1d6a023c1b50bf6)) (q (w 0xee40dac3bb06da 0x13e640283bc873f 0xec434a839f0d25 0xc440df439f875e) (w 0x143c084486d902e 0x5dc14d88888a1f 0x11640d082d90856 0x13342d983770e92))))) (q (q (q (q (w 0x69c0de869f09a6 0xe7c14986a10d1e 0x1cc1df82ed0492 0xdf443648758cee) (w 0x4e408886170772 0x9241cf80470276 0x238c030486d877e 0x37c07a8697059a)) (q (w 0x3d61cf850d019a 0x5dc0d080550a5d 0x133c43680f50d3a 0x6fc23084c70d46) (w 0x69c03988750bf6 0x1a8434786770486 0x11c09d81390526 0xefc1768249073e))) (q (q (w 0x4e418381be80ab 0x9241cf80470276 0xc2402a8693077e 0x11e02a8693077e) (w 0x131c26282cb1005 0x6441e24055852a 0x6461a9832a81eb 0x1d0a149c4cf0f71)) (q (w 0xe9c3ac42cd875e 0xe7e1d585d48657 0x19b21dfc3b1111d 0xeac39c43c58752) (w 0x14361d785ea88c3 0x1c8a274c12d09d1 0x133c41645d589a6 0x17b61d885ec8bd7)))) (q (q (q (w 0x802336c3af1169 0xf341f84201879a 0xc961d7832487e3 0x2f605e8005017d) (w 0x122a05fc4d31159 0x14072448b89a2 0xf0c1ec46778006 0x1b4413486fa8e47)) (q (w 0xf8c47384128e73 0x13cc2a082028e87 0x1084029818089e7 0x1a1422740538846) (w 0x342c9444f8846 0xfa22a0c0070016 0x11e436f42818502 0x1d6618f846e8b27))) (q (q (w 0x1ee6222848d0399 0x4ca401c22f0269 0x20b6003800b001a 0x5f2436c00d025d) (w 0x202c1da417d830a 0x22261f6849890eb 0x223e14b82950959 0x11c2448c1bb1011)) (q (w 0xeac31044ef89de 0x225e1d8861c9127 0x1c005800d0c25 0xc5c319821e9133) (w 0x18ce1cd8395019a 0x3400580070b29 0x3400381308b2b 0x1b240a386929137))))))) (q (q (q (q (q (q (w 0x12a425f8466913b 0x12b402a846a913f 0x22ae0dd84091153 0x6a456c443098d) (w 0x101e454801b880e 0x117e261845f0951 0x1184454c0d30c7d 0x170c39d48b5820a)) (q (w 0x117c20345c382ee 0x22e61fd802a88bf 0x51c23885bb033d 0x72445c856d0786) (w 0x5dc41681a7008e 0x165432b81b7106e 0x2c00381310fb6 0x11dc242882d001a))) (q (q (w 0x101c0db88ab08be 0x11c41f5858a880f 0x51c38f85bd07b2 0x15b42a485470786) (w 0x7240bb88b90432 0x8843ed8595106e 0x1c41681310f2e 0x8dc11d800d0016)) (q (w 0x8dc11d82f1080e 0x16f4284445f880e 0x162e06f88a8890b 0x117c0dd8409113d) (w 0x1fc40f54407880e 0x101a204c1471086 0x101a00dc01b0482 0xf0c20440838106)))) (q (q (q (w 0x15b43cb82418392 0x165400d80830056 0x20b4005800d000e 0x10ac21c844505e2) (w 0x101c106820703e6 0xb0419a85a28037 0x11c4144815b07f2 0xf641ee841d08ea)) (q (w 0xf0c0bb8241033e 0x14e42d4871f06ee 0x7240f585350f8a 0x1f6c3f24083828e) (w 0x154c2b687970106 0x124c22881310ac6 0x83441682f103e6 0x81c0038407040e))) (q (q (w 0x8340058407041a 0x81c0068407040e 0x20b445c8407041a 0x20dc2038207041a) (w 0x20e203820d040e 0x101c23384a30399 0x6c041823b036e 0x2dc055861e8037)) (q (w 0x1a3c0bb869c8107 0x3cc0228060839b 0x35431b404581ee 0x186405686a880c3) (w 0x185c056869481ef 0x2c00740838106 0x34003856c801f 0x51c3d242078016))))) (q (q (q (q (w 0x17f435780ab00d2 0x1d2c16c420d8c32 0xec42f742418342 0x67c01c85228583) (w 0x34c0a940398346 0x5540ec8134833f 0xc7c33c43f9879e 0x12641e98526880f)) (q (w 0x1c6428a85c90a7a 0x102623b881287a7 0x1cec34e81470de9 0xcf41c2445f8346) (w 0x148e13482da8947 0x154e26882f50bb9 0x138a1c7c74d071d 0xe822b1c1fb03ee))) (q (q (w 0xabc04d43a18b26 0x52615881488adb 0x135a2d1c2af10bd 0xfec25445bb81ba) (w 0x17761c184aa8953 0x14522f7c31308d1 0xabc3cd407d80fa 0xc241de46578eba)) (q (w 0x1fd441483b88cf3 0x1e6c06f885a8e97 0x4743a2474d8da6 0x334069863d0fcb) (w 0x8743a881088fe3 0x37c3f886d29027 0x20de18883bc8fe3 0x1f3a42fc0b509ad)))) (q (q (q (w 0xb2c41447cf87fe 0xee402a83ba913f 0xcd619a84809153 0x216c3e280cd103d) (w 0x1aa2240c74d10b2 0xd823a6c6950392 0x3343be481f81b6 0xeec1be83109157)) (q (w 0x72442d48b98772 0x141c3a7877c917f 0x230e11d865e9183 0x8fc256833d088d) (w 0x1b6c3c487e70952 0x5040f5423f8dae 0x71c42e444783f6 0x3fc0f844a981b2))) (q (q (w 0x50427447e7834a 0x37411487e7028a 0x1964254885d0432 0x1454276853d0a62) (w 0x2c405a84e88953 0x51c1e981f103f6 0xf4e0e485150a7a 0x158c27181410a4d)) (q (w 0x8941e9813d0b32 0x197436a84150902 0x5b40ba85150a7a 0x1b621e9c1c90952) (w 0x3642dd448182ee 0x5140a084f10953 0x86432c87e70452 0x13b429e853110ba)))))) (q (q (q (q (q (w 0x202436d45638a2a 0x1b622ddc42b085a 0x2c442f448b8916 0x217e09285e09013) (w 0x1f02462c11d0bc1 0x5b40ba81450282 0xc044058678918f 0x1a43618601024a)) (q (w 0x1b62180c06300e6 0x12e418b87250b76 0x150c2de85d908e6 0x16ac10c81a70a8e) (w 0x122a2a1c4cf0392 0x1b6c30082530362 0xbb418383090eb6 0x18f408e83b90776))) (q (q (w 0xcc2245c5430456 0x16ee3008543824a 0x1d743cd848b00d2 0x1ae426785930ac6) (w 0x72436f865d0daa 0x83c04187d08917 0x69c0a3823f03e6 0xddc27381a1034a)) (q (w 0x8fe34a85490a8e 0x1804464c1250775 0x87c11f806910c2 0x1a540e486db0fe2) (w 0x1a40d885aa847f 0x217c31e86010456 0x13442b1875d118a 0x1ae424586dd047e)))) (q (q (q (w 0x72436f865d0daa 0x16f41d0423f8d2a 0x1b7c26785e707a6 0x8441dc43a18b26) (w 0x13bc115863d023a 0x1094214842b0782 0xe843ae879b0cae 0x72436f84cf0b26)) (q (w 0xe863f8885a8423 0x28c05284910bb9 0x20c1c1820f0196 0x18f4084811d014e) (w 0x13ac1d0822b042a 0x1a540e486df0e6a 0x2961c183b88147 0x42408280830216))) (q (q (w 0xee4342880a8197 0x18f4238811d0782 0x1f1410d822b0962 0x1fc406585070e9e) (w 0xc040e486df0146 0x1a540b582110dba 0x19fc11f81770db2 0x1e240d884568147)) (q (w 0x152425385b307d6 0x13bc1e8877d08ee 0x10ac1e083c70456 0x1fc4214863d0c02) (w 0x231442f84251016 0x1d743cd865711d6 0x84436e80a30996 0x8fc0b581770db2))))) (q (q (q (q (w 0x19fc34a86a90392 0x5dc3ca40a38dbe 0x84628b813c8197 0xcd423a423f89e2) (w 0x145c2e2813d08e2 0x230a19ac4f109c6 0x202427843a1846e 0x4f423e847087a7)) (q (w 0xed222bc597026a 0x1a4080448b86be 0x13be3ae850e8923 0x7ac26f814708ad) (w 0x5dc0ba816d088e 0x1f1429e80b50162 0x216428a855510ba 0x1a408887808a1f))) (q (q (w 0x1dac2a1861f0c02 0xffc3e145938eba 0x1ee432f45ab8f9e 0x16ac1d0824f040a) (w 0x73c1e942058246 0x68432f817502da 0x8140d381bb036e 0xe863b586c300e6)) (q (w 0x139c36b81ed0106 0x4fc0a3814106ee 0x1df42c485490a8e 0x164c28784d30db6) (w 0x1b5432e86950fe2 0x1f722c4c6dd0d72 0x10e43ed84c30782 0x87c0b581770db2)))) (q (q (q (w 0x1b5a261c74f0f8a 0x4fc0a380830742 0x14d422381eb03da 0x162411084c30a52) (w 0x164c28784d30db6 0x197436a86b90fe2 0x209a0f5c6dd0d2a 0xe861dd83b9113e)) (q (w 0x19fa287c30708d5 0x5b41e941eb83d6 0x1ae442e84ef02ea 0x1cc3ae865d0daa) (w 0x5b427443d38d86 0x16f40d2847102ea 0x151c05a80b106ee 0x13a610d877b0a92))) (q (q (w 0x130c0d385290345 0x13a62748221049e 0x81428382430985 0x51c0f386d70212) (w 0x125436d84e9027e 0x1fc403983d309a6 0x7ec0fb81f30eba 0x187c3b586c30246)) (q (w 0x1d340f586dd03fa 0x28c33f86950d52 0xe0c09183b883d7 0x40418086d883ef) (w 0x1de4275810b02ee 0x155429d875d0bc2 0x7240fb80830fa2 0x18020fdc7f10d2a)))))))) (q (q (q (q (q (q (q (w 0x42c27580830922 0x17842a5876b0a86 0x72442d877d0eba 0xcd2102c7f10d2a) (w 0x5dc0b681f1028e 0x14242a287c509ce 0x4440d881010a0e 0xf4c2dd81c900d2)) (q (w 0x7dc30f808303f2 0x1b540fd820503ae 0x1b6c24984af0cba 0x1fc434a81c90036) (w 0x18042a186c28203 0x40c084811100e6 0x13ac0fb861f0106 0x1fc434a877d0a96))) (q (q (w 0x12020fdc1010996 0x1d3c084821f0602 0x81629d853509d6 0x1f141bb873b0669) (w 0x142c03481b1044e 0x40c300863d0a0e 0x1b540858125023a 0x1541dc43018cba)) (q (w 0x51c18088a887a7 0x1f440f881d703f2 0x7dc30f8083040a 0x40426581fb0442) (w 0x1b6c24984af0fe2 0x7ac34a81c90036 0x28e051867f0d52 0xe6a080c7370341)))) (q (q (q (w 0x8620f5c429009e 0xc404041f782ee 0x7ee20582608103 0x1fb2102c88f0769) (w 0x202c1dc4301853e 0x120609088b88817 0x12460bb85730e75 0x69224ac26307cd)) (q (w 0x16b2261c1070e6e 0x11ca274c0b7109e 0x1a42f944098812 0x15161a0808289df) (w 0x226a2a3c073020d 0x51c3b645738016 0x1c0c21c86fe8b13 0xe4e13183928b27))) (q (q (w 0x22520c9c72f0325 0x212c29145ab81be 0xfec25645bb828e 0x1c006800e8b8b) (w 0x177606f868e801f 0x1bfa30fc4830955 0x14dc0f846578fa6 0x1c00685908a6f)) (q (w 0x342bf45918016 0x11d22bfc00b000e 0x1d4a32ec1c9063e 0x197e33586ef0d7a) (w 0x15ca2abc31b0aad 0x1c8a0b2c1650316 0x64c2c7418b828e 0xa7c06a85ec8327))))) (q (q (q (q (w 0x192406987b08ae7 0x1bf22c7c6b50e0e 0x1ada2f6c6b302ee 0x64c1e2467f88c2) (w 0x4e409d81be8327 0xf1603986a6837f 0x1aca2cfc1770b3d 0x6c42ff46538ca6)) (q (w 0x34c1df46958d9a 0x1b5e3fd868e8d73 0x1b662fe80d30be5 0x3400580070cc1) (w 0x1b7e21c87d68dbb 0x1c8e37480df0d69 0x63a39bc0690bf9 0x1e3c44a474d855e))) (q (q (w 0x10e402947538e82 0x19fe33f86ea8edb 0x17f23bcc88306b5 0x40c034860301be) (w 0x163c37f477b820e 0x1de613e87788b1f 0x1e2635b81770e01 0x223446b81490ea9)) (q (w 0x92c441872710a6 0x23520a4c74304fa 0x1d0e13e888d0676 0x21b23cac27d06b5) (w 0x16e23e1c00b000e 0x37c36245b98e32 0x41c0818073078a 0xf6e11d83da8f9f)))) (q (q (q (w 0x1caa3e9c3ed0b71 0x112446f47dd84fa 0x112626284c7091e 0x8ec220848d07b5) (w 0x3ce08c80f287b7 0x4dc0dd83ff0899 0x11a416486308233 0x1aaa220c27d0eaa)) (q (w 0x123631b844d81aa 0x1fb642287130c7d 0x6823f8c1310851 0x1b4367472d8e5a) (w 0x49c1fc47fb8c16 0xeb61d6852287f3 0xf6a16bc3a905ad 0x4ec3dc43a98276))) (q (q (w 0x5f6094817c87b7 0x1d2a291c12b118d 0x43c2b94115822a 0x1d2e09587c08ae7) (w 0x23a23a0c3b10e81 0xe9c2df47b9852a 0x182c1b485f0874f 0xed41ef825c8b7f)) (q (w 0xf7e26287eb091e 0x1242247c0ad1089 0x6c430344918456 0x1aa23e0c1770bda) (w 0x44431046a990a2 0x4442f947eb8c06 0x214e08686469097 0x217e1dd87091115)))))) (q (q (q (q (q (w 0x212a436c10d1089 0xd82423c847021a 0x22d2425c3b906fa 0xeb244dc73509d6) (w 0x654227489f85ea 0x22e623c862c889f 0x18a217cc2f90abd 0x444305485390a6)) (q (w 0x22c613188b09187 0x9c2463c47b04a1 0xbdc17c42718ace 0x1de40b1814885ef) (w 0x86a0a4c24b0bee 0xee20b1c22b01a6 0xbe6186824b900a 0xc3635385ab0d89))) (q (q (w 0xf6a3bcc5e904c1 0x6363b687db031a 0xb8c12d82c91001 0xbfc3bc43db8c62) (w 0x1ca417142ff84be 0x14402484d88e53 0x1366153839680a3 0x131a191c3230aad)) (q (w 0x208c130808b10de 0x155e153880a8117 0x1f6e1d583b10d89 0x1b32466c3b10d91) (w 0xeac37148d78762 0x238e1d586ea91bf 0x1b4232dc3b10cb5 0xeac33048e58762)))) (q (q (q (w 0x239e1d586e68cc3 0x125c131831710cd 0x178c2e688710bf2 0x132c2ec85df0e1e) (w 0xe522efc3ed0786 0x1ebc46f48119022 0xeac372486791ce 0x23be1d5860291d3)) (q (w 0xd4c4028159104d 0x4ec0ca844891e7 0x20e419386710896 0x2fe2ef80be8277) (w 0x16bc2d283c31081 0x1126265842d08aa 0x17e2225c3b10d95 0x16bc1ca85e3062e))) (q (q (w 0x11e422484550536 0x112c21684cb07da 0x17e43e387148893 0xd7c1b987a308f2) (w 0x2fe23c80be8bbf 0x1f1e1c5875b0769 0x23ba104c2090e39 0x222a38ec8e70362)) (q (w 0xc52477c25f0592 0xdc43bc48f58f72 0x1de6183837306da 0x17da148c2910505) (w 0x9f443e83e50266 0x1a5424886a691ef 0x112c1d8878f0c76 0x2342248c8e50d0e))))) (q (q (q (q (w 0xec435348d186a2 0x23ee1d885fe91f3 0xad641c82b50729 0xdcc40282cb104d) (w 0x23fe193875a91fb 0x8ac06687d90c69 0x10ac16484b9072e 0x1dc439d81a708d2)) (q (w 0x174c2e5853109da 0x1a1c0bb83eb092e 0x47426587990056 0x11e41da835f024a) (w 0xeec3ae886b0f46 0xec61d88692872f 0x1f2418b8119072d 0x178c22588050392))) (q (q (w 0x239423c849b0b92 0xec41ba889703fa 0x1d7443587a30996 0x175c47c83b506be) (w 0x1d7443583b5100a 0x2ac3e843978792 0x126c2e9853d11f2 0x1d741ba889703fa)) (q (w 0x11e4265835f0762 0x5622e9c8e50f46 0xe5c2e9867111a2 0xed4402837106da) (w 0x220a1cbc75d10d6 0x178c23783c111c2 0xd4423c849b0b92 0x109c43f88e5062e)))) (q (q (q (w 0xdb41af84cb072e 0x225c0fe880506e2 0x21ac3d183b506ea 0xe521cbc3b10eba) (w 0x178c2fc83170822 0x239423c849b0b92 0xdc41af84cb0bae 0xdd444b81fd100a)) (q (w 0x1d7443587a3076a 0x174e466844b0762 0xb4c19986c704a1 0x2fc2ef87af050e) (w 0x201415e83410892 0x1c3c1ec8871003a 0x7f41af87bd0b92 0xec43ae8375112e))) (q (q (w 0x2fe22583c307da 0xb5414383cf118d 0xc5c20b84550bf2 0x23cc33883190856) (w 0x98c00e80bf11ca 0x178c2d9887107b2 0x17242e8870f0b4a 0x174c46b83ed0f7a)) (q (w 0xd04265844b0786 0x201415e836d06be 0xed41ba889703fa 0xec43ae886b0f46) (w 0x23e200ec397119a 0x178c3e480bf8392 0xc5c46b87bd0b92 0x109c43f88e111ca))))))) (q (q (q (q (q (q (w 0xe5c46683c7003a 0xdc4402889703fa 0xed41af837506da 0x1d7443587a30762) (w 0xc5c40688e4803b 0xb2c0fe8395104e 0x20143d188970e12 0xd7c1b9837506da)) (q (w 0x9461d8875d0996 0x1a2a165c8851071 0x205c257811d0922 0x1d7416583270622) (w 0x19c4437813a85ab 0x11cc3da877c8277 0x131c06684770442 0xb1c437839b0982))) (q (q (w 0x9ee0e4827b04c2 0x22c1cd82211155 0x1f42045c25b058e 0x1cfc44780a703e6) (w 0x14f4276808b04c2 0x23341e184750b82 0xb54472813b04f6 0xec40e482510772)) (q (w 0x205c18b83c90896 0x743ae82cb064e 0x2fc128408b91f2 0x196a05fc01d0762) (w 0x4ee1cc82b5012e 0x205c193802906b2 0x4ea128c75d0616 0x1d74014835910fe)))) (q (q (q (w 0x21bc43d86328277 0x48c44b427b858e 0x1cfa165c3b103fa 0x1f2413085c1071a) (w 0x23e423c81c904f6 0xee41d887a30596 0x2fc09d8327062e 0xb5600e875d0116)) (q (w 0x13c072c11d01c9 0xb1c43782ad084a 0xc9c18882d511ea 0xee4128813b0652) (w 0x22c00e875d017e 0x4b411f404f895e 0x6cc1e683ed08fa 0x1154239847502b6))) (q (q (w 0x14d42d987c508b2 0x1cfc05387d10a72 0x19c421382cb0856 0x105417684cb0f46) (w 0x23ec3ae88fd0772 0x2fe1d881c90622 0x4b643787df04f5 0x7cc3e884770a99)) (q (w 0xa5c44780a7094e 0x2fc09682610e7e 0x94446b83b10392 0x23f409d8327062e) (w 0x22c00e804f11ca 0x201200ec8f90eba 0xd44171404f854e 0xed400e804f072a))))) (q (q (q (q (w 0x22e1d780a2809f 0x2014408404f809e 0x23fc00e804f05fa 0x76045801d009e) (w 0xaec164815f08d1 0x13e3aa85f70fba 0x5f2045c3ab0d2d 0x105c02083cd028e)) (q (w 0x70c1eb83dd0972 0x10ac0a184190392 0x20041e1868304c6 0x1dc402788df07b6) (w 0x172c38785a50bc6 0x224c0fe849b0b92 0xd7c1ba836d06e2 0x1f6c3cd84cb0ff2))) (q (q (w 0x23a43cf84790116 0x219a05fc3c9003a 0x239c23c87db0412 0x52424588df0786) (w 0x1e7c3ed879b017e 0x2fe1e4801d11d2 0x17341ec83f30d05 0x16bc2d8870f0bc6)) (q (w 0x237c1f683c308aa 0xc1c4738149085a 0x23a41e480bf05da 0x22c3ed879b0996) (w 0x2fe00e879f08f2 0x2012096c2a91009 0x4b43aa88010876 0x23da09dc7f906e2)))) (q (q (q (w 0x1d54159812d0686 0x56e0a387fe8287 0x1724131870f0f42 0xd7c096871505c6) (w 0x4b63ed808b0f36 0xed20bec3ab0d55 0x239c0a188df025a 0x11e43ed879b0276)) (q (w 0x7447180bf0f3e 0x50e402879a825b 0x21f401081230175 0x1e6c3ed827d06b6) (w 0x224c1f588a08367 0x19841f280b907ce 0x21f413e808b0996 0x2e60a1879b0fb6))) (q (q (w 0xacc3fe81b30771 0x11bc2f185c90172 0x52444683c1062e 0x50c3ed879f0f36) (w 0x48c44940b9803a 0x1ffa0d9c08b03fa 0x17442d9845b0e3a 0x132c1dc81b30932)) (q (w 0x2e446f83ed0286 0x2fc176830905fa 0x239c3cf88e308f2 0x743ed812d060e) (w 0x9c06480ba8173 0x21f42fb835b0956 0xdcc3ed827d0e86 0x56c1fb40bf8f36)))))) (q (q (q (w 0x166c1f584ad03e6 0x9dc1ab80a704c6 0x237c40a83c30676 0x23a41e4842d017e) (w 0x1ee4471808b0996 0x1d6c47382fd05da 0x3263ed879b06e6 0x1e6c1b98743115d)) (q (w 0xb7c3d6412d8fb6 0xf1c40a833b06ae 0x1fe43ad80c9025a 0xdcc43587b90772) (w 0x743ed879b0172 0xf2402781488173 0xb8c1648826809f 0x1c3c43882630c62))) (q (q (w 0x1de447387bd0b92 0x6cc02788df0786 0xed41dd835f06da 0x23a405c87db0f36) (w 0x1e6c435801d0f3e 0x1c2c438404f803a 0xcec24c85c90e1e 0x1d6c265866508ee)) (q (w 0xbf440283b90366 0xfb447483c30172 0xf243cd814911be 0x13c18388e70f3e) (w 0x64c01d0fb6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,810742502202146832),(12,770094),(13,16980582641),(14,1794143),(15,109412682498185),(18,127008760782983),(20,118761685926023),(21,127558852821160),(23,693282995252667918627511648273),(25,1121528813870252208),(28,3367548648892260790728930442054176270729756678),(29,136903627743435),(33,126033247002113479417102347),(34,61662153550824910076674192),(35,1450038),(37,1058470171206344843),(39,15705178207),(40,8486466158036507517062),(41,129758144512172),(42,139102785249468),(44,16616688715103144019930474951534026758),(47,136904768684193),(48,85768014348315),(62,4722789854223926640666),(64,673463562581079987266189926414),(65,14362542103),(68,8634062634125302005960),(69,14630510646),(73,127242468005662085500534803),(77,14698496147),(81,1753174),(82,16711418009),(92,2064479),(94,14362542231),(95,9187519004480724279391),(100,16644915295),(101,38689574254271261716135983),(109,16711852192),(112,1085496718383546573),(114,88521089106058),(120,61661120465599488792330378),(121,846763051944411281),(122,130307833077937),(123,117657945194519),(128,1292559484488859662),(138,10537345169),(140,1135039612953878697),(150,1121523315439312991),(151,91819019944070),(152,94018043199622),(153,124804368777350),(154,14905419600110310195234),(157,9150670557277180264655),(158,194620672491619),(164,9150666051479267893455),(165,10847144907794660253702),(167,1040455773166624902),(169,10551960978765352484889),(171,7302553858654636807934968194465862),(172,130306826453197),(175,11879637135),(177,1414199006430904349),(178,128105185681579),(188,2170465435547780508135207559380998),(190,14630510650),(191,10994736881380184383498),(192,11544125578),(197,13208350699117684908079),(198,1139547061341741282),(199,129207784521866),(200,119861331779735),(201,37782879876059934501347342),(207,10551960980966120595481),(217,981873237573754937),(218,119311441715360),(223,131953543487632),(230,128646484713515),(234,2150183023526277184971203076702218),(239,968387729405624455),(241,138554908508349),(245,1058470171944501387),(251,11585037196439035723823),(253,1085495617529675945),(256,2535600816102142132265419658395682),(258,136903694819512),(259,1035926881885814886),(262,4665330586136624708362962993537056),(264,213862125977699),(288,232756908816962640674497576974),(293,14430077088),(294,981843547941068854),(297,1058466323519676623),(300,136903761993935),(302,1080981022584717456),(310,2974031),(312,15052930516600733884422),(313,12027736546106405347334),(314,12027736550504451858438),(316,1040450824827379878),(319,981902930159517831),(320,8523413693231168536710),(322,1121528813870317729),(326,136347831410742),(328,1049465170840576134),(329,1711436585998450748),(334,2028466291749516073564784185065478),(336,972895731106119826),(337,12175256455500821782538),(338,12175328519691929477130),(346,986403780941152395),(347,8707921672962785788108),(352,2914918868503589240846),(358,1540279456911474743),(359,16980476065),(363,12322906976431257542726),(375,15089733922307694616582),(376,98967590600758),(379,122407908650548009959440401),(380,118211527049361),(383,76473708761179823164465352),(384,109411771653779054783848495),(385,129206643695786),(386,9298244509316563935374),(390,65894057804068092941434902),(392,14228791441),(401,2028456387020017684960776139390982),(402,3247018808625516978190),(405,1540281106246066198),(406,8634062632476437233868),(408,13892845713),(410,503638508511075218679651362702857299361826),(417,972895730972352647),(418,1139547061341593815),(430,1135039612953878729),(432,16174973088),(434,114363102478407),(435,103915124400182),(439,1058466322915647686),(443,3481903),(444,1121523864993988761),(453,9335174029561080512725),(455,232760536037143348928926007322),(457,128658363957319),(463,1558314196654506013),(464,139104865222809),(467,3615971714397513334806),(468,139104865837229),(470,12322888959833724805134),(475,13652184952591946137682),(479,1288072926284955665),(482,113253590360079),(483,1884387),(484,1917155),(489,139102248206496),(495,626472622134714147809946665104),(498,972895730300936330),(504,2454431560583041301546289728946210),(508,1819518574713471015),(510,139104396075189),(513,9335174029561348849864),(515,13651113082135461191735),(516,13651712112013326565426),(517,16711778464),(518,120410886234317),(520,623996742093032377856596467912),(531,1139547060938899656),(537,114852675792886373519163437),(538,16174997664),(544,596757829619378413292138127536),(547,11437526291494759424041),(550,119850659979291),(551,76171182140359338062487722),(555,67133518578305132504567109716080394274),(559,91282533492991351870316558),(560,1288079525166710798),(575,1085496717980852429),(576,1253521),(578,3039519),(579,11275657359),(581,1704025),(582,119857236885531),(583,86441664482177448709169177),(586,127558852329543),(593,9150688561780017922200),(596,14351864159359312551942),(602,1040449725315334286),(603,70730204160228680669446282),(606,316950432973840415854866948125),(609,28411490944058791521599502),(614,28455207006),(618,1819525176280154224),(619,14351864145614343323654),(620,986403781008269466),(621,14499438098204019736582),(622,128451098641342737766514699),(623,14942159955973048975366),(624,15089733908562725388294),(625,15089887040847405711394),(626,1878033483897847834),(627,3449143),(628,3209985700644520198170),(629,3514655),(630,3547451),(631,702640709861343247),(632,14315123789751604543522),(633,247605237042488134778759692312),(635,3481873),(636,118211460300960),(637,14647165183078376472610),(640,3449113),(641,3514649),(642,3416349),(646,1288077325875019790),(647,132506722099376),(648,14794739135668052885538),(649,14499591248083033849922),(650,28992077918),(651,3187043),(652,3187015),(653,120410416038027),(654,3186983),(657,247607957310063223079140941863),(659,1396148323836420134),(662,20335034462),(664,3547439),(665,3383607),(667,16624574905800796888285198),(670,3547447),(672,1116991675178483832),(673,1695889),(674,10201260055),(675,10551960991960700026902),(681,37783101309054662545375249),(682,4722789852024635015190),(683,1121516718302814411),(684,14647165200672710262850),(685,3318091),(686,3318097),(687,14942313105852063088706),(688,15052993570294320398402),(689,174245343079428345645767602044337928880162),(692,3187019),(694,129207314800787),(697,4169446095851568209937),(698,3514703),(703,1080962878159519856),(704,3449175),(705,28411823044005510519136270),(706,3514711),(708,38689426680315922522431502),(709,119857236893723),(710,3514715),(711,94909975115782900746747951),(712,810742502202245148),(713,9335169524304802873450),(714,1053941280395296874),(718,3449191),(719,32340979549720044529565710),(721,1058466322915647623),(723,2973999),(724,3481963),(725,4722789871266356789270),(726,1288077325875019802),(730,3210003717241516040217),(732,4722911475605470642232),(733,2089320948200596116642836349575182),(734,3449203),(735,9150269686874108518416),(737,32644945066125572801159182),(738,1121528813870317752),(739,576509136654090295),(742,3449209),(743,32644945066119525420056590),(746,4464634545523806421080),(749,4722929496601989464156),(750,6107349019),(752,16711803040),(754,15200693646216236204092),(755,28186771550),(756,76473708761179823231574216),(757,563016480183746616),(758,1080992560945946667),(759,132506990280849),(763,1040455773166624934),(777,684627416971264024),(783,1139547609419653304),(806,128649974472755),(807,16980541597),(809,1080943079298834479),(811,136355146301483),(812,11585118260682304167978),(814,13651032017342168522807),(815,594245071879327059109264850984),(817,1139544862251368657),(820,1058460275534569670),(822,4464503924086947323918),(824,139104865845460),(826,1135006073687965820),(827,10470252679),(828,118761148645521),(829,128107534688406),(830,13060772240176380764199),(831,10552672637123050078222),(832,114362900807833),(834,129207784546474),(835,113259361722383),(838,111225898279992691517685777),(842,8855364976073895190575),(852,1117010365533331514),(860,10551893426970166534161),(875,10469425179),(876,85771570864144),(878,981883686357368922),(879,1139543212648358057),(900,119311240405195),(902,1360113478899417105),(904,1400645875545718798),(905,1288079525166710806),(907,126458467762203),(908,27717009502),(909,4722911482202540408888),(911,3481959),(912,4722848424660931493926),(913,136354072559643),(914,129207314825423),(915,9150666051479267770566),(916,1085484072322023622),(917,977397681265098894),(918,28411527860067136100843534),(919,3547423),(920,1950110317845626894),(921,11142297321521979711530),(922,28723642462),(923,79168729899023),(924,9298194954321929101383),(925,11142315338119512449038),(926,113812742217870),(928,576504186167099414),(929,9039945047492867580111),(930,14698152090),(931,14698102937),(932,3481935),(933,2028404386284037923462673126735878),(934,1058470171944542346),(935,3416379),(936,2580767),(937,62265435670816832381779990),(938,1040449725382910154),(939,13892845721),(940,1666395640378908759),(941,14228791503),(943,1544765462205054998),(944,1292563883072208918),(945,2810143),(946,28413003779752411122581526),(947,2547999),(948,1292565532339650582),(949,1695897),(950,1139543212648317100),(951,1396148323769171990),(953,87971198517302),(954,14315123807345938333762),(955,120406859243667),(956,9335137995265630986447),(957,86446239531432149898231830),(958,1414163272303042586),(959,3416411),(960,36572035410388215885144078),(961,1135022013384884302),(962,2744607),(963,2951834874649145196561),(964,1135035757279698987),(965,13959930001),(966,1135039057694302232),(967,113260167282715),(968,1139543212648243404),(969,131951865233435),(970,1040450275608486038),(971,98967590600762),(973,14631485535),(974,120410617798795),(975,136354072559711),(978,28411527860064937077555214),(979,576512431497592846),(980,132505715417264),(981,129206173802669),(984,94905289007684416478355482),(985,136351858401432),(987,132506722140336),(989,1035947767102824487),(991,16926990841658739207225358),(992,72544182901655031775617067),(993,98967590600871),(994,3416435),(995,9335174029561080512719),(996,1666400589724663858),(997,1364623676401967146),(998,132506722107441),(999,86446239810655326795202582),(1000,1396148323836420118),(1001,38690090848697360352739384),(1002,11544125583),(1003,132506990731433),(1004,1414162722278686746),(1005,14631419999),(1006,8523373161384681005198),(1008,16980541501),(1009,16979501117),(1010,14698127514),(1011,767614100285683728870908674075),(1012,1666385743700254775),(1013,981868291314892833),(1014,86446239585475346231984150),(1015,3416427),(1016,8670987639219748421766),(1017,134704537428114),(1018,13758603409),(1019,130306692276427),(1020,16175005903),(1021,9150512881256066572303),(1022,1040449725315760270),(1024,9150670557827942711496),(1025,1000293334364073782189368819741),(1026,14564384972),(1027,927798153926205494),(1028,14351864157160289263626),(1029,16711885004),(1031,126451018653750),(1033,28411970635968100255842318),(1035,16174973137),(1036,1117010369090683032),(1037,1646752),(1038,139104060383445),(1039,16712081568),(1040,120411087610058),(1041,16175005908),(1042,9664118799),(1043,139104865845465),(1044,14564294809),(1045,1679505),(1046,124806650757288),(1047,4722789871818260496410),(1048,10551947470165225160721),(1049,127007620407462),(1050,1292566082363932698),(1051,118761484189841),(1052,1053962723422486732),(1053,28411823044005510519111694),(1054,1080982672120594589),(1055,132506990739625),(1056,13356005721448725102666),(1057,13355929156955920621615),(1058,10551960980964577091606),(1059,85772108693537),(1060,1040449725517127830),(1061,16174547097),(1062,1139539913509396685),(1063,1292563883072307222),(1064,1116976276444995642),(1065,1080949682677350433),(1066,134704805863570),(1067,119861331779730),(1068,27918336094),(1069,4722789854223926706202),(1070,4722789853673566847002),(1071,986407629768786080),(1072,132505177284623),(1073,1950088878576943126),(1074,9187514494833246453960),(1076,69823509840560302735933586),(1077,16711868624),(1078,10551960980964375732246),(1079,15906570445),(1080,13208413754460270772294),(1081,1135044011470029001),(1082,16711811276),(1083,14698102867),(1084,1121530463808970968),(1086,1040450275608486035),(1087,129207314825421),(1088,1040449725315375251),(1089,9150666051479267909830),(1091,1396163716999209010),(1092,113643749955257346237980728),(1093,120410886275274),(1094,1040450275608510671),(1095,136903225057464),(1096,132506990534825),(1098,576512431497625622),(1100,810742502202212376),(1101,65892213129660720711204878),(1102,1035941169227751463),(1103,100949475365900790123339790),(1105,1704093),(1106,114852675792873177769017395),(1107,1769629),(1108,16980082848),(1110,139104395829436),(1112,118761684787223),(1113,203426094669906),(1114,86446239585475346231984142),(1115,76473450479738995181469900),(1116,1134990677102207000),(1117,1139539912569716924),(1118,129207314800794),(1119,4722789854223926747162),(1120,1292566082364039194),(1121,1116971880478416921),(1122,16711803037),(1124,1704081),(1125,1310801),(1127,1288077323928805393),(1129,1121515068766970017),(1130,981903480452710598),(1132,1666456664481947703),(1133,132506722107537),(1134,127558852821063),(1135,126458467762271),(1139,131956025983071),(1141,129207314858189),(1142,576524530555273298),(1143,130306826485965),(1144,1062978720112394410),(1146,76171514195249168723312784),(1147,8523368657784717525126),(1150,139102785298641),(1151,986406530055807183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209567,get4 s2209567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee406480bf0f8d 0x13c18382fd100a 0x2e43ed879b0792 0xdc4213404f803a) (w 0x2fe43583b506da 0x1d0c064c2450989 0x13c05f88fd0772 0x743ed80b90f36)) (q (w 0x11dc3f082188287 0x17340be84990392 0x11542db85b109da 0x1084214842b02d6) (w 0x6cc176808b0996 0xfb41e388fd0772 0x239c3cf814311be 0x2e402780bf060e))) (q (q (w 0x22e00e87db0f36 0xb7c1ab833b0191 0x23f41dc875b0116 0x2e43cd804f017e) (w 0x1f1a045c01d0fb6 0x23f41dc808b025a 0x2e402780bf060e 0x7600e879b0fb6)) (q (w 0x1a3a027c3690c39 0x22e34e86350f62 0x1c1205cc2c70571 0x1c0a05fc4d3099e) (w 0x180a096c4cf09a2 0x742d587a700d6 0xe3a0a1c01d061a 0xa7c00e80d70456)))) (q (q (q (w 0x51c29681a482b7 0x2fc383417d803a 0x6ce14f8840817f 0x40a090c1210779) (w 0x87a104c01d0ec2 0x134c366423f8ea2 0x134c37e42518d9e 0x134c37342778dfe)) (q (w 0x134c37b427b8dd2 0xbd430542978df2 0x37c10d42ad89a6 0x6ce1e081b28567) (w 0x187205fc12d017d 0x18ea15dc63b021a 0x51c2fd42cb873e 0x51c34f42d58c0a))) (q (q (w 0x1ac2fe42df8dee 0x743b0854685c7 0x74417430d8156 0x40e00e81028633) (w 0xd22083c01d020d 0x740824349803a 0x42600e8108820b 0xd3a1a6c01d0699)) (q (w 0x741a5434f803a 0xe3600e83908697 0xb6a16cc01d05b1 0x7416e42db803a) (w 0xe3e00e87a685bb 0x20ea1c8c01d0f49 0x742f54397803a 0xebe00e88448757))))) (q (q (q (q (w 0x1c621d8c01d0aa9 0x7438d43cd803a 0xf6e00e851487af 0x21621eec01d0bcd) (w 0x7439a43f3803a 0x105e00e84cc87ef 0x2252224c01d10b9 0x7425e444b803a)) (q (w 0x6600e801888ab 0x23b222cc01d0e41 0x742ea4473803a 0x54e00e815288fb) (w 0x176a120c01d0481 0x7445a4491803a 0x83600e820c8933 0x67a24dc01d10b5))) (q (q (w 0x742a9419f803a 0x32e00e80ca894f 0x204a25ec01d0ac5 0x742c444cb803a) (w 0x145600e85ba899b 0x1cc203ec01d00f9 0x742c1452d803a 0x153600e88be8a6b)) (q (w 0x1f4a2a9c01d0e59 0x742614555803a 0x158e00e889a8987 0x1dea2c1c01d0fd9) (w 0x744364589803a 0x123e00e848e8b37 0x1d4a2d2c01d0b71 0x743e745b1803a)))) (q (q (q (w 0x16de00e87648b67 0x151a2d5c01d0b55 0x2b42db401d803a 0x152c27583be8a8f) (w 0x16e62c2834c8b6f 0x1a3a2ddc75f0695 0x1d8c1a745cb841a 0x12ac1b9885e8ba3)) (q (w 0x6c12280db03c6 0x11a4477826083c7 0x217a1d9c24f0766 0xdcc1bf83b30492) (w 0x118c1de43b386f6 0x1d2416c45d38492 0x41c261850b113a 0x108c041829b02d6))) (q (q (w 0x117441c8865072a 0x97c19d868705da 0x49441187f9076a 0x174c127810b0246) (w 0xecc43984ab095a 0xf1c00c801b03c6 0x174e123881e895b 0x78c25683b30b89)) (q (w 0xc7c16541e38ba6 0xb2e36186d10d8a 0x141c3a7877d0d2d 0x1bac310848f0456) (w 0x48c2c5801b0c7e 0xece0f1810b023a 0x186081871300c1 0x98c43c88b307c1)))))) (q (q (q (q (q (w 0x1604195834f06be 0x18428385090f8a 0x48c1a083fb0106 0xf8618f810b023a) (w 0x1ce4134839f0c85 0x1fe418f83410596 0x1604195834f06be 0x18428385090efe)) (q (w 0x78c00d831f07c2 0x1aaa165c10b023a 0xb2a1d9c1e30766 0x48c1a083b30106) (w 0x208a1d9c0a30597 0x91c1b984ab0676 0xece1d9837306b2 0x64404c88d3065d))) (q (q (w 0xa0a0c8c3b303c6 0xa41ab8873050a 0x78e16580a30036 0x78c141c3730145) (w 0xa0c3fc81910596 0x1a430041918596 0xa0e035810683c7 0x902142c8b105b5)) (q (w 0xb6a120c29f02ee 0x1e1416d42cb80e6 0xf8633d840e8767 0x41a1fdc0d30209) (w 0x103e03481018202 0x40a194c3291091 0x21e05480c5010e 0x424054c72f07b5)))) (q (q (q (w 0x171629181a2895b 0xdba2e9c1770891 0x1c32147c295051e 0x12dc17542958362) (w 0x17562e88108896f 0x13a22ebc439098d 0x15da2edc1c901a6 0xecc14145df8a5a)) (q (w 0x7242dd43b380d6 0xd2c3b181028b77 0x5641cd8317019a 0xa7416c41598592) (w 0x9942c087490696 0xecc284850b04d6 0xb62132c06b020e 0x2b41d9429d8f0a))) (q (q (w 0x179e40b84648bc7 0xefe16c8785077d 0xa6c06685df05b1 0x178a2efc3950732) (w 0x72429a45e384d2 0xed417682d88bd7 0xa7c082850b0e92 0x180603481048bf3)) (q (w 0x117c35784cd0d1d 0x160c03086aa88bf 0x108416382b680c3 0xda4056834a856f) (w 0x160e26886d0858f 0xa0a302c0730211 0x48c2f9860f015a 0x11aa318c10b024a))))) (q (q (q (q (w 0x16a420b463387fe 0x13441e685e48c87 0x72c0f845e5885a 0x1314241875a8cb7) (w 0x45c4254483876a 0x199614d82d88cc3 0x1a7418f829f0719 0x18d21c6c6970d26)) (q (w 0x49408e85fb0d72 0xafc151467b8216 0xefe03583be8d07 0xfda345c8050ff1) (w 0x1b0e13485b98b72 0x1a22248c4790921 0xeec092860900d2 0xafc32f46c785da))) (q (q (w 0x31c26e828b06d6 0x1404113807b0e96 0x142c02c84cb0202 0x71c0a085230a12) (w 0x8240a283af0382 0x1e4c0fe80ab0f02 0x1af434f86890d66 0x16632386ef0cd6)) (q (w 0x1c0a03dc2210995 0x47408586c700b2 0x48c31481250c12 0xccc07540599196) (w 0xa1c2af81c1813e 0x2b41a58325057a 0xed436d835f1016 0x1af425784d510d6)))) (q (q (q (w 0x48c31482ed0dde 0x182402b80590926 0x16042838505024a 0x191c06881050a12) (w 0x232c363810b023a 0xdae11586b2838f 0x191c08580ef81de 0x5ec35944dd823a)) (q (w 0xd2c18b887f0dfa 0x1b9c1da835f1016 0x15c06884dd0746 0x494304811d0c8e) (w 0x18a443586db015a 0x71c382417b8246 0x1414021858102f6 0x15c08285070a12))) (q (q (w 0x42c36382ed01a2 0x47432381250c12 0xc92021c0591196 0x21d202bc28b050e) (w 0x702068c2ed057a 0xd8c061834b00f2 0x15c068855f013e 0x135443586db015a)) (q (w 0x182417686ef0d7a 0x18a408e8647024a 0x141402c84930246 0x14242c085010a0e) (w 0x232c363810b020a 0xd7c05680c281a3 0x5ee43583b50db6 0x30e05683630185))))))) (q (q (q (q (q (q (w 0xe9404f836b01d9 0x18a408e86470383 0x41428385050246 0x1b6a0e3c6c70216) (w 0x164176828790d6 0x3ac25980e88517 0x135c04e817b00f2 0xbec160828b04d6)) (q (w 0x1af428987750af6 0x182417686ef0cd6 0x18a408e8647024a 0x141c28280430246) (w 0x42c08285090a02 0x16406881c70d8e 0x15c14340439196 0x3ba075c2ed00f3))) (q (q (w 0x3ac02182c3058a 0x414283850501a2 0x474323810b0d8e 0x16446581230c52) (w 0xb404f80c28087 0x15e42be84d70ab2 0x4743c98042805b 0x4743c940439196)) (q (w 0xf0c0ab409f9196 0xc7c28982a50b42 0x2b42a385d506c6 0xbcc169886b0db6) (w 0x182417686ef0d7a 0x124c0918629024a 0x167402182bf00b2 0x42c04f81050a12)))) (q (q (q (w 0x30e37b88cb0d8e 0xb426a8321073d 0xb602b82fb0aba 0x1af40618683050e) (w 0x182417686ef0cd6 0x18a408e8647024a 0xafc02c84930246 0x1404283877f0086)) (q (w 0x42c04f81050a12 0x1b6a02bc8cb0d8e 0x1b343418755005a 0xbb4377866b0d7a) (w 0x47432381250c12 0x16424981230c52 0x1dfc02182bf0536 0x41428485010a0e))) (q (q (w 0x232c363810b013e 0x122c2a3402d80ae 0xb4169886b0db6 0x164091862905da) (w 0x232c085809f0086 0xbcc0e08558805b 0x141432386ef0d7a 0x15e36381050a0e)) (q (w 0x15e402b807905f5 0x15ac2ad856909aa 0x474092860905da 0x16424981230c52) (w 0x42c04f8043057e 0x1aca02bc8cb0d8e 0xb4020869f0fb2 0x414283874f00ae))))) (q (q (q (q (w 0x232c0858043013e 0x190c20e402d8d8e 0x1b9c06f86b28087 0x1e643183da80af) (w 0x112204fc4b108e1 0x1d440b140c38392 0x3ae0e4819f01a3 0x34c077c7510211)) (q (w 0xf1c0c6415782c6 0x63608e88a882f7 0x91c10241c1847a 0x7aa0e3c81b06fe) (w 0x25c3bb41eb855e 0x81605585aa812f 0x109a143c0690aa5 0xe42145c37d0702))) (q (q (w 0x46c20542a580d2 0x9641c542bf8fea 0x215425542c18eb6 0xdec30f42c390ae) (w 0x1adc1fd864a858b 0xbce056810685a7 0x1992054c0a908c1 0xbd416d42fb8e92)) (q (w 0xd8e0b585b48643 0xeba028c00300a1 0x1a417940d181a2 0xbce2f9860f0c7a) (w 0xdae2bf84d30a81 0x19d21bfc5830d99 0xbca1c0c541099e 0x16fc0f142f387f6)))) (q (q (q (w 0xbcc07b41e380d2 0x34c14340f7820e 0xbce18383ba850f 0x1eda1c5c4cf0d9d) (w 0x1ea441141fb83f6 0x23f442f439f84c2 0xe961dc83bb067a 0x82e0dc820b049d)) (q (w 0x82a070c25f01c1 0x434247420b823e 0xad63ce82b48817 0x4ea0adc3a302b5) (w 0x4442f1413b860e 0xa2e1c1828a883b 0x1552191c2550645 0x133c248444989a6))) (q (q (w 0xc3ee83e488c3 0x53c2fb802504fa 0x10ce114843287cb 0x122e41387f70735) (w 0x123e20d85a70349 0x1ad202cc2ad00b1 0x1e4c269864901a6 0x182c2698608855b)) (q (w 0xce43c888388923 0x12ce1dd83610616 0x135637484cf0dd5 0x137630684cf0c15) (w 0x144e35a84cf0d6d 0x180c373889f0dc5 0x134c32345418da6 0x162c22645478c92)))))) (q (q (q (q (q (w 0x1acc26986b4889b 0x37c07782b28aab 0x192c268864681df 0x11a40b284648567) (w 0x596342843b056e 0xade31080ab0d2d 0x1a9a1ebc1fd07ad 0x12622acc6c501be)) (q (w 0x4122adc58b106a 0x130a24cc499091a 0x35431a455d8156 0x5960b288b68ad3) (w 0xb622b5c4eb0209 0x81430e426d84da 0x81636286930d4e 0xed22bcc1d71005))) (q (q (w 0x1a6a2bdc80106e2 0xd241668807016e 0x11e42f243498696 0xc44189883c8afb) (w 0x15fe3fa84f9100a 0x15fc3fa830909f1 0x15fe1b9888c89f3 0x145603681b10a29)) (q (w 0x18d42fd85730d39 0x37c31b45738d3e 0x162c24640d581aa 0x181c0878644891b) (w 0x16860dd86328b07 0x141a2dac2630595 0x1f8c20344e589ca 0x101e3e2874f0efa)))) (q (q (q (w 0x1da42cd45bf8a0e 0x17762ee86968bab 0x120a2f1c1b10e05 0x6a40d044839016) (w 0x135c288814b02de 0x28427e84ff0a3a 0xbc0f7833703a6 0x9a41358091018a)) (q (w 0x19b428084e706ee 0x142428583250a6a 0x190431c863100d6 0x4942f9810b0c5e) (w 0x18d40fe83690156 0x9cc28c84fc805f 0xcdc0e980310142 0x24428080c5018e))) (q (q (w 0xda4083866d0a12 0x151c0ee88888123 0x13fc18380a10c8e 0xd2c19b800105d2) (w 0x16142e480c5010e 0x18c032850309d6 0x7b41cb853b0a66 0x2ac085862f0c72)) (q (w 0x18d40fe83690926 0x19603480188003 0x1272043c1250be6 0x139c0f783d508da) (w 0x41c33685090b9a 0x42c1378001010e 0xda405581250be6 0xbc31d863503fa))))) (q (q (q (q (w 0x1404063400184c6 0x41c04885090022 0x7f41b480ab0a6a 0x18dc0e486348023) (w 0x31c0188272810f 0x14ec17785030ace 0x19c04381ed09d2 0x18e400086370022)) (q (w 0x4942f9810b0c5e 0x18d40fe83690156 0x1941924001805e 0x17cc08583690002) (w 0x6441594001824a 0xba402688f68023 0x18d2017c3430eaa 0xf62018c60f03fa))) (q (q (w 0x1a72026c15d02aa 0xa3c1304065901e 0x15d416e406784a6 0x246292817e810f) (w 0xf2c37087590da9 0xaa40c740a1879e 0x31e2c2834a818b 0x17220b7c1d108ad)) (q (w 0x9f41f3417f879a 0x7462278422831f 0x18dc0e9c31f0b75 0xdf4018860f015e) (w 0xd7c31e863506c2 0x48c018c01b0c92 0x183c000803083bb 0x6c324834103ba)))) (q (q (q (w 0xd1431e40318c7e 0xd12018c01b0062 0x430741dd8036 0xbcc25940018246) (w 0xc40ee863d0002 0x20c2000c01b0c92 0x18fc19585870e5e 0xeec38486371116)) (q (w 0x183c057837b06be 0xdcc31e86350706 0x151c405882b0be6 0x9c0ef40018002) (w 0x9e2fb814f090e 0xc32018c11b09f1 0x2ac207414f83fa 0x54c0fe884e83bb))) (q (q (w 0x43c30041df8156 0xee4415880a84df 0xa3e0d8840e84e7 0x142c1bb85c5050d) (w 0x7ac3a642dd87f6 0x76055801c864b 0x17a219bc1230d01 0x444141425b84b6)) (q (w 0xd1606f81088687 0x18ac21388b908f9 0xaa43aa862506f7 0xdb4402837106be) (w 0x21c2154c61d06e6 0x134c20b871f06ca 0x18ac1b6861d0eb6 0x6141f8436586e6)))))))) (q (q (q (q (q (q (q (w 0x125c25c841903ae 0xccc2e485d90b52 0x118423983cd082e 0x10ac23c84cf0756) (w 0x184417f88010c5a 0xf0c31582bd0c36 0x209c31641858c4a 0x11f41b284790592)) (q (w 0x18941e181850c52 0xdcc315837106be 0xdb430e875b100a 0x57c22041858c4e) (w 0xdcc1e481490bee 0x6143aa82a70fba 0x201430e836d0eb6 0x4ec15486288293))) (q (q (w 0xdcc30e875b0292 0xd7c1bd413b86da 0xdcc312836d06e2 0x205c21d857a8293) (w 0x20141b981490c52 0x5fc24b414986da 0x109c3168479099e 0xdcc315837106be)) (q (w 0xdb440280e107d6 0xc7428b83b681c3 0x11e40c4820109e2 0x4d4114861882bf) (w 0x57c230839d0abe 0x188c30d861103ae 0x57426983dd0b7a 0x157c0b7415f87ea)))) (q (q (q (w 0x12e41ce84370402 0x186c308815f0976 0xf342ec84790c46 0x57426983dd0b7a) (w 0xf04441415f87ea 0x21fc18b835108de 0x16f424b815f0c42 0xeac1e683dd0b92)) (q (w 0x201415e835f08f2 0x134c0a483d1082a 0x38431483730c56 0x384213862c81c3) (w 0x3861b8837306da 0x20ac2f881b1094d 0x18a421585e68293 0x125c2f284b907d6))) (q (q (w 0x18ac1b6835f08f2 0xf342ec85c906e6 0x620afc0e10c4e 0x4741b086290292) (w 0x20140af822b0c1e 0x384313813b06da 0xdcc24541498c32 0x18540bb80c282bf)) (q (w 0x18b40af80cd0c2e 0x38430c86270292 0x131c12184688293 0x18a40afc8170886) (w 0x52426784d30c5a 0xdcc315836d100a 0xbd40d882408293 0x1854036815f0c52))))) (q (q (q (q (w 0x384313813b06da 0x17c40a486210c32 0xb5a0afc8051056 0x1c9c20b82630e92) (w 0x5be22884d305ea 0x183c30a806d0325 0x2014415811d0be2 0x188407086270276)) (q (w 0x42c0af862d0292 0x16a40d9417f886a 0x17c4267841702de 0x10b422a860f0062) (w 0x18b4267817f0c52 0x524310829f02be 0xdcc31583710c32 0x52609d80e10c4e))) (q (q (w 0x138c21881730831 0x16a443882670ac2 0x16740ec804d08f6 0xf742d2847d082e) (w 0x134c1f683c30c32 0x188c30d86110c52 0x189c40282bd06be 0x524312813b01c2)) (q (w 0x13ca09dc3730c56 0x13423881c9038a 0x17642ce85bd0866 0xeac23c83cd07ba) (w 0xf0c12d862d099e 0x18ac31286230c22 0x189c402835f0c32 0x205c1b9814901c2)))) (q (q (q (w 0x17c2026c36d0276 0x49430e860f0d72 0xee43fc88a70216 0x133c02683db0e5e) (w 0x38630c862b0c5a 0x38402681910771 0xc1c13e802e81c3 0xad404b8612805f)) (q (w 0xa619383590052 0x186204bc04d1045 0x22dc31385f901be 0xf1c1dc810b0c42) (w 0xc4c2f8806b04be 0x25c3fc861d076a 0x177a09dc04d01c2 0x42c035813b064e))) (q (q (w 0x1fe430e82ed0772 0x25c1da83130be2 0xc2c0144097809a 0xa602683b51046) (w 0x17e43138439059d 0x42c45380d500d6 0x1884017861d0772 0xa41da83130be2)) (q (w 0xa602680e1012e 0xa0a017c32f0541 0x2ea04bc06b050a 0x235404c839b0cee) (w 0x98c14d835b06ae 0x9740698787077e 0x42c092860f0be2 0x187402683b9114e)))))) (q (q (q (q (q (w 0xed430c82ed0052 0x8ac24d40d5809a 0x1341da40e189a2 0x18b40e480e08277) (w 0x34c30b86290582 0x35409d88a70c1e 0x38630c804d0052 0x14240f984e70fa1)) (q (w 0x29c19380610586 0x38443e8795111a 0x1d6c1dc88a70216 0x185c02680d50276) (w 0x16ac31040d58c32 0x92c05383270216 0x1d6c17e8795111a 0x18a42698619009a))) (q (q (w 0x38606a862b0052 0x97409dc1250771 0x25a0a4c029009a 0xc442f883b90216) (w 0xfdc39785750292 0x18ac269804d07b6 0x38430e82ed01aa 0xee204bc0290c52)) (q (w 0x6c400c40e1809a 0x116c07081250be2 0x18941f683cd0b5e 0x18a426982ed012e) (w 0xed406a862b0052 0x1ac3494029809a 0xa3c301404d8bf6 0xda437440978dce)))) (q (q (q (w 0xd341a7831f0c42 0x1a3c0bb828681ab 0x6431a85fb0d3a 0xe3c069873681c3) (w 0x5261c784ef0896 0x37c08587450dc9 0x57e0848107019a 0x1a436585430c0d)) (q (w 0x124c19a416f80e6 0x42428387c5028e 0x50427884a9033a 0x148c0a2812902da) (w 0x7340bb86bb0dda 0x1f1410d809f0032 0x4f408485070e9e 0x138c27885990952))) (q (q (w 0x5040ce816d0252 0x1bb42918147028a 0x640e681770d76 0x5ce0c8881e813f) (w 0x1d9c0af417f8dfa 0x1a740b780ab0fa2 0xbcc25983b8830b 0x1a740fe81848313)) (q (w 0x64e091884a830b 0x5fc32b81850c4e 0x27a0bfc6fd0d62 0xe4429a809f83ea) (w 0x1f040b780ab05ba 0x49431386450c0e 0x1a740858123023a 0x9dc35886bb0dda))))) (q (q (q (q (w 0x1ac20d9c17f08a2 0x27c0f642418c9a 0x1424273824103e2 0x1a740b780ab02be) (w 0x5fc22882770d62 0x9dc0d980a50c4e 0x155204fc17f08a2 0x27c0bb80a51096)) (q (w 0x134440f86b282bf 0x27c0bb87890a26 0x99444586aa82df 0xdcc38481110146) (w 0xee42fe825d06be 0xeec35382ed04e6 0x1ab4094801b0bc2 0x5dc0af86190156))) (q (q (w 0x5fe0b781cd013e 0xc4c2fe811104c9 0x1aa435583bb05da 0x10d40c486a70146) (w 0x5bc0bf855505e6 0x1ab40af86190156 0x27c0bb8129039a 0x5be1c586d082bf)) (q (w 0x5fe30684d10c11 0x5140e581c302f1 0x6ce0f781ed0282 0x70e35184d10d3d) (w 0x41c28484e70365 0x1bbc26886f28397 0x1a7c26986a08483 0xbdc040855e8487)))) (q (q (q (w 0x3a4076805b0666 0x27406780930462 0x4d428881790a9e 0x5dc094853503ea) (w 0x50428484d102e2 0x141c2828391028a 0x2ac083850b09ee 0x7940d9405b80d2)) (q (w 0xe4428484e700b6 0x194c0558069020e 0x49430c86370bfa 0x1a942f68123023a) (w 0x27c0bb81cd0d5a 0x72a02dc15f0216 0x17f432b806903fa 0x48c09281910c32))) (q (q (w 0x27c0bb86ad0d4a 0x16e02d815f0216 0x20631684cf0c55 0x48c30c40938246) (w 0x57c347805b0156 0x1a8202dc09f02ee 0x2ac04ec6a3099e 0x64404984dd081e)) (q (w 0x118c1dd409f8216 0x28c0558028819f 0x14ac273888703da 0x1262074c0690342) (w 0x18a2076c48d047e 0x3a403481b10a6a 0x57e33d868e81d3 0x24c03485350139))))))) (q (q (q (q (q (q (w 0x5c6092810b09ba 0x6440e180e902fd 0x42c091812502e2 0x93c25283bc81d3) (w 0x104417341778322 0x5dc039816f060a 0x5de031886108d6 0xba40b3820f003d)) (q (w 0x4941848085049e 0x1cc034837f02fe 0xbca00fc063017e 0x1a40b784dd024a) (w 0x21840bb803300e6 0xcfc022401f803e 0x1984453824f0f66 0x55c3824033823a))) (q (q (w 0x11608081b10ca6 0x21605580290105 0x494008817f008a 0x2fc0858123023a) (w 0xc441dd40118386 0x55e087855a808b 0x59e37d84d10ded 0x1a408780830201)) (q (w 0x3de42380f682ef 0x5e6034810f0aa5 0x13740a380690ab9 0x42c0c88093013a) (w 0x1a43e581a48367 0x27426e8513028e 0x6cc40f822100b6 0x133c37c41b380b6)))) (q (q (q (w 0x43c2db41cb8df6 0x8d4324858f01a6 0xee2107c5130702 0xc2c0ad84d50112) (w 0x65411c84690c92 0x137402d816f041e 0x72c1ae81190a26 0x5cc26786ff0366)) (q (w 0x2ac265408985e6 0x24c324806901a6 0x16c2678089023a 0x144c26e809d0442) (w 0x20d41fd408982e6 0x56e03480d3021e 0xe020cac5130c96 0x2240ca82350472))) (q (q (w 0x5cc26e81cb0232 0x226110805b0366 0x22408cc3131191 0x6560e485128113) (w 0x7f407481b3813a 0x41c283874f0b1e 0x644049809d0156 0x7c02d810b023a)) (q (w 0x6cc10f40938112 0x163c267864b01a6 0xb2a074c51300b6 0xbb4183816f0726) (w 0xeec07485490e92 0xcc09f81cb0126 0xeec40b830b0112 0x7243df40338126))))) (q (q (q (q (w 0x7c02d803301d3 0x274044824f03e6 0x24c1dd83130a26 0xcc0a380e88067) (w 0x7c02d809d0a26 0x224049824f03e6 0xb9a00fc093103e 0xeb40514033860e)) (q (w 0x1b41dd843505da 0x14bc2ba82f302de 0x69c04f81cb0e66 0x6f426e809d00b6) (w 0xaa044c173003e 0x6ec1dd84630792 0x6f402d81a7013e 0x143a00fc089003e))) (q (q (w 0x402044c2f30492 0x187434380ab0f9a 0xeec0858123024a 0xf041f140938d26) (w 0x119c3f7842b0832 0x69c283813f113a 0x2ac20781070986 0x1a4c08581230c3a)) (q (w 0x1a9c03d84c481d3 0x20a425185590a8a 0x10d41dc81890146 0xc2c00d868701d2) (w 0x24c18985ff061e 0x7c02d80890d96 0x1a9c03d84c88113 0x117443085590a8a)))) (q (q (q (w 0xd84051837d067a 0x10d41dc83bb0312 0x14d40e486a680f7 0x49430e868703fa) (w 0x1a4c03d810b0246 0x7c00d805b0d9e 0xf24013407b8112 0x9e3fc877907fe)) (q (w 0xa6401384a30191 0x1ec179876b0ff2 0x9e00f801b0112 0x106203dc26d0835) (w 0x51c1e181a50b4e 0x624072839a8113 0x1b42e1829f0dba 0x2c00787970572))) (q (q (w 0x2e1688595001a 0xa0422e88050769 0x1cc04482070056 0xbc42ca80070f86) (w 0xf2401382d100b6 0x7c22184450856 0x1314244839e800f 0x1e003801f0886)) (q (w 0x11442c981850c4d 0x72006c01f0036 0xc0434b86210fd6 0x1fbc2758337001a) (w 0x1a1c0d085290a5e 0x10ac01382d100b6 0x69c07a801f0886 0xcb2006c007037a)))))) (q (q (q (q (q (w 0x13141da88050912 0xa7c03685ce8113 0x3435886ab0bfa 0x6f407a800b0112) (w 0x11142218007034e 0xb4400f805b0856 0x6f42f74007804e 0x1c263801e8017)) (q (w 0x2ac2408898800f 0x34c0ad84cb001e 0x16443cb82f100e6 0x88411e823b046e) (w 0x9c00f805b000e 0x51c2d086ae800f 0xa7c03d848f05da 0x1ac434786ab078a))) (q (q (w 0x1c01382d100b6 0xeec085855a801b 0x2262c1855a801f 0xa7c30181570c7d) (w 0xbb4189808900f6 0x16c0068073001e 0x10ac11e8221004e 0x1262007c01f0982)) (q (w 0x19c203dc52f09d6 0x7c00784bf0036 0x156c2fc86b08037 0x1ec0d287bb091a) (w 0x6c40e83b90216 0x3c25f87d700e6 0x884003802700b6 0x3da007c01f047a)))) (q (q (q (w 0x62200dc01d0052 0x3e00f800f048a 0xcec14d83950499 0x22b4215839f0836) (w 0x1fbc0dd84c7098a 0x1a74454815f0a0e 0x1c00f802700b6 0xf4c235407b801e)) (q (w 0x2260dd824f02d2 0x20e424687d90019 0x10ac3a784c50676 0x131c45681fb0a0e) (w 0x42c0dd82d10036 0x224092811d0246 0x9c0398007001e 0x1e03d805b003e))) (q (q (w 0x154c32981c901d9 0x36003805b091a 0xb4c1fd84d10d65 0x3e085811d0566) (w 0x6e38084d10df9 0x69429784eb001d 0xb7a00fc00700b6 0x6940d082d50362)) (q (w 0x9ea013c00700b6 0x1ee06680d70e8a 0x5fa044c5e10d0d 0x16fc04b409380d2) (w 0x1c02d848d00c2 0x20ac451884702b2 0xd7c263880b00aa 0xe0c1b980830146))))) (q (q (q (q (w 0x17f4329840e812f 0x15441588a3108e 0xdcc04180971016 0x25e003805b0706) (w 0x71c04b886f0805 0x9ca04bc007098e 0x43c07040c9824a 0x1a7c2fd81b101ce)) (q (w 0x63431a40e1800e 0x25e04b80c901c2 0x8f431a80c901c1 0x16d434a40e1812e) (w 0x1d2401381a107d2 0x167c2a4813f06ee 0x16c1e481c90432 0x114c0164027800e))) (q (q (w 0x1c34380270342 0x72410c854906ee 0x9142f0402780b6 0x25c0708221004e) (w 0x3343a38618804f 0x5e408781dd001a 0x18dc2fe865300d2 0x38411e800700b6)) (q (w 0x56c303400d812e 0x16c00680270c8a 0x32404b823d0442 0x28c2408028801b) (w 0x341218109016e 0x150c1284027800e 0x9bc248802700e6 0x87c2a584eb033e)))) (q (q (q (w 0x15540e4805b055a 0x1c00685470486 0x9e11e88a8801b 0xdaa006c1c10019) (w 0x56a04bc23b046e 0xa5432987050456 0x142c0f48377081e 0x70c02d800f0022)) (q (w 0x474159817f0216 0x1c0928093003e 0x1d440a9400f801a 0x1e4c35986290f62) (w 0x4440ee40118e0a 0x34c272819e803f 0x1e3400884d10d6e 0xacc00d81c300b6))) (q (q (w 0x3400380bf057e 0xe0c06d88368023 0x1c00680bf0022 0x12a43ec4011801e) (w 0x1d3c32c801b89e2 0x1af43828507028a 0x194c08384c30cd6 0x4440d681b10352)) (q (w 0x2943c6801f0156 0x3c008817f0126 0x3405f81c30482 0x6a003c05b000e) (w 0x1d3c2618659028a 0x1af433581070a0e 0x340cb876e801b 0x6c40d486530e0a))))))))) (q (q (q (q (q (q (q (q (w 0x5fc12081c3035a 0x24c083850909ce 0xc5415e805c801b 0x13ec3ad888f09ea) (w 0x7cc0fa83bb01b6 0x148c03f8163072e 0x90426886bd005a 0x4a427b85070e9e)) (q (w 0x142c1bb81a30282 0x5d40b68093020e 0x2ac088800d003e 0xcd2007c17f0386) (w 0x1b04291839703ea 0x1c20a816d001e 0x141c3e282410926 0x51c0a0801f0252))) (q (q (w 0x142c1bb800d0346 0x4440558093020e 0x1ada006c1c302fe 0x7ba007c6b309a2) (w 0x32008c14103f2 0x363c6800f04e6 0x28c11083630849 0x1543848001087e)) (q (w 0x206c1dc826106e6 0x20cc18a40018776 0x5ac09f801b8606 0x17f4055801f0722) (w 0x43478653041a 0x3242f0825d0112 0x1c00680270776 0x5ac18182608003)))) (q (q (q (w 0x183c0d881771036 0x431480290be2 0x178412e8027108e 0x1c00683bb0192) (w 0xc4c46d4001903e 0x86c0eb8334801b 0x34c16e816d03da 0x18643a787c509ce)) (q (w 0x5040a385070a12 0x4041c8850d09a2 0x28c04180690362 0x18442f8860f0c52) (w 0x185c30d86230052 0x42c2498007082a 0x40c8811d024a 0xcd429685c0803f))) (q (q (w 0x67a013c007082a 0xf3c1e58471090a 0x1c44008402d8392 0x22ea013c0270282) (w 0x176003805b838e 0x17203fc1c704c1 0x412382c5048a 0xec46c842080bb)) (q (w 0x23d201dc37310de 0x98419d886b0afe 0x12ac20084770076 0x494123805f001e) (w 0xcd201dc3730322 0x1df433981f5044e 0x34c0e480eb0bb6 0x4401d800f0146))))) (q (q (q (q (w 0x14243a787c509ce 0xacc05581070a0e 0xf4402e82410126 0x42c2498007082a) (w 0x40c8811d024a 0x7240074011803e 0x41c28484e703e2 0x24c0b380ab028e)) (q (w 0xee32985ca801f 0xb0402580c50905 0x3c0038245078e 0x42c0928191003e) (w 0xd22025c0110002 0x14b42c385c10812 0xec0e480a3063e 0x14148405d8d0e))) (q (q (w 0xdcc46a802f00be 0x15dc2a086c4800b 0x162c002852d00ba 0x91c162803b023a) (w 0x64400f8011001e 0x49402586870216 0x213403f40058002 0x91c16283c7000a)) (q (w 0x42c0038011001e 0x7c0008191024a 0x88c0e2821a800b 0x914162805a801f) (w 0x1c00281c3048e 0xa92000c0010322 0x72002c0ab0222 0x5bc26e81110ed2)))) (q (q (q (w 0x2ac1dd83070626 0x2fc040809d0a26 0x6540f840118002 0x2ac083850909ce) (w 0x42c09284dd00d2 0x404e80810022 0x140fe85e28023 0xab424880ab0412)) (q (w 0x49408e85d70486 0x7e003824f0216 0x8dc00f81e10989 0xee2698628805f) (w 0x1c017862b0bae 0x18a2017c2370002 0x431584d307fa 0xff4003404b800e))) (q (q (w 0x128a02ec01100b7 0x20ac40d84c5100a 0x49411b80010772 0x44017805d037e) (w 0x2742f585128023 0x7f402ec111005f 0x2c26e8081013a 0x27c1dd405f8002)) (q (w 0x1b40ce819b0f06 0xbec1ca407f88a2 0x74c3e884d50a72 0xd7c1768783015e) (w 0xee41dd83390146 0x133c2288361086a 0xeea044c09d03fa 0x49404f40938626)))))) (q (q (q (q (q (w 0xc4c03f84dc813f 0x6740cd809f0776 0x224289407f8002 0x224085802e8113) (w 0x4040809d03fa 0xeea03fc4cf00fe 0x1fc008408988ba 0x17426e407f80b6)) (q (w 0x135202ec3bb0626 0xd7c19c83a7072a 0xd8421a83b90146 0x107c02e81e703ca) (w 0x72c040802b0782 0x16c008809d028e 0x144a02ec0070002 0x47404fc64901d6))) (q (q (w 0x274040805d018b 0x403f805b0e0e 0xcc00687fa80bb 0x174031802b083e) (w 0x2740a381cb000e 0x1fc02d80010022 0x340628088801b 0x1fc3838081013a)) (q (w 0x342006c00100b6 0x4740b8864903ce 0x176383809d0216 0x7cc11a80cf049d) (w 0x1a407585350c92 0x2740e480010222 0x17400087070102 0x137404e85130392)))) (q (q (q (w 0x86a062c0010016 0x12c409a84df011e 0x11d4238816d02ea 0x14c427687c50342) (w 0xb6a047c5770ae2 0x7241e0808f092a 0x73c015809d0a26 0x5140a08127027e)) (q (w 0x72c37886bf0e0e 0x119c0d3809d028e 0xc1c3fd816f05da 0x4402d80c508ca) (w 0x1fc000800d0016 0xb40ef8334801b 0x1d3c3e2821f02da 0xab408683af0a0e))) (q (q (w 0x2ac0e4818d0a8e 0x12c0a081470aaa 0x2fc0968243012e 0x73c0088127001a) (w 0x360038001082a 0x400683a906d5 0x20b43b64011800e 0x8ec2eb402b800e)) (q (w 0x3400380110056 0x17c02e81a48023 0xa6c212816b0392 0x142c1bb874905b2) (w 0x274127810b003a 0xbb410985130102 0x11a4183816f00da 0x10f400584dd036e))))) (q (q (q (q (w 0x2fc003800d0702 0x72015c0010022 0x1eac423829b053a 0x11a41768081013a) (w 0x2fc003843d036e 0xac11c84dd00da 0x2c234830702de 0x2fc1c081b7087a)) (q (w 0x4003800d0022 0x1d2433288f0801b 0xa0c261850b02d6 0x137417681470222) (w 0x11a40b786870396 0x1c44887d70016 0x2ac00680bf0376 0x2e0008081013a))) (q (q (w 0x6a402081c903a9 0x7c40fa86f10cde 0xc340a780050986 0x14242738007082a) (w 0xf9c09f80ab020e 0x98c0e582d90023 0x142c1d9841d0e92 0x10d4083816f0146)) (q (w 0x1a404482ed060e 0x2c1dd80ab0222 0x20404e8151048a 0x2fc006811909ba) (w 0x7cc017400b8002 0x46426e8111049e 0x98c008401d817e 0xc1c0b783b305b2)))) (q (q (q (w 0x54431983ff05da 0x2ac083850b0e92 0x13740348111013a 0x3405f81bb0232) (w 0x1c1a008c0010102 0x51c0f781fd013e 0x7408e80110396 0x2ac083850909ce)) (q (w 0x2c0888069013a 0x6ec08c84dd0102 0x2e00080bf001a 0xc0a681810035) (w 0xd6c1ab80990176 0xed2008c13700aa 0xf9c202842706da 0x4fc0b0801e8037))) (q (q (w 0x76000800d0016 0x9f412880590765 0x131200fc07704c6 0xf7c47e80110e86) (w 0x1b7c09c801f0036 0x1c000800d0016 0x37c203401180ee 0x4405183df04f6)) (q (w 0x4440838507003a 0x1b7c2aa81390156 0x34005806900ee 0x18aa008c0070002) (w 0x494454401b8076 0x90c00d80110922 0x1c006800b0dbe 0x88c01340118002))))))) (q (q (q (q (q (q (w 0xb4077812702da 0x1420780690f02 0x37c2a388470156 0x6c1e884af031a) (w 0x15540e48491034e 0x4e41ef827b0486 0x1b7c00080110372 0x16003800d0016)) (q (w 0x2ac03488c1020d 0x1244089824500f6 0x884121801b0aaa 0x4002823d0a8e) (w 0x1c006800b0dbe 0x152c275840a8023 0xee440280a30efa 0x494022807b04be))) (q (q (w 0x88411e85470022 0x155400d8243000a 0x3400380010dbe 0x51c2ea40058016) (w 0x3612180ab0aaa 0x2c00681c10a8d 0x6c0028001052e 0x4005800502f6)) (q (w 0xa2c1dc4001800e 0x1c0008123017e 0x140c98000800b 0x60008123014a) (w 0x227a002c0730689 0x400c400780d6 0x2e17a85148003 0x2292006c56b07ed)))) (q (q (q (w 0xf3424d83190bb2 0x32008c3a30002 0x1d02006c00100e6 0x49c29b401b8002) (w 0x1e200ec1290256 0x406181c9033a 0x9e000849e803f 0x12e2015c001092d)) (q (w 0x41c7402d8002 0xee00083b0805f 0xf32020c0010b8d 0x41ed40458002) (w 0x15600083dc8097 0xfda02cc00107e5 0x4225405b8002 0x17e000845880bb))) (q (q (w 0x1a32036c00108e5 0x406540738002 0x1e600084bc80ef 0x1f203dc0010999) (w 0x42a6407d8002 0x206000856280ff 0x16c2044c0010b49 0x42d5408f8002)) (q (w 0x276000817c812f 0x117a04fc0010285 0x406140a58002 0x30e00086c2817f) (w 0x12b2021c0010085 0x42dc40c58002 0x32e00084328193 0xf5a067c0010ba5))))) (q (q (q (q (w 0x405440d18002 0x36e00082048153 0x212000c0010291 0x62c34740e18246) (w 0x33a072c6b10d5e 0x20ac2fd40e98392 0x201431a80eb8226 0xfea076c3750052)) (q (w 0x3b441580ef904a 0x18d4402805b09d6 0x208444540ed8d1e 0x1dac145838c81eb) (w 0xcac34780d70106 0x1a5c02d85850b1a 0x3b4051863506be 0x3de1c1808281af))) (q (q (w 0x20a4041410181da 0x35c080882711de 0x166c347410181da 0x20a430b805b09d6) (w 0x35c31a882711de 0x1a6a089c10101da 0x30c25080c911ba 0x23ac34984c10792)) (q (w 0x44c405855711de 0xd7c06b80f50202 0x17206bc0ed0146 0xd2c18b8399019a) (w 0x202c1c1861701d6 0x16c2c2832b0d2e 0x18d407680a306be 0x1a7a075c0ed01ee)))) (q (q (q (w 0x23ac425869d0afa 0x3de14983a30d2e 0x3dc116822f09e5 0x20c05688290246) (w 0x176431a86510d32 0x1142e4802b02ba 0xeac07680a3051a 0x35c35180eb0d42)) (q (w 0x102c347410186be 0x16c27586350c2e 0x3da089c0ed0146 0xaf42af85790246) (w 0xa2418d81131052 0x57408080c90696 0x1a8414683ab0056 0x17242ec858501d6))) (q (q (w 0x35c351804500b6 0x1a6431a80ed0146 0x35e1af86910ca2 0xc8c254806f0211) (w 0xa24135831b0eea 0x161427580c90696 0x134190406f80b6 0x212c3fa869f0bf6)) (q (w 0x3ae34981170aea 0x13cc29f80cb0421 0x1f2403681c50406 0x1bc075834704d2) (w 0x1a643b586930d1e 0x176402d86910ca2 0xac0ae80550b7a 0xeac23c80450b92)))))) (q (q (q (q (q (w 0xdd405180c106be 0x1be41482bd01ae 0x1b2023c047049d 0x1a7419980530782) (w 0x20fc34f85e50402 0xd9c149802d0856 0x47402382210472 0xfac037861703fe)) (q (w 0x7cc2e485d90056 0x194423c83ab008a 0xae06b835f0d22 0xd0c06684d90d25) (w 0xc5c15f85fb119e 0x1614195834b0d2e 0x20c30b805b09d6 0xdcc40583830146))) (q (q (w 0x35c1af802b0d42 0xb9415584b68057 0x13420682590cd2 0x324017826300c6) (w 0x35c15f880b06be 0x17ec08883730146 0x35c1b982bf0106 0xe94327402d8c2e)) (q (w 0xe64066805d0216 0xb1c19583170d2e 0x28c041805b0b0a 0xb4350861706be) (w 0xb606b802b0d46 0x1a8c01688fd1145 0xe82016c0d70056 0x1a8c0168383022e)))) (q (q (q (w 0x152015c0d70056 0xee2016c32b0b02 0xee2023c10b0056 0xac45340538236) (w 0x4740da88a680db 0x29c3ca808280df 0x326034807a8183 0x12a065c01f0189)) (q (w 0x6bc0d140d78a7a 0x3f440484f10282 0x8cc0c381a081d7 0x11c2076c21503ae) (w 0x5b407bc13d07f2 0x1544076821900ee 0x51c0a284df0b2e 0x7c406e80fb01b2))) (q (q (w 0x14c40e480cb0076 0x16f402584ed0a7a 0x19f4238407780aa 0x165c0eb81db0a4e) (w 0x5b40ba84df01d6 0x3e4067807f017e 0x16f403b80b50162 0x12c02a85310a7a)) (q (w 0x16f402a40778392 0x3260d880c8819f 0x2f206ec3090241 0x23fc17440bd8ed6) (w 0x37403a40ed896e 0x26407680210176 0x37605e835506a6 0x3b605e83530769))))) (q (q (q (q (w 0x4cc07682e10851 0x37404c80210262 0x42c45380008043 0xba418480190772) (w 0xd541a980a70042 0x1dac05d4021817a 0xe04c80210006 0x8600c86870189)) (q (w 0xe44680030f29 0x1fa204cc2530e51 0x2ee067825504ae 0xabc001827d0131) (w 0x2ee05d86a48133 0x9f4001836d0e55 0x2ee05d8690817b 0x98c13e80410145))) (q (q (w 0x33e41588048083 0x12a013c3ed004d 0xff40b240dd8e5e 0x43c240860881db) (w 0x86207cc64710a6 0x45c3ab41018442 0x44e05d84de8213 0x135a08bc0bb09c1)) (q (w 0x2ec26d41198176 0x48605d82ee8237 0x1e201cc0bb0071 0x2ec25440798176) (w 0x3ae05d80ea8257 0x113203bc0bb00ed 0x21a400140bb81ce 0x4b610a81a081cf)))) (q (q (q (w 0x4c605b85d10b59 0xca09ac3c703d5 0xce28d80490562 0x209430380e90bf9) (w 0x16c27581050c02 0x146c06681398032 0x10bc1514143826a 0x45c42180430ade)) (q (w 0x1a7434f81cd0d1e 0x2dc059865100ca 0x131a021c0590fde 0x874351842b0442) (w 0x734045868f1086 0x38c06680650d3a 0x1643f7804b09da 0x16600c81350a36))) (q (q (w 0x45c1f7827100bd 0x1abc32a80e5028e 0x1bfa02fc0e90d66 0x82c22383e106f2) (w 0x6640f982210072 0x149c0e4807f001e 0x19143138147017e 0x199c37686f50d62)) (q (w 0x16405880ab00be 0x41400980430146 0x14f4276859d014e 0x15402e84eb0a62) (w 0xb440a1805b0096 0x38c0668035070e 0x146c09a80330032 0xe6028851a8027)))))))) (q (q (q (q (q (q (w 0x1c40a3865b00bd 0x32c06286af0d62 0x1542ce804b0a7a 0x6ac00780ea8087) (w 0x199c37686b10c8a 0x2d407e805f014a 0xe41a080430162 0x15429884ed0b3a)) (q (w 0x4c02380f90096 0xd416881350066 0x146c07180cd0032 0x1a418485fc801f) (w 0xb9c06680c5003e 0x28c02380b70032 0x124158800f0ffa 0x1f8403e40138a36))) (q (q (w 0x1fcc09881cd0d1e 0x640048395062e 0x4c1758263019a 0xac400787fd0146) (w 0x1f200fc51b0092 0x18d434786a30456 0x172019c019039a 0x33400f8033016e)) (q (w 0x1ff4051801301c6 0x146c02482b1001e 0x4c418b8724803f 0x4c1758263019a) (w 0xac400f87fd0146 0x3e007851b0092 0xc2441280dd0209 0x1241738013001e)))) (q (q (q (w 0x3e158851b019a 0x4cc007856d0fe1 0xee2009c09b001e 0x11b4063401f86ea) (w 0x2bc068803b00b6 0x25c374403383fa 0x86401e821a806b 0x1b3c0fe861c8073)) (q (w 0x168c15780128087 0x9a4043805a8027 0x146055801a8093 0x14c4112817501d5) (w 0x32c025807f017e 0x1fa02cc04700ee 0x11c03b80590452 0x4641e784f080b3))) (q (q (w 0x7240b6817508e2 0x7f4224405f8252 0x4ac0b684f080cb 0x1dc0e4805900f2) (w 0x33c1dc4059808e 0x1592038c10b00d3 0x51413a803f0236 0xb6c16c844907ea)) (q (w 0x18240f681ef011a 0x2ac06285f50bfe 0x15d40fe80890222 0xd04025853d00b6) (w 0xdcc17688c30d0e 0xee41dd843506be 0x64038884700de 0x7c023810b0052))))) (q (q (q (q (w 0xf1406240298216 0xbe41de403f8196 0x2b401a407186ea 0x15a402e403586d2) (w 0x148203bc06d0d2e 0x17f203cc14b0226 0x2dc3b7407d8506 0x1b8c00286ae810f)) (q (w 0x22609785f6800b 0x22e043813f07d1 0x1a1a046c21703e1 0x13ac083808f0062) (w 0x198c1dd409b80b6 0x2e2052c189074a 0xee43a280f501c6 0x1341fd40ab8776))) (q (q (w 0x2be1ba80a2815b 0x9a40248389069d 0x229c07080608093 0x3841dc40b38772) (w 0x2fe2d980188173 0x27a063c67b0771 0x49c03c40cf8062 0x26c00c407982aa)) (q (w 0x26a071c0b90137 0x26e0718375010a 0x6c34384810085 0x55408d851f0296) (w 0x3640438127002a 0xbc02e84e7006e 0x2dc0e4803b00aa 0x18644288032802b)))) (q (q (q (w 0xbc03585fd0902 0x5435386b5016e 0x561e8809b0146 0x1a3c02d84eb018d) (w 0x54035c02b0d26 0x23c06687e4802b 0xdcc071409b80ba 0xafc34340c7802a)) (q (w 0x2dc2868019011e 0x16c27580c70146 0x2fa00ac06b002a 0x62035c05b09d6) (w 0x1e40f840bf8036 0x1e60e487d101b2 0x11bc11e84790cfd 0xf9403a83c101e6))) (q (q (w 0x16f408284990e46 0x24440809509d6 0x39c13f805b00aa 0xc4248339062e) (w 0x2dc05184b500c6 0x222004c015014e 0x4dc3ea40758266 0xdbc03384130606)) (q (w 0xf240c782790132 0xca403a80250046 0x9f425a8009001e 0x29c05b80a30006) (w 0x1e430c4009802a 0x3541af80170066 0x161408e81090772 0xdc02a84e700b6)))))) (q (q (q (q (w 0x1cf200bc723091a 0x4242c480d504c6 0x123405e80a3002e 0x174275858500c6) (w 0x541e8805b005e 0x18c05e40178012 0x78a011c015005e 0xd7c09d83b90246)) (q (w 0x9443b82cc804b 0xbc02e8585019a 0x5c01180a300b6 0xa004c0190012) (w 0x5405b80a306e6 0x400c40038012 0x2400188c50a86 0x48c3b94003802a))) (q (q (w 0x5401582d10182 0x1b431a40098006 0x13ac3478009075e 0x1b3a001c00300b6) (w 0xc1c4514009809e 0x2e41ba8084802b 0xee41af8040802f 0x42c043813f07d2)) (q (w 0x28c02a84e70792 0x8e00180470052 0xd7c068876b0c31 0x1ad435b83b908f2) (w 0x11c08580a50046 0xf2404540238006 0x98c3b580d4804b 0x16c2c280b7006f)))) (q (q (w 0x10602380290146 0x1aac016835f0771 0x8c0208025009f 0x2dc085805509ce) (w 0xc01480a3008e 0x23ac03383b88047 0xc012c0290216 0x139c04540238046)) (w 0x11c01480a300aa 0x418006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,702640709861376022),(1,1892384),(2,86446682586560691547004950),(3,12322934004626561294353),(4,9150512885652033036366),(5,34155954825249060334985233),(6,43433863675930),(7,14698537099),(8,4612095878982787112986),(9,129207314809039),(10,16174932125),(11,14428856343),(12,46),(13,43433863675926),(14,247723820377620494),(15,14429716633),(16,113259361550358),(17,136354945786063),(18,129207314800673),(19,13872496541113814548536),(20,1761313),(21,1777718),(22,50033685356566),(23,2147663886),(24,14429692049),(25,544983939262373913),(26,74961443997391345747755033),(27,103372308144009885950599190),(28,1414163272303001611),(29,30790016974870),(31,927771762962415638),(32,127008761233467),(33,9150512885651294593079),(34,413),(35,442401),(36,846782120068754462747490697230),(37,432),(38,113259361779727),(39,981872685535936534),(40,355814610286411801),(41,14496800913),(42,420),(43,131956025983003),(44,18777373827514944277312637676661473286),(45,428),(46,2147696662),(47,61478782627287066269870273448305115142),(48,1288149350664634390),(50,4464621029226359218201),(52,14429716625),(53,119860592115734),(54,1286198),(55,14430101661),(56,118208238657681),(57,13577312602188029493265),(59,119850391568406),(61,463901001410535438),(62,10552186171942806749206),(63,32989308706842),(64,981870484633419790),(65,14362542103),(66,10200997911),(67,1396163717200535590),(70,93693927983656080322551830),(71,927827288299667478),(72,14905446625006609326090),(73,16174547089),(75,50031738748950),(77,986401571246178326),(78,463901001343385614),(79,8043708236829399711766),(80,203424282624101),(81,1753174),(84,50031738748942),(85,8634062632476034203805),(86,86445796809555139885269021),(87,14563876950),(89,1288149354691354656),(93,14629969947),(95,5301862422),(97,463919145969901590),(98,1745010702),(100,508963386433069073),(101,265742617738952726),(103,65894390196776823989469206),(107,311),(109,981897978665615392),(110,287),(112,10804977687),(118,9335137998015014060238),(119,10552186160947422035997),(120,61661120465599488792330378),(123,8195009662498192237714924686901287),(128,1414234190802993194),(129,157232310468630),(130,157232310468622),(132,13892821145),(137,1823976541990764550),(138,10537345169),(144,1842004685469474822),(150,91276150149420264703877134),(156,128652524388378),(157,1769617),(158,194620672491619),(201,1974425),(230,128646484713515),(232,9298240006267967348906),(251,11585037196439035723823),(313,16711418001),(321,1288072926284922897),(330,1360149213027319825),(347,119856968712215),(349,927827295346475041),(351,16711393425),(369,79170139275279),(377,16174932128),(400,12322933991431280402446),(402,129207784661199),(408,13892845713),(411,13960315033),(482,113253590360079),(483,1884387),(538,16174997664),(575,1085496717980852429),(576,1253521),(582,14631010331),(586,127558852329543),(627,3449143),(629,3514655),(630,3547451),(659,1396148323836420134),(664,3547439),(670,3547447),(673,1695889),(684,119860592492571),(697,72544182955744959367077942),(698,3514703),(706,3514711),(734,3449203),(750,14630174747),(752,16711803040),(770,1288072927291588630),(809,1080943079298834479),(814,13651032017342168522807),(816,16174522521),(828,118761148645521),(829,1288118009416081462),(835,113259361722383),(837,132505581248716),(852,1117010365533331514),(875,10469425179),(876,85771570864144),(907,126458467762203),(913,136354072559643),(925,11142315338119512449038),(949,1695897),(965,13959930001),(967,113260167282715),(989,1035947767102824487),(1000,1396148323836420118),(1011,767614100285683728870908674075),(1013,981868291314892833),(1036,1117010369090683032),(1037,1646752),(1042,9664118799),(1059,85772108693537),(1102,1035941169227751463),(1105,1704093),(1118,129207314800794),(1122,16711803037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209567 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xde02d8585006d 0x76406580bb00b1 0xf0432e84710dce 0x5140a080370082) (w 0x72404387d1024e 0x16f405084e7016e 0x11c01480a300aa 0x2dc085804f0006)) (q (w 0xc01480a3008e 0x42c2f080190046 0x42431b40238006 0x17f4088810f0c32) (w 0x1cec09e805e806f 0x14c402a85bd0342 0x40412740418096 0x11c2027c1a7032e))) (q (q (w 0x1cec020813d03b2 0x5040908599009e 0x7cc00e8087028a 0x139c2de853109da) (w 0x12c01d80fb01b2 0xf440e4803f00aa 0x28c02380b70216 0x7601180030052)) (q (w 0x12041af80330c31 0x11c01480a30276 0x4fc1f584948067 0x17f40d180730642) (w 0x1a9c019803f8ca6 0x16bc00e83c50d66 0x14c402d8575008a 0x1ad401180030096)))) (q (q (q (w 0xfc3594033803a 0x16bc2ba853104e6 0xcc022805b0096 0x42c00e86a7078a) (w 0x7600c80230006 0x5b4089859901ed 0xe410c80d90242 0x16f40e4807f03ee)) (q (w 0x49c02584ed00aa 0x3ec0964023828a 0x8e02780230196 0x13b40f980870032) (w 0x12c01d84e70a62 0x28c05b810b00aa 0xc02381c90052 0x42c011403387a2))) (q (q (w 0x7cc02584ed0a62 0x21c0e480b70076 0xa4051805509ce 0xc4c3c54023808e) (w 0x4342fe86370073 0xee0c986190222 0xe0018033003a 0xaea00ec35f0cf1)) (q (w 0x21a019c48d0c0a 0x28c0238023028e 0x22740f840238052 0x8f40e8401b8036) (w 0x47c03d81a7049e 0x3fc15b816b03e6 0x7c43f385270c06 0x15c24687bb0192))))) (q (q (q (q (w 0x139c00c80df0e2e 0xf1c025853100aa 0x8a01fc1c90006 0x272020c01901ae) (w 0x62027c147011a 0x44c04840558046 0x27403d803d0306 0x3405880b501fe)) (q (w 0x1dac042403d8032 0x19430c40598d1e 0x1bc08486b50d52 0x33445e8061118a) (w 0x1a3c357805900ba 0x17e001805b09d6 0x1abc32a84150079 0x1a9c05f868f0006))) (q (q (w 0x17e359805f007b 0x38400fc01f0145 0x19e2030c0b7010a 0x1b40408825024a) (w 0x18402e40638056 0xf1c1928063007e 0x192031c05f0006 0x1c5c3918621006a)) (q (w 0xd602e809700ae 0x1b431a813b0159 0x13ac02f80610056 0x6202bc06300b6) (w 0xfc2ee40678136 0x18c02b806700ba 0x24013403f80be 0x1b3436486cf0086)))) (q (q (q (w 0x4e18380128013 0x186435380510031 0xfc00981930d1e 0x1a4c06e867a804f) (w 0x64c0418085086a 0xfc009802700ce 0x9e246805c8027 0x20a021c0150919)) (q (w 0xfc18383370d16 0xfc009804300ba 0xfc00183c708fe 0x9a01ec03d0087) (w 0x10c0098017019e 0x2dc0354017807a 0x10c00980170146 0x1a8c1158010802f))) (q (q (w 0x1b434b85dd0c6a 0xf1c076803d002e 0xfc02180130006 0xdc00e802c8023) (w 0xa4051810b0d56 0x4c02080108027 0xa405180b7004a 0x17f2009c011008e)) (q (w 0x30c003835f0276 0x2dc35786b30d4e 0x16c2ba80470146 0x154003c0030052) (w 0x44009804b0a7a 0x44020803a8027 0x30c00240118026 0x454029800906be)))))) (q (q (q (q (q (w 0x172402d84eb016e 0x17f2002c2bf008a 0x2635786a70016 0xcfc02e80cd01e1) (w 0x206c2a18819070a 0x23141dc806f00c2 0x3c036811d0ed6 0x3e2a180008017)) (q (w 0xee400780610055 0xa542fd40138016 0x4030869f039a 0x14c40058013024a) (w 0x600c80110096 0x12c29e8023006d 0x64000810b0662 0x6c0e483c48003))) (q (q (w 0x12c29e8061005e 0x4e00080190006 0x1a4c31a80d30019 0x64009868f00da) (w 0x8c003400d8002 0x14f400c8001001a 0x2c00740018096 0x1840778634800f)) (q (w 0xc1c451800700b2 0x13ac00c82f3024a 0x494423800100b6 0x64c18388a305e6) (w 0x10d405540078002 0x440038001023a 0x21436b81048017 0x24c00c808f0d0e)))) (q (q (q (w 0x16c27580010326 0x1b62006c00b000e 0x13ac02e878f0506 0x19ec349400f80b6) (w 0x49400780e10d1e 0x1c02d84eb001a 0x24c42340078016 0x64c00580070216)) (q (w 0x19435a40018002 0x1e35786b30c32 0x14f400380550069 0x2141af80a30096) (w 0x231408483b900de 0xc000806d023a 0x21405b80ae8017 0x12340088138801b))) (q (q (w 0x2c0008543001f 0x5e092800e8027 0x4c2a1876b108d 0xd4003400b8016) (w 0x14c051808306be 0x40188115057e 0x7a003c00300da 0x4740368085016e)) (q (w 0x27c03e85588027 0x400380130206 0x1e02d84eb0016 0x2c00080050031) (w 0x1c01480a30006 0x2400c400580da 0xa405180030d66 0x1a1c02787168013))))) (q (q (q (q (w 0x12c29e80190042 0x28c05b80050012 0x403680070052 0x28a002c00b0006) (w 0x17404280b700e2 0x1e0008005091a 0x1dc24080690105 0x3a003c001000e)) (q (w 0x1e0038001000a 0x2634b85730d25 0x49400480e100b9 0x12340058011000e) (w 0x62003c001000a 0x13ac00584810066 0x1405180b700b6 0x1c02380290002))) (q (q (w 0x28c02380b70042 0x1424680070052 0xb8a002c0010016 0x1e06d802f013e) (w 0x3ec38b80490ab1 0x62004c0290146 0x24010400b8d0e 0x16c2c280070fd6)) (q (w 0x19840428039002a 0x14000800300da 0x1e04980048007 0x16c00684eb0165) (w 0x4001848d00ba 0x1a5c02680a88013 0xbcc00380090d1e 0x2a003c001000a)))) (q (w 0x11c05b80c50126 0xbcc00380290146 0x4001848d000a 0x40018016800b) (w 0x50216 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2209567 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1414,Z2681,Z3907⟩,⟨Z378,(R Z1794 u97 97),Z2991,(R Z4024 u87 87)⟩,⟨(R (R u15 Z745 15) u31 31),Z2041,Z3434,Z4161⟩,⟨(R (R Z1070 u87 87) u93 93),(R u112 Z2267 112),Z3719,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z125 65),Z1500,(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨(R Z484 u2 2),Z1867,Z3111,(R Z4048 u91 91)⟩,⟨(R u112 Z821 112),Z2077,Z3505,(R u112 Z821 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2338,Z3794,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u95 Z1633 95) 96),Z2788,Z3953⟩,⟨Z565,(R u34 Z1911 34),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4101⟩,⟨Z922,Z2170,Z3582,Z922⟩,⟨Z1236,Z2488,Z3841,Z1236⟩⟩,⟨⟨(R Z296 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2901,Z3998⟩,⟨Z651,Z1988,Z3327,Z4125⟩,⟨(R u82 Z998 82),Z2226,Z3641,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),(R (R Z2641 u119 119) u123 123),Z3880,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1436,Z2691,Z3914⟩,⟨(R u1 Z417 1),(R u34 Z1802 34),Z3010,(R Z4030 u87 87)⟩,⟨(R (R u15 Z750 15) u31 31),(R u112 Z2046 112),Z3463,(R (R u15 Z750 15) u31 31)⟩,⟨(R u18 Z1094 18),Z2294,Z3733,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1509,(R (R Z2752 u119 119) u125 125),Z3936⟩,⟨(R u15 Z513 15),Z1881,(R (R Z3119 u123 123) u128 128),(R Z4054 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2103,Z3538,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1185,(R u63 Z2396 63),Z3806,Z1185⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u95 Z1640 95) 96),Z2799,Z3959⟩,⟨Z597,(R u98 Z1937 98),(R (R Z3229 u110 110) u128 128),Z4108⟩,⟨Z938,(R Z2191 u59 59),Z3594,Z938⟩,⟨(R u57 Z1248 57),(R (R (R Z2539 u97 97) u114 114) u121 121),Z3858,(R u57 Z1248 57)⟩⟩,⟨⟨(R u15 Z308 15),Z1763,(R (R Z2909 u119 119) u128 128),Z4008⟩,⟨Z692,(R (R Z2009 u111 111) u119 119),Z3335,Z4131⟩,⟨(R u82 Z1011 82),Z2233,Z3661,(R u82 Z1011 82)⟩,⟨Z1355,(R (R Z2646 u119 119) u123 123),Z3884,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1440,(R Z2697 u114 114),Z3920⟩,⟨(R u1 Z426 1),(R u98 Z1828 98),(R (R Z3016 u114 114) u121 121),(R Z4036 u91 91)⟩,⟨(R u15 Z782 15),(R u112 Z2055 112),Z3488,(R u15 Z782 15)⟩,⟨(R u82 Z1115 82),(R Z2302 u61 61),Z3756,(R u82 Z1115 82)⟩⟩,⟨⟨Z159,(R Z1522 u32 32),Z2757,Z3942⟩,⟨(R u15 Z524 15),Z1893,Z3190,(R Z4060 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,Z3543,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1192,(R u63 (R u15 Z2402 15) 63),Z3828,Z1192⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),Z2859,(R Z3983 u91 91)⟩,⟨(R u15 Z620 15),Z1958,(R u63 Z3266 63),Z4113⟩,⟨Z970,Z2198,Z3603,Z970⟩,⟨(R u18 Z1290 18),Z2594,Z3862,(R u18 Z1290 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1768,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4014⟩,⟨(R Z719 u110 110),Z2017,Z3363,Z4149⟩,⟨Z1027,(R u112 Z2254 112),Z3682,Z1027⟩,⟨(R (R Z1367 u31 31) u59 59),Z2655,Z3895,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1469 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),(R Z3924 u93 93)⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),(R Z3093 u59 59),(R Z4042 u91 91)⟩,⟨(R u96 Z817 96),Z2065,Z3495,(R u96 Z817 96)⟩,⟨Z1132,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3774,Z1132⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1540 96),Z2781,Z3947⟩,⟨Z547,(R Z1901 u97 97),(R Z3199 u61 61),Z4081⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3577,(R u82 Z907 82)⟩,⟨(R u96 Z1225 96),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z3833,(R u96 Z1225 96)⟩⟩,⟨⟨Z261,(R u34 (R Z1729 u2 2) 34),(R Z2883 u55 55),Z3991⟩,⟨(R u15 Z630 15),(R Z1982 u55 55),Z3318,Z4119⟩,⟨(R u18 Z981 18),(R (R Z2219 u111 111) u123 123),Z3633,(R u18 Z981 18)⟩,⟨(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),Z3873,(R u18 Z1303 18)⟩⟩,⟨⟨Z366,Z1778,(R u57 Z2966 57),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u15 Z725 15),Z2030,Z3397,Z4156⟩,⟨Z1039,Z2259,Z3689,Z1039⟩,⟨Z1402,Z2673,(R Z3900 u87 87),Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1415 u32 32),Z2682,Z3908⟩,⟨Z387,(R Z1795 u97 97),Z3003,(R Z4026 u87 87)⟩,⟨(R (R u15 Z747 15) u31 31),(R u112 Z2042 112),Z3437,Z4163⟩,⟨(R u18 Z1077 18),(R u112 Z2268 112),Z3721,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1506,(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨Z497,Z1874,Z3112,(R Z4049 u91 91)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u57 Z2080 57),Z3517,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2339,Z3799,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z218,(R u96 (R u95 Z1634 95) 96),Z2793,Z3955⟩,⟨Z587,(R u34 Z1916 34),(R (R Z3225 u125 125) u128 128),Z4103⟩,⟨Z926,Z2172,Z3589,Z926⟩,⟨(R u57 Z1239 57),(R u57 Z2499 57),Z3847,(R u57 Z1239 57)⟩⟩,⟨⟨Z300,Z1746,Z2904,Z4003⟩,⟨Z653,(R (R Z2005 u111 111) u119 119),Z3328,Z4127⟩,⟨(R u82 Z1000 82),Z2227,Z3642,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R (R Z2642 u119 119) u123 123),Z3881,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1437 96),Z2692,Z3916⟩,⟨(R u1 Z420 1),(R u34 Z1810 34),(R (R Z3012 u114 114) u121 121),(R Z4032 u87 87)⟩,⟨Z777,(R u112 Z2051 112),Z3464,Z777⟩,⟨(R u82 Z1103 82),(R Z2297 u61 61),Z3735,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1510,Z2753,Z3938⟩,⟨(R u15 Z518 15),Z1882,(R (R Z3120 u123 123) u128 128),(R Z4055 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2112 u97 97),Z3539,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1186,(R u63 (R u15 Z2398 15) 63),Z3808,Z1186⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1644 96),(R Z2802 u114 114),Z3960⟩,⟨Z614,(R u98 Z1943 98),(R u63 Z3235 63),Z4109⟩,⟨Z940,(R Z2193 u59 59),Z3595,Z940⟩,⟨(R u57 Z1251 57),(R u34 (R u18 Z2551 18) 34),Z3859,(R u57 Z1251 57)⟩⟩,⟨⟨(R u15 Z309 15),Z1764,(R (R Z2910 u119 119) u128 128),Z4009⟩,⟨Z693,(R (R Z2010 u111 111) u119 119),Z3337,Z4132⟩,⟨Z1023,Z2239,Z3665,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),Z2647,Z3885,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1444 u91 91),(R Z2699 u114 114),Z3921⟩,⟨Z429,(R u98 Z1829 98),Z3071,(R Z4038 u91 91)⟩,⟨Z788,(R u112 Z2057 112),Z3489,Z788⟩,⟨(R u82 Z1119 82),Z2320,Z3763,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1526 u32 32),Z2762,(R Z3943 u87 87)⟩,⟨(R u15 Z525 15),Z1894,Z3193,(R Z4061 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3572,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1198,(R u112 Z2479 112),Z3829,Z1198⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),Z2879,(R Z3984 u91 91)⟩,⟨(R u15 Z621 15),Z1959,(R u63 Z3269 63),Z4114⟩,⟨(R u18 Z971 18),Z2200,Z3613,(R u18 Z971 18)⟩,⟨(R u18 Z1296 18),Z2598,Z3864,(R u18 Z1296 18)⟩⟩,⟨⟨(R u15 Z320 15),Z1769,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4015⟩,⟨(R Z720 u110 110),Z2018,Z3366,Z4151⟩,⟨Z1032,(R u112 Z2255 112),Z3684,Z1032⟩,⟨Z1394,Z2656,Z3896,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1470 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3926⟩,⟨(R u65 Z450 65),Z1852,(R Z3094 u59 59),(R Z4044 u91 91)⟩,⟨(R u112 Z818 112),(R u57 Z2067 57),Z3496,(R u112 Z818 112)⟩,⟨Z1135,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3784,Z1135⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1541 96),Z2782,Z3949⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1903 u97 97),(R Z3200 u61 61),Z4093⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3578,(R u82 Z910 82)⟩,⟨(R u96 Z1226 96),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z3835,(R u96 Z1226 96)⟩⟩,⟨⟨Z262,(R u98 Z1735 98),(R Z2884 u55 55),Z3994⟩,⟨(R u15 Z631 15),(R Z1983 u55 55),Z3319,Z4120⟩,⟨(R u18 Z983 18),(R (R Z2221 u111 111) u123 123),Z3635,(R u18 Z983 18)⟩,⟨(R u18 Z1306 18),(R (R Z2619 u55 55) u59 59),Z3874,(R u18 Z1306 18)⟩⟩,⟨⟨Z372,Z1780,(R u57 Z2968 57),(R Z4020 u87 87)⟩,⟨(R u15 Z726 15),(R Z2032 u48 48),Z3405,Z4157⟩,⟨Z1043,(R u112 Z2261 112),Z3690,Z1043⟩,⟨Z1403,Z2678,(R Z3901 u91 91),Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1432 96),Z2683,Z3912⟩,⟨Z404,(R Z1796 u97 97),Z3004,(R Z4028 u87 87)⟩,⟨(R (R u15 Z748 15) u31 31),Z2043,Z3452,Z4164⟩,⟨(R u18 Z1081 18),Z2273,Z3722,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1507,(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨Z498,Z1877,Z3117,(R Z4051 u93 93)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u57 Z2083 57),Z3524,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2348,Z3801,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R u95 Z1635 95) 96),Z2794,Z3956⟩,⟨Z588,(R u34 Z1918 34),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4104⟩,⟨Z934,Z2179,Z3591,Z934⟩,⟨(R u57 Z1242 57),Z2511,Z3849,(R u57 Z1242 57)⟩⟩,⟨⟨(R u15 Z302 15),Z1751,(R (R Z2906 u119 119) u128 128),Z4006⟩,⟨(R (R Z665 u79 79) u93 93),(R Z2006 u111 111),Z3331,Z4128⟩,⟨(R u82 Z1009 82),Z2231,Z3644,(R u82 Z1009 82)⟩,⟨Z1343,(R Z2644 u123 123),Z3882,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1438 96),Z2693,Z3917⟩,⟨(R u1 Z423 1),(R u98 Z1826 98),(R (R Z3013 u114 114) u121 121),(R Z4033 u87 87)⟩,⟨(R u15 Z778 15),(R u112 Z2052 112),Z3465,(R u15 Z778 15)⟩,⟨(R u82 Z1107 82),(R Z2299 u61 61),Z3739,(R u82 Z1107 82)⟩⟩,⟨⟨Z146,Z1519,Z2755,Z3939⟩,⟨(R u15 Z519 15),Z1886,(R (R Z3122 u123 123) u128 128),(R Z4057 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2114 u97 97) u121 121),Z3540,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1188,(R u63 Z2399 63),Z3823,Z1188⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1646 96),(R Z2804 u114 114),(R Z3981 u87 87)⟩,⟨Z618,(R u98 Z1944 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4110⟩,⟨Z953,(R Z2195 u59 59),Z3596,Z953⟩,⟨(R u57 Z1254 57),(R u34 (R u18 Z2557 18) 34),Z3860,(R u57 Z1254 57)⟩⟩,⟨⟨Z310,Z1765,(R u57 Z2922 57),Z4010⟩,⟨Z694,Z2011,Z3339,Z4143⟩,⟨Z1025,(R u112 Z2250 112),Z3668,Z1025⟩,⟨(R (R Z1364 u31 31) u59 59),Z2652,Z3886,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1455,Z2700,(R Z3922 u87 87)⟩,⟨(R u65 Z441 65),(R u98 Z1836 98),Z3084,(R Z4039 u91 91)⟩,⟨Z814,Z2060,Z3491,Z814⟩,⟨(R u82 Z1120 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3765,(R u82 Z1120 82)⟩⟩,⟨⟨Z194,(R u96 Z1538 96),Z2767,(R Z3944 u91 91)⟩,⟨(R u15 Z529 15),Z1898,Z3194,(R Z4063 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2125 34),Z3574,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1222 96),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3830,(R u96 Z1222 96)⟩⟩,⟨⟨Z247,(R u34 (R u1 Z1668 1) 34),(R Z2880 u55 55),(R Z3985 u93 93)⟩,⟨(R u15 Z622 15),Z1969,(R (R Z3290 u32 32) u48 48),Z4116⟩,⟨(R u18 Z972 18),Z2211,Z3620,(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),Z2604,Z3866,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1770,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4016⟩,⟨(R Z721 u110 110),Z2021,Z3375,Z4153⟩,⟨Z1037,(R u112 Z2256 112),Z3686,Z1037⟩,⟨Z1397,Z2664,Z3898,Z1397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1471 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨Z460,Z1854,(R Z3095 u59 59),(R Z4045 u91 91)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u57 Z2070 57),Z3498,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1141,Z2335,Z3787,Z1141⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1542 96),Z2783,Z3950⟩,⟨(R (R Z561 u79 79) u91 91),Z1905,(R Z3201 u61 61),Z4095⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z2157 98),Z3579,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u96 Z1228 96),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3837,(R u96 Z1228 96)⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z1736 98),Z2897,Z3995⟩,⟨(R u15 Z632 15),(R Z1984 u55 55),Z3323,Z4122⟩,⟨(R u18 Z985 18),(R (R Z2222 u111 111) u123 123),Z3637,(R u18 Z985 18)⟩,⟨(R u18 Z1308 18),(R (R Z2620 u55 55) u59 59),Z3875,(R u18 Z1308 18)⟩⟩,⟨⟨Z374,Z1789,(R u57 Z2969 57),(R Z4022 u87 87)⟩,⟨(R u15 Z729 15),(R u112 Z2039 112),Z3412,Z4158⟩,⟨Z1044,(R u112 Z2262 112),Z3691,Z1044⟩,⟨Z1404,Z2679,(R Z3902 u93 93),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1433 96),Z2690,Z3913⟩,⟨(R u1 Z411 1),(R u34 Z1800 34),Z3007,(R Z4029 u87 87)⟩,⟨(R (R u15 Z749 15) u31 31),(R u112 Z2045 112),Z3462,Z4167⟩,⟨(R u18 Z1087 18),Z2276,Z3724,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1508,(R Z2751 u125 125),Z3935⟩,⟨Z512,Z1880,(R (R Z3118 u123 123) u128 128),(R Z4053 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2091,Z3536,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R u63 Z2394 63),Z3803,Z1182⟩⟩,⟨⟨(R u65 Z226 65),(R u96 (R u95 Z1638 95) 96),Z2795,Z3957⟩,⟨Z590,(R u98 Z1932 98),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4106⟩,⟨Z935,Z2185,Z3593,Z935⟩,⟨Z1247,(R (R (R Z2538 u97 97) u114 114) u121 121),Z3854,Z1247⟩⟩,⟨⟨(R u15 Z305 15),Z1752,(R (R Z2907 u119 119) u128 128),Z4007⟩,⟨Z671,(R (R Z2008 u111 111) u119 119),Z3333,Z4129⟩,⟨(R u82 Z1010 82),Z2232,Z3651,(R u82 Z1010 82)⟩,⟨Z1349,(R (R Z2645 u119 119) u123 123),Z3883,Z1349⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1439 96),(R Z2696 u114 114),Z3918⟩,⟨(R u1 Z424 1),(R u98 Z1827 98),(R (R Z3015 u114 114) u121 121),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u15 Z779 15),(R u112 Z2054 112),Z3467,(R u15 Z779 15)⟩,⟨(R u82 Z1109 82),(R Z2300 u61 61),Z3741,(R u82 Z1109 82)⟩⟩,⟨⟨Z158,Z1520,Z2756,Z3941⟩,⟨Z522,Z1892,Z3177,(R Z4059 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2115 u97 97) u121 121),Z3542,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1189,(R u63 (R u15 Z2401 15) 63),Z3826,Z1189⟩⟩,⟨⟨(R u65 Z237 65),(R (R u96 Z1658 96) u128 128),(R Z2805 u114 114),(R Z3982 u87 87)⟩,⟨(R u15 Z619 15),(R Z1955 u110 110),(R u63 Z3265 63),Z4112⟩,⟨(R (R Z964 u87 87) u91 91),(R Z2196 u59 59),Z3602,(R (R Z964 u87 87) u91 91)⟩,⟨Z1288,(R u34 (R u18 Z2561 18) 34),Z3861,Z1288⟩⟩,⟨⟨(R u15 Z315 15),Z1766,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4013⟩,⟨Z695,Z2014,Z3341,Z4145⟩,⟨Z1026,Z2253,Z3670,Z1026⟩,⟨(R (R Z1366 u31 31) u59 59),Z2653,Z3891,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1464,(R (R Z2721 u55 55) u61 61),(R Z3923 u91 91)⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),(R Z3092 u59 59),(R Z4040 u91 91)⟩,⟨(R u112 Z816 112),Z2064,Z3493,(R u112 Z816 112)⟩,⟨Z1130,(R (R Z2324 u110 110) u111 111),Z3773,Z1130⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1539 96),Z2768,(R Z3945 u93 93)⟩,⟨(R u15 Z531 15),(R Z1900 u97 97),(R Z3198 u61 61),(R Z4064 u93 93)⟩,⟨(R u82 Z906 82),(R u34 Z2126 34),Z3575,(R u82 Z906 82)⟩,⟨(R u96 Z1223 96),(R u112 (R (R Z2483 u110 110) u111 111) 112),Z3832,(R u96 Z1223 96)⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1669 1) 34),(R Z2881 u55 55),(R Z3986 u93 93)⟩,⟨Z628,(R Z1979 u55 55),Z3317,Z4118⟩,⟨(R u18 Z974 18),(R (R Z2217 u111 111) u123 123),Z3632,(R u18 Z974 18)⟩,⟨(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),Z3868,(R u18 Z1299 18)⟩⟩,⟨⟨Z353,Z1777,Z2965,(R (R Z4017 u87 87) u91 91)⟩,⟨(R Z723 u110 110),Z2027,Z3395,Z4154⟩,⟨Z1038,Z2258,Z3688,Z1038⟩,⟨Z1398,Z2665,Z3899,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1473 u31 31) u61 61),Z2732,Z3929⟩,⟨Z472,Z1866,(R Z3096 u59 59),(R Z4046 u91 91)⟩,⟨(R u96 Z820 96),(R u57 Z2076 57),Z3500,(R u96 Z820 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2336,Z3789,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1546,Z2787,Z3951⟩,⟨(R (R Z563 u79 79) u91 91),(R u34 Z1906 34),Z3221,Z4099⟩,⟨Z917,(R u98 Z2158 98),Z3581,Z917⟩,⟨(R Z1231 u87 87),(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3840,(R Z1231 u87 87)⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1739 98),Z2898,Z3996⟩,⟨(R u15 Z634 15),Z1985,Z3325,Z4123⟩,⟨(R u82 Z997 82),Z2223,Z3639,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),Z2623,Z3876,(R u82 Z1325 82)⟩⟩,⟨⟨Z377,Z1790,(R u57 Z2971 57),(R Z4023 u87 87)⟩,⟨(R u15 Z735 15),Z2040,Z3417,Z4160⟩,⟨Z1048,(R u112 Z2266 112),Z3694,Z1048⟩,⟨Z1410,Z2680,Z3906,Z1410⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
