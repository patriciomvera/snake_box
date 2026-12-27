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
private def s2209567 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3506557) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88858040197222780681601030) (lf 114363102445710) (lf 139104396091565)) (node (node (lf 95118293049483) (lf 442403) (lf 95118293049483) (lf 95118293049483)) (lf 132503030833297) (lf 1745045) (lf 2072701)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 1414163272303001642) (lf 14698569883) (lf 3408175)) (node (lf 10478020867438799962132) (lf 5973352521) (lf 1044962122311188646) (lf 3391835))) (node (node (node (lf 9597689991) (lf 9664118800) (lf 9597689991) (lf 9597689991)) (lf 12416524425) (lf 132505178595533) (lf 132507057856689)) (node (node (lf 5301985295) (lf 15704809578) (lf 5301985295) (lf 5301985295)) (lf 98968060313746) (lf 972895731106496662) (lf 8658067569)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 12684992669) (lf 15101173917) (lf 3211577)) (node (lf 1288081172219478030) (lf 58829174317131) (lf 132506789404873) (lf 3342691))) (node (node (node (lf 92919001325703) (lf 10200924184) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 8265082710607389065360) (lf 8389599349)) (node (node (lf 97317584773263) (lf 15704342574) (lf 97317584773263) (lf 97317584773263)) (lf 12416622741) (lf 53332287234073) (lf 3482023)) (node (node (lf 119309428007063) (lf 15435874405) (lf 119309428007063) (lf 119309428007063)) (lf 11953940565911115726914) (lf 1843297) (lf 3227973)) (node (lf 15100813469) (lf 129206509461643) (lf 59930564976683) (lf 3178861))) (node (node (node (lf 80396297311661228071944203) (lf 10469359644) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 26941189349391) (lf 118211795902611) (lf 66528306077785)) (node (node (lf 5570453523) (lf 548922) (lf 5570453523) (lf 5570453523)) (lf 31339772715033) (lf 136903762026649) (lf 3440927)) (node (lf 6107144219) (lf 118211393167559) (lf 15705333922) (lf 3539279)) (node (lf 10773348927599370633250) (lf 1941709) (lf 62129722712109) (lf 3539315)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 62127843434573) (lf 1135039063399170220)) (node (node (lf 112711552966797) (lf 1335363) (lf 112711552966797) (lf 112711552966797)) (lf 16174686353) (lf 47834326425623) (lf 1711438235534524524)) (node (node (lf 1677910035) (lf 123159127523406) (lf 1677910035) (lf 1677910035)) (lf 1548349) (lf 15101288661) (lf 3522863)) (node (lf 103914386137229) (lf 14564270279) (lf 1908841) (lf 3539291))) (node (node (node (lf 10134610055) (lf 117657408552976) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 114912858284177) (lf 132506990739632)) (node (node (lf 113259362508938) (lf 16644333688) (lf 113259362508938) (lf 113259362508938)) (lf 1482805) (lf 53332287348821) (lf 8657969249)) (node (node (lf 1253401) (lf 14630559834) (lf 1253401) (lf 1253401)) (lf 1548473) (lf 1135030266031145164) (lf 3391803)) (node (lf 6509830173) (lf 58829174300683) (lf 128108608430249) (lf 3457383))) (node (node (node (lf 110512261177481) (lf 113259898847256) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 8855446076609772716176) (lf 8389566517)) (node (node (lf 114910844559497) (lf 475190) (lf 114910844559497) (lf 114910844559497)) (lf 16443154581) (lf 103972048106303450790821912) (lf 3424519)) (node (node (lf 101715631349897) (lf 16912449637) (lf 101715631349897) (lf 101715631349897)) (lf 14228750536) (lf 12987084341976450662432) (lf 3162439)) (node (lf 15100813457) (lf 1679437) (lf 1630362445917274154) (lf 3285391))) (node (node (node (lf 10403045515) (lf 113260167282716) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 119860996235410) (lf 13872528070710125068344)) (node (node (lf 10403111059) (lf 15033172026) (lf 10403111059) (lf 10403111059)) (lf 11511308765289616048152) (lf 136903761928345) (lf 3178789)) (node (lf 3959644179) (lf 118210990497927) (lf 958565) (lf 3162451)) (node (lf 1417385) (lf 43435743043599) (lf 68727060930637) (lf 3252619)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 62128917192783) (lf 62129722695729)) (node (node (lf 25839664226315) (lf 14362632278) (lf 25839664226315) (lf 25839664226315)) (lf 3691421747) (lf 12617996332616565440534) (lf 16980549869)) (node (node (lf 5838675991) (lf 131955220676686) (lf 5838675991) (lf 5838675991)) (lf 68723570860077) (lf 16980336853) (lf 3424565)) (node (lf 2214813719) (lf 15638077641) (lf 66527500755017) (lf 3440993))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 32438747488267) (lf 132506252353741) (lf 7852548179)) (node (node (lf 44531361882121) (lf 475182) (lf 44531361882121) (lf 44531361882121)) (lf 7852204085) (lf 66526963769431) (lf 3195139)) (node (node (lf 84628054144109948558278664) (lf 136354072559706) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1515681) (lf 6510338127) (lf 3522875)) (node (lf 18143888220177) (lf 120410416455883) (lf 136904835670185) (lf 3309929))) (node (node (node (lf 900812294652502150) (lf 10201374744) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 6107603027) (lf 139104933028053)) (node (node (lf 7674638256168252850316) (lf 14630469686) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 30239992635415) (lf 123709622509769) (lf 3424531)) (node (node (lf 7969822190145161576596) (lf 138553901154406) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 56630687899719) (lf 15101272273) (lf 3244363)) (node (lf 417827) (lf 5436448781) (lf 129758144512170) (lf 3482023))) (node (node (node (lf 13624369291) (lf 10469810204) (lf 13624369291) (lf 13624369291)) (lf 26941189365777) (lf 7852433491) (lf 136905641107641)) (node (node (lf 14161240211) (lf 16107044922) (lf 14161240211) (lf 14161240211)) (lf 12416524441) (lf 9150593986187708924056) (lf 3309861)) (node (lf 6107389979) (lf 127008023044231) (lf 1612345848116297798) (lf 3408215)) (node (lf 1368103) (lf 12322848423038629232654) (lf 110016824868412175078228012) (lf 3449251)))) (node (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 3154239499) (lf 15033720928) (lf 3154239499) (lf 3154239499)) (lf 3959873587) (lf 118211661586583) (lf 139104597409980)) (node (node (lf 3691175943) (lf 123159664394326) (lf 3691175943) (lf 3691175943)) (lf 11658900734477227950124) (lf 16980336797) (lf 3473719)) (node (lf 1288047087359016974) (lf 15638012041) (lf 108807456308923179341512744) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 138548129792016) (lf 22541666230281) (lf 22541666230281)) (lf 90068884478223274941366282) (lf 123709085524113) (lf 203417436569650)) (node (node (lf 79724190736521) (lf 14630469678) (lf 79724190736521) (lf 79724190736521)) (lf 12685058227) (lf 66526963769429) (lf 3326211)) (node (node (lf 101715094462613) (lf 128657893703776) (lf 101715094462613) (lf 101715094462613)) (lf 614467) (lf 778331) (lf 3350935)) (node (lf 10805813401) (lf 120410282221707) (lf 1117020816129196200) (lf 3441003))) (node (node (node (lf 5033287691) (lf 136349643374616) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 5839151123) (lf 136355885252788)) (node (node (lf 3422740499) (lf 15704342582) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 119311441666201) (lf 3391773)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 56630687883271) (lf 1859683) (lf 3408207)) (node (lf 1466531) (lf 13758980237) (lf 129207784521898) (lf 3391859))) (node (node (node (lf 24740957921293) (lf 136349911810076) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688721) (lf 14295916693) (lf 136905573990584)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 33539064487979) (lf 1558297154224275482) (lf 3162411)) (node (lf 120407060603019) (lf 1646665) (lf 128108608643271) (lf 3539287)) (node (lf 30239724199943) (lf 113813078204559) (lf 132507057873069) (lf 3375485))))) (node (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (lf 88859811084653856798556166) (lf 113813011087502) (lf 132507057627309)) (node (node (lf 112710479093899) (lf 1335350) (lf 112710479093899) (lf 112710479093899)) (lf 11879653521) (lf 1761367) (lf 70926889558125)) (node (node (lf 117108525703317) (lf 16912449603) (lf 117108525703317) (lf 117108525703317)) (lf 1414163272303001626) (lf 14698504347) (lf 3440943)) (node (lf 10478020867438799962124) (lf 7047094345) (lf 1044962122311188646) (lf 3440987))) (node (node (node (lf 10134560903) (lf 9664151568) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 114912858316945) (lf 132507057660081)) (node (node (lf 113809185431691) (lf 16107044899) (lf 113809185431691) (lf 113809185431691)) (lf 12081062050) (lf 118761685827734) (lf 8658067553)) (node (node (lf 118207768879239) (lf 136353804124246) (lf 118207768879239) (lf 118207768879239)) (lf 16980091053) (lf 16980385949) (lf 3277113)) (node (lf 1318945) (lf 58829979623499) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 110511187370119) (lf 10200989720) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 8855378520966094717072) (lf 8121131093)) (node (node (lf 114910844559503) (lf 16107044910) (lf 114910844559503) (lf 114910844559503)) (lf 16443187381) (lf 66526963769369) (lf 3514795)) (node (node (lf 101715094446217) (lf 15704342629) (lf 101715094446217) (lf 101715094446217)) (lf 1679561) (lf 53332287299617) (lf 3260741)) (node (lf 10805780625) (lf 129207314768011) (lf 58830516477995) (lf 3244397))) (node (node (node (lf 9597722763) (lf 10469425180) (lf 9597722763) (lf 9597722763)) (lf 26941189316623) (lf 120410953375891) (lf 66528305946681)) (node (node (lf 82814444134824463330082835) (lf 13825065018) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 66524279136297) (lf 136904298930377) (lf 3473695)) (node (lf 32437539397651) (lf 127007486189767) (lf 827491) (lf 3178833)) (node (lf 1384611) (lf 1679501) (lf 68726792478797) (lf 3228021)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 53331750412361) (lf 1974385)) (node (node (lf 918828891648401546) (lf 13825064995) (lf 918828891648401546) (lf 918828891648401546)) (lf 1080961228892078224) (lf 12617996333166656897094) (lf 14020102025498824900668)) (node (node (lf 30238247673875) (lf 13825253454) (lf 30238247673875) (lf 30238247673875)) (lf 33539064504349) (lf 15101288653) (lf 3178801)) (node (lf 12684861589) (lf 15638012103) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 11208351879) (lf 119856431841296) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 132506252353743) (lf 132506990543024)) (node (node (lf 113259362508934) (lf 16912449571) (lf 113259362508934) (lf 113259362508934)) (lf 4094074931) (lf 66526426882133) (lf 14167680481138641338464)) (node (node (lf 31338296188951) (lf 126458467762266) (lf 31338296188951) (lf 31338296188951)) (lf 1548465) (lf 1135026967093543068) (lf 3440955)) (node (lf 2214797329) (lf 99739700883462732043010058) (lf 136905372803273) (lf 3539303))) (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 1728595) (lf 68727597867093)) (node (node (lf 6493974569610265067656) (lf 548918) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9002857885867424759956) (lf 123709622509781) (lf 3457291)) (node (node (lf 119309428007049) (lf 128658296356966) (lf 119309428007049) (lf 119309428007049)) (lf 1630279) (lf 12987084341976450596896) (lf 3211591)) (node (lf 1335331) (lf 5436448843) (lf 1630361895557480490) (lf 3375473))) (node (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 119861130453138) (lf 13872528070709319761976)) (node (node (lf 12013723795) (lf 827450) (lf 12013723795) (lf 12013723795)) (lf 12416622745) (lf 9150593986187843240136) (lf 3195173)) (node (lf 6107127827) (lf 127008023109831) (lf 1892455) (lf 3293523)) (node (lf 1482921) (lf 12322848423588720623686) (lf 68727060930605) (lf 3375481)))) (node (node (node (node (lf 1543626759) (lf 3244417) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 53331750412305) (lf 70926083956785)) (node (node (lf 3154255887) (lf 14630469667) (lf 3154255887) (lf 3154255887)) (lf 3959857203) (lf 119311441748167) (lf 139104664527037)) (node (node (lf 47832447000599) (lf 136353267253326) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860061) (lf 14698586269) (lf 3359031)) (node (lf 2214813711) (lf 14027399305) (lf 66527500754985) (lf 3473761))) (node (node (node (lf 13356032135) (lf 128652524994576) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 123709085556881) (lf 7852417075)) (node (node (lf 44533509398537) (lf 548910) (lf 44533509398537) (lf 44533509398537)) (lf 7852236853) (lf 53332287348761) (lf 3227907)) (node (node (lf 84628054252200188107210772) (lf 138553095848026) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1450145) (lf 794719) (lf 3178813)) (node (lf 53328528777241) (lf 129206509478091) (lf 1117024664621465800) (lf 3342697))) (node (node (node (lf 1138699) (lf 126454038577176) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 5704933395) (lf 139104933028021)) (node (node (lf 7674638256168252850312) (lf 15033172022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146674501828646) (lf 136904298930391) (lf 3211543)) (node (node (lf 7969822186296669536392) (lf 131957099724906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 56630687948871) (lf 15101272225) (lf 3293515)) (node (lf 811043) (lf 14027432139) (lf 1062978719843958954) (lf 3506545))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 62125695688749) (lf 14564368595) (lf 136904835801273)) (node (node (lf 14161436819) (lf 16643981370) (lf 14161436819) (lf 14161436819)) (lf 16711622825) (lf 1794139) (lf 3326245)) (node (lf 50031738707979) (lf 963883583378350214) (lf 1612345848116297766) (lf 3424599)) (node (lf 30239724216359) (lf 114912858300615) (lf 110016824881924623227781164) (lf 3539321)))) (node (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 62128917192721) (lf 13577380161132188794928)) (node (node (lf 5301723147) (lf 1335397) (lf 5301723147) (lf 5301723147)) (lf 3691405331) (lf 118761685926086) (lf 1056863)) (node (node (lf 5838659591) (lf 14362124374) (lf 5838659591) (lf 5838659591)) (lf 11658900734476825231388) (lf 16980386005) (lf 3506487)) (node (lf 1288081172622163990) (lf 8560262142083443769480) (lf 108807751456828358694338600) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 85772107743256) (lf 40133852274697) (lf 40133852274697)) (lf 90068884532266470469812234) (lf 132505178546321) (lf 203417436438578)) (node (node (lf 97316511015053) (lf 15033172014) (lf 97316511015053) (lf 97316511015053)) (lf 12148170901) (lf 53332287332377) (lf 3350935)) (node (node (lf 119307280507029) (lf 131956428636256) (lf 119307280507029) (lf 119307280507029)) (lf 680003) (lf 6376054863) (lf 3547567)) (node (lf 123705863938201) (lf 129206375243915) (lf 1117024664621220008) (lf 3457387))) (node (node (node (lf 2885902347) (lf 138548666662936) (lf 2885902347) (lf 2885902347)) (lf 15906218125) (lf 6107586579) (lf 138554908508340)) (node (node (lf 5570224147) (lf 16107044918) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 136903762043033) (lf 3490077)) (node (node (lf 1946378259) (lf 138554572243056) (lf 1946378259) (lf 1946378259)) (lf 98530627489893313900199942) (lf 7181492323) (lf 3440975)) (node (lf 1859747) (lf 1712333) (lf 1941613) (lf 3424627))) (node (node (node (lf 9887797121270329483274) (lf 138548935098396) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11216124826914660876304) (lf 1777877) (lf 1121530463204868280)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 33539064487963) (lf 1558297154224209946) (lf 3309867)) (node (lf 119857170497674) (lf 5436416071) (lf 128108608413863) (lf 3178841)) (node (lf 56628540203047) (lf 114363102478534) (lf 139104127639757) (lf 3391869))))) (node (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 92370185240710) (lf 1712209) (lf 1080994218401956012)) (node (node (lf 95118293082253) (lf 475171) (lf 95118293082253) (lf 95118293082253)) (lf 16174686377) (lf 48934106587207) (lf 70926889558077)) (node (node (lf 954862087519248530) (lf 117661569302606) (lf 954862087519248530) (lf 954862087519248530)) (lf 1414163272302936090) (lf 120410684874907) (lf 3457327)) (node (lf 86322065875085) (lf 7047159881) (lf 127558852591782) (lf 3473755))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 123709085573321) (lf 132506789224625)) (node (node (lf 113809185431687) (lf 16107462768) (lf 113809185431687) (lf 113809185431687)) (lf 98968060313746) (lf 118211594469526) (lf 8658034801)) (node (node (lf 83573018345606) (lf 138552827412566) (lf 83573018345606) (lf 83573018345606)) (lf 16980091037) (lf 16980287645) (lf 3309881)) (node (lf 2214830105) (lf 58829979639883) (lf 136904835915977) (lf 3408231))) (node (node (node (lf 92919001391241) (lf 10201022488) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 8855446076609906966672) (lf 8121131061)) (node (node (lf 97316510998665) (lf 16643981358) (lf 97316510998665) (lf 97316510998665)) (lf 12685058197) (lf 66526426767385) (lf 3547567)) (node (node (lf 119307280490633) (lf 16107044965) (lf 119307280490633) (lf 119307280490633)) (lf 1745097) (lf 12987084341976450662480) (lf 3293509)) (node (lf 123705863905425) (lf 981897982156300426) (lf 1630362445917470794) (lf 3309933))) (node (node (node (lf 10403029131) (lf 10469457948) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 981902380739747986) (lf 13872528070710125199448)) (node (node (lf 10134659219) (lf 14362001466) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 123709622395033) (lf 3490079)) (node (lf 32437539397643) (lf 113812943986823) (lf 860261) (lf 3211601)) (node (lf 1417379) (lf 1695823) (lf 68726792478765) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 7046766631) (lf 62127843434569) (lf 70926084186217)) (node (node (lf 918828892453707914) (lf 13825761358) (lf 918828892453707914) (lf 918828892453707914)) (lf 1466419) (lf 12617996333166656897046) (lf 1711438235534524476)) (node (node (lf 1677910023) (lf 126457662455886) (lf 1677910023) (lf 1677910023)) (lf 68723570860085) (lf 16980386011) (lf 3244337)) (node (lf 12684861581) (lf 13490512009) (lf 62129454243913) (lf 3375457))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 58827026571307) (lf 123709085573265) (lf 132506722107568)) (node (node (lf 113259295359110) (lf 16912769148) (lf 113259295359110) (lf 113259295359110)) (lf 7852171315) (lf 48934106603545) (lf 3162371)) (node (node (lf 48932092911641) (lf 128657491050586) (lf 48932092911641) (lf 48932092911641)) (lf 1548449) (lf 1135030265628426396) (lf 3473723)) (node (lf 6509830169) (lf 99740291179273090748661770) (lf 136905372803241) (lf 3211625))) (node (node (node (lf 756688309946753158) (lf 119856968712216) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879686315) (lf 50033618231379) (lf 68727597867061)) (node (node (lf 7674566190327676371080) (lf 13825065014) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 31339772796967) (lf 136903762043093) (lf 3244301)) (node (node (lf 6789122479188201341064) (lf 131956831289446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 47834058006599) (lf 106390194929471083827036192) (lf 3342663)) (node (lf 319523) (lf 7315497035) (lf 130307900334283) (lf 3408241))) (node (node (node (lf 13624270987) (lf 119857237147676) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 1744981) (lf 136905641238745)) (node (node (lf 14161207443) (lf 15435874362) (lf 14161207443) (lf 14161207443)) (lf 16711622837) (lf 8265118743802991411352) (lf 3227941)) (node (lf 3959644171) (lf 118211393151111) (lf 57731273482279) (lf 3342675)) (node (lf 1482925) (lf 12322848423588720623630) (lf 68726792233005) (lf 3408249)))) (node (node (node (node (lf 2617368583) (lf 3309953) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 62127843434513) (lf 13577380161132188991568)) (node (node (lf 5301739535) (lf 14631067738) (lf 5301739535) (lf 5301739535)) (lf 3557187603) (lf 119311441748119) (lf 16980549821)) (node (node (lf 3691175955) (lf 138552290541646) (lf 3691175955) (lf 3691175955)) (lf 68723570810909) (lf 16980336845) (lf 3408183)) (node (lf 2214780943) (lf 15638143177) (lf 66528037642313) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026554891) (lf 132505178579089) (lf 6644457523)) (node (node (lf 82208726765350394861289480) (lf 13825065006) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 93091568025198314593337364) (lf 66526426882121) (lf 3260675)) (node (node (lf 84628054252200188107210760) (lf 15033213024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366442483872) (lf 6376087639) (lf 3277117)) (node (lf 53328528744465) (lf 113813212455051) (lf 1117024664621465768) (lf 3359083))) (node (node (node (lf 1812062219) (lf 128653061865496) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 6107619411) (lf 136905641074869)) (node (node (lf 7674638256168252833928) (lf 827446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146674501828630) (lf 123709622509721) (lf 3424537)) (node (node (lf 7969822190145161576584) (lf 136355146301546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 47834057990151) (lf 15101206689) (lf 3342667)) (node (lf 1368227) (lf 1679563) (lf 129758144315562) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 128653330300956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189333009) (lf 1745107) (lf 136905574121688)) (node (node (lf 1220629) (lf 16912449594) (lf 1220629) (lf 1220629)) (lf 16711622809) (lf 50033349713947) (lf 3211559)) (node (lf 85232590957988797898440714) (lf 1035941177416278150) (lf 1612345848116068390) (lf 3473751)) (node (lf 56628003282983) (lf 114912858300559) (lf 139104396091627) (lf 3187075)))) (node (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 101553901350691461298487368) (lf 13577380161131920359472)) (node (node (lf 3154239495) (lf 15436374118) (lf 3154239495) (lf 3154239495)) (lf 3959840787) (lf 972895731106496662) (lf 25636634718)) (node (node (lf 5838921751) (lf 126458199326806) (lf 5838921751) (lf 5838921751)) (lf 12685058205) (lf 15101239453) (lf 3522871)) (node (lf 1288081172622163982) (lf 1663051) (lf 108807751488355205353373736) (lf 3228003))) (node (node (node (lf 84122371432583) (lf 10200834072) (lf 84122371432583) (lf 84122371432583)) (lf 94569476931722) (lf 132506252353681) (lf 203416228479026)) (node (node (lf 88520417992841) (lf 827438) (lf 88520417992841) (lf 88520417992841)) (lf 16443154611) (lf 66526426865689) (lf 3416479)) (node (node (lf 101715094462601) (lf 136354475212896) (lf 101715094462601) (lf 101715094462601)) (lf 811075) (lf 778327) (lf 3178821)) (node (lf 10805813393) (lf 129207314800843) (lf 1925227) (lf 3506539))) (node (node (node (lf 5033385995) (lf 10469269532) (lf 5033385995) (lf 5033385995)) (lf 8707709976289488486540) (lf 102157552558725185994768402) (lf 2039929)) (node (node (lf 3422773267) (lf 16643981366) (lf 3422773267) (lf 3422773267)) (lf 31339772813337) (lf 136904298930389) (lf 3359007)) (node (node (lf 1946378251) (lf 138555109113976) (lf 1946378251) (lf 1946378251)) (lf 98531217785703672605851654) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 368681) (lf 15906513101) (lf 68727060930667) (lf 3473779))) (node (node (node (lf 9887797121271134789642) (lf 376867) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879686289) (lf 16443449557) (lf 136904768684216)) (node (node (lf 86321931657363) (lf 15704342595) (lf 86321931657363) (lf 86321931657363)) (lf 33539064422427) (lf 12765570287405265141786) (lf 3326251)) (node (lf 1286173) (lf 5973286983) (lf 127558852821190) (lf 3277145)) (node (lf 56628003266567) (lf 936862535504150670) (lf 139104127639725) (lf 3416479))))) (node (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 126455045701766) (lf 53331750412365) (lf 1135037413930401964)) (node (node (lf 112710479126669) (lf 1335354) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 48934106587159) (lf 68727329366077)) (node (node (lf 1237015) (lf 119860592590926) (lf 1237015) (lf 1237015)) (lf 1414162721943142426) (lf 120410617757850) (lf 3506479)) (node (lf 103914386186389) (lf 14027399367) (lf 127008761233574) (lf 3490139))) (node (node (node (lf 13355786375) (lf 113259361976336) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 132505178595529) (lf 132506990739664)) (node (node (lf 79174434898054) (lf 16643981347) (lf 79174434898054) (lf 79174434898054)) (lf 12013813906) (lf 1777753) (lf 8658034785)) (node (node (lf 117657878806662) (lf 123159932829786) (lf 117657878806662) (lf 117657878806662)) (lf 1135011022027194524) (lf 16980222109) (lf 3359035)) (node (lf 2214830097) (lf 50033081278475) (lf 136904835915945) (lf 3424615))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 8855446076609906933904) (lf 8389566549)) (node (node (lf 114910844559501) (lf 16912449582) (lf 114910844559501) (lf 114910844559501)) (lf 16443220149) (lf 103972048137830297584173128) (lf 3383707)) (node (node (lf 119309428007061) (lf 16643981413) (lf 119309428007061) (lf 119309428007061)) (lf 1745101) (lf 12986944728738332016672) (lf 3342661)) (node (lf 15100813465) (lf 1053962173263995018) (lf 1630362445917470762) (lf 3342701))) (node (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 117661972979858) (lf 13872528070710125199416)) (node (node (lf 14161191059) (lf 14630469690) (lf 14161191059) (lf 14161191059)) (lf 11511025036863824265240) (lf 136904298930329) (lf 3522847)) (node (lf 50031738724379) (lf 127008023060679) (lf 893029) (lf 3244369)) (node (lf 1482915) (lf 44535523139655) (lf 59930564993069) (lf 3342709)))) (node (node (node (node (lf 89070240874630) (lf 3506559) (lf 89070240874630) (lf 89070240874630)) (lf 3825606697) (lf 44535523123217) (lf 62129722695761)) (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 12617996333166656798742) (lf 1711438235534458940)) (node (node (lf 3691192343) (lf 128656685744206) (lf 3691192343) (lf 3691192343)) (lf 33539064438813) (lf 15101288605) (lf 3277107)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 62129454243881) (lf 3408225))) (node (node (node (lf 11208417415) (lf 9664503824) (lf 11208417415) (lf 11208417415)) (lf 58827831877675) (lf 132505178595473) (lf 1085497268139327664)) (node (node (lf 1187857) (lf 442414) (lf 1187857) (lf 1187857)) (lf 4094107701) (lf 53332287348809) (lf 3187075)) (node (node (lf 84626873552489231146975240) (lf 131956025983066) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1515697) (lf 6510338139) (lf 3506491)) (node (lf 6509830161) (lf 99740291233316286277107722) (lf 132506789159081) (lf 3228009))) (node (node (node (lf 900812294115631238) (lf 123155503644696) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 5839167571) (lf 112434676557187076642734132)) (node (node (lf 7674638247921714299016) (lf 14362001462) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772698647) (lf 119311441764505) (lf 3457297)) (node (node (lf 7969714099905612644488) (lf 136354877866086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 56630151028807) (lf 12987084341976047943712) (lf 3162443)) (node (lf 352291) (lf 7315529805) (lf 129758144512202) (lf 3457393))) (node (node (node (lf 11476885643) (lf 123155772080156) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 5973385299) (lf 136905641238713)) (node (node (lf 12013756563) (lf 15704342586) (lf 12013756563) (lf 12013756563)) (lf 136901614280857) (lf 9150562459341049888920) (lf 3260709)) (node (lf 6107127819) (lf 127007486173319) (lf 57731273252903) (lf 3359063)) (node (lf 98967590600866) (lf 12322848423588720590862) (lf 110016382146554406048989228) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 83572547584016) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 62128917192781) (lf 13577380161132188991536)) (node (node (lf 43433863553039) (lf 15033172003) (lf 43433863553039) (lf 43433863553039)) (lf 32439284424723) (lf 119311441649815) (lf 16980484285)) (node (node (lf 5838659603) (lf 119861129461846) (lf 5838659603) (lf 5838659603)) (lf 68723570745373) (lf 14698520733) (lf 3424567)) (node (lf 1812127759) (lf 14564270217) (lf 66528037642281) (lf 3514795))) (node (node (node (lf 13745036271623) (lf 136349106503696) (lf 13745036271623) (lf 13745036271623)) (lf 90067113590792198824411146) (lf 132506252353737) (lf 203417436569682)) (node (node (lf 82209907429036952849072140) (lf 14362001454) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416622771) (lf 66526426882073) (lf 3293443)) (node (node (lf 84122774184073) (lf 126458870415456) (lf 84122774184073) (lf 84122774184073)) (lf 581699) (lf 6376087631) (lf 3309885)) (node (lf 88521223381137) (lf 129207314784459) (lf 1080992019110232232) (lf 3391851))) (node (node (node (lf 2885804043) (lf 131951596797976) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 50033618214931) (lf 138555110105300)) (node (node (lf 1812127763) (lf 15435874358) (lf 1812127763) (lf 1812127763)) (lf 1396146674501730326) (lf 136903762043081) (lf 3244315)) (node (node (lf 7969822190145161560200) (lf 138554169589866) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 56630151012359) (lf 123709555343520) (lf 3359055)) (node (lf 1400995) (lf 15906480331) (lf 1062978719843958954) (lf 3359091))) (node (node (node (lf 15944059559947) (lf 131951865233436) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688745) (lf 16443416787) (lf 136905574121656)) (node (node (lf 15944596496403) (lf 13825065027) (lf 15944596496403) (lf 15944596496403)) (lf 1116994424494424216) (lf 1558297154224275530) (lf 3309863)) (node (lf 120407060603027) (lf 1035945575462789254) (lf 1612345298024710182) (lf 3490135)) (node (lf 56628540153895) (lf 114912858267791) (lf 132507057873101) (lf 3219847)))) (node (node (node (node (lf 79187223900077411688054791) (lf 9664053264) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637815465) (lf 123709085573325) (lf 132507057856721)) (node (node (lf 5301723143) (lf 15704342563) (lf 5301723143) (lf 5301723143)) (lf 92484965266054652776169490) (lf 118761685926038) (lf 8658067577)) (node (node (lf 84023517546404981246148614) (lf 128657222615126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16980091061) (lf 16980385997) (lf 3178809)) (node (lf 1288081172622131214) (lf 50033081294923) (lf 136905372803303) (lf 3309923))) (node (node (node (lf 110510650499207) (lf 10939990040) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 8855446076609906966728) (lf 2007157)) (node (node (lf 97316511015049) (lf 15435874350) (lf 97316511015049) (lf 97316511015049)) (lf 12685090997) (lf 66526963769417) (lf 3449251)) (node (node (lf 119307280507017) (lf 138553498501216) (lf 119307280507017) (lf 119307280507017)) (lf 630857) (lf 778319) (lf 3195205)) (node (lf 123705863938193) (lf 120410416439435) (lf 59930565173323) (lf 3539307))) (node (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 120410953392339) (lf 70926621122617)) (node (node (lf 5570256915) (lf 16912449590) (lf 5570256915) (lf 5570256915)) (lf 66524279136309) (lf 123709622493337) (lf 3408159)) (node (lf 3959660571) (lf 98531217821732469624815622) (lf 15436898466) (lf 3490127)) (node (lf 434217) (lf 14027432077) (lf 62129722712141) (lf 3506547))) (node (node (node (lf 86321394720907) (lf 1335342) (lf 86321394720907) (lf 86321394720907)) (lf 16174686381) (lf 2007253) (lf 1121530463204868280)) (node (node (lf 117108257235091) (lf 16107044931) (lf 117108257235091) (lf 117108257235091)) (lf 32439015923739) (lf 14698569931) (lf 3359023)) (node (lf 10477894764999764770828) (lf 7047028807) (lf 127558852821158) (lf 3359067)) (node (lf 56628540137479) (lf 114363102478478) (lf 139104396091597) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257e41682791175 0xfaa2f8c5670be1 0x15c24b0c4110a62 0x15ca4b1c337067a) (w 0xd224b2c1cd03a6 0xe1c1ff4967871e 0x24c13449698806 0x1e8e40387a292d7)) (q (w 0x1c0a4b6c8070db9 0x25c63d3896f8fe2 0x25ce49b858b1279 0x29a4bac1710335) (w 0x108c1ff497780d6 0x25ee3f887ee92f3 0x13c24bec17111d1 0x13641a444f1871e))) (q (q (w 0x1bfe40386fe92ff 0x1e463f787f10f21 0x23b24c0c58b0cc9 0x1e324c1c92b02e2) (w 0x261e0cf898592da 0x262636388050d39 0x1e324c5c8070fd5 0x201c402498d900e)) (q (w 0x1a744c8c78d131f 0x1c9a4cac54d1327 0x1b043d44727900e 0x1faa4ccc577132f) (w 0x266e34e898f931e 0x16ea4c5c98b0e25 0xa4200499d8432 0x26861e98966933f)))) (q (q (q (w 0x201c3e549a38802 0xd224d3c805134b 0x1b9a4d4c4230852 0x26b60ce89ab8d8a) (w 0x1a724d7c1fb04cd 0x1b1440849b1901e 0x1b8a373c6e70d3a 0x100a4d9c7050fa2)) (q (w 0x48c25149b58696 0x26e60b8819c936f 0x249a4d1c9a30805 0x9a24ddc5330a72) (w 0xdac49549bd8466 0x10b420049bf922e 0xe1c1c784a29383 0xdd421083489387))) (q (q (w 0x26cc0ce49c5870e 0x6b4087819e938f 0xa8615b82a09393 0x26824e5c5f50c4d) (w 0x136c33e49cd88e6 0x27462fa85ce939f 0x155a4e9c4e702ad 0x10ac2ab49d589ca)) (q (w 0x1b1e36387f893af 0x1d724ecc7970f29 0x10dc2ab49db8fa2 0x1d7e3cb875e93bb) (w 0x1afc38b49df8e0e 0x1b7636386dc8d7f 0x3a4f0c9850a95 0x1dfa4f1c17702f2))))) (q (q (q (q (w 0x1b0c397477f900e 0x279e3fe872893cb 0x27943c349e98dbe 0x221c4f188e693cb) (w 0x225644a800e93c7 0x3a4f5c8ad001d 0x221c00749ed9132 0xd0435d8746910f)) (q (w 0x10941a449ef8de6 0x155c28f851b13e3 0x27d61b583fa93e7 0x1a724f8c50b13e1) (w 0x147c1a4480b9016 0x27cc4fbc4e509be 0x147c28d834893f3 0x25fe267897e93f7))) (q (q (w 0xb5a4fec6c10e09 0x107c1a449ff85b6 0x14fc29e89049403 0x1c4e40387129407) (w 0xb5c502c6c30e35 0x1fc43b94a078dca 0x123c504c6e10ee7 0x1dbe403876e9417)) (q (w 0x1afc3704a0d8fd6 0x1b9450282d8941f 0x3a40934a118532 0x220e441800e9427) (w 0x1c1450ac7d11019 0x285e13587058d3a 0xd22384c6c50e11 0xa6416c4a198a2a)))) (q (q (q (w 0x233c25888dc9437 0x1ff43fd4a1d91a6 0x288617a8156943f 0x19e2361c6c30dc9) (w 0x1fdc3754a2389b6 0x237a512c1e10e42 0x7ba513c8cd13f2 0x1cf41a048919122)) (q (w 0x22b645681ee9453 0x1aee0f086bb0de5 0x1bce35e87d90c75 0x279c38a4a2b8ee2) (w 0x28be16c8303145b 0x13e2518c2990605 0x1d5a519c6bd0f02 0x28de3c68a35900e))) (q (q (w 0x1e0251cc43713f5 0x28f63b88a3b8ffa 0x100251fca0f0331 0xbd44e94a4186c2) (w 0x2454215895a93a7 0x237c51c88da9487 0x291e4ed86e2948b 0x167c48e4a4987de)) (q (w 0x1a7c49e4a4b9242 0x1aa449e4a4d8d46 0x17fc3154a4f8d4a 0x234c35388dc94a3) (w 0x1c5e4b7871694a7 0x1a8442b496f84d6 0x62c0824a5590b6 0x29a162c2c50902)))))) (q (q (q (q (q (w 0x295e20083fb00da 0x29661fd83d50691 0x296252dca0b033d 0x14e448b4a59883e) (w 0x14e44984a5d8a7a 0x29862c5857494bf 0x3a531c53f1225 0x22340074a6590fe)) (q (w 0x14f42998918911b 0x29a6299893694cf 0x29ae299855b1271 0x253a44cc5331131) (w 0x67a536c9370d4e 0x18b2537c26b1366 0x118424f49c5938a 0x8643164a71899e))) (q (q (w 0xe442dc4a73842a 0x21ca53ac62b0c52 0x203a53bc8ed02be 0x1b96372880f8f2e) (w 0x256253cc6e7033d 0x293e527893b0d4e 0x29ee1c783950c59 0x15823e7c6c10f9d)) (q (w 0x231253ec0710baa 0x175253fc8b70962 0x1822540c24f04b2 0xd1c2244a8387ba) (w 0x201c3da4a85868a 0xc4c11983048f6b 0x1f6e3f887da950f 0x18a2403c8070fad)))) (q (q (q (w 0x19043464a898bb6 0x2a3635e87fb1517 0x2a3e46881fb1255 0x1f64548c7fd0e29) (w 0x1b1e36387d69527 0x10023ebc7eb0cd5 0x287c3f64a95880a 0xb4a3f6c6670d12)) (q (w 0x2a661368a978e2e 0x1ab254dc71704d9 0x43748a9d8fea 0x8b411a8a9f83c2) (w 0x2a863fe87d8846b 0x18e4551ca9305a9 0x2a9e315893a954b 0x9b2554c26f0c55))) (q (q (w 0x2fc0a64aab8466 0x2abe1cb804e955b 0x1ab635786ad0001 0x153a357c38706ed) (w 0x279c3d2454f8986 0x1f3650f87cc9563 0x18ea559c0310801 0xa641804ab58c82)) (q (w 0x2ade38086bd0e52 0x262e16b898b0cd5 0x1abe20186af07fd 0x1ca455cc7fd0e01) (w 0x2af614c82d49577 0x2afe47982331189 0xd22560c06b0479 0xa641834ac3884e))))) (q (q (q (q (w 0x1b163628730958b 0x157a398c1fb0aed 0x1c9c3fc455f83b6 0x1c62564c303158f) (w 0x2b2434646c18d82 0x2b2e1de84029593 0x18a431583910881 0x1ac03685d8959b)) (q (w 0x2b462c5866a959f 0x18e2569c5f50ba1 0x26943ab4ad58c7e 0x14cc29f89088eaf) (w 0x2b5e4dd83bd134b 0xb4a394c7291589 0x14cc4274a2d945a 0x2b6e29988d295b3))) (q (q (w 0x286256ec2990c79 0x22640074adf8a22 0x43c51f82d49133 0x48424e4a3f85ca) (w 0x1fd43744ae192fe 0x1f62571c1e10ed2 0x14cc45d47d99572 0x2b9e299893895cb)) (q (w 0x1ea23ddc7d10f75 0x8cc2e446c18d82 0x2bae3fe87b695d3 0x188c3024aed8e2a) (w 0x2bc6362830095df 0x1602579c5a10c4d 0x2ae43db4af583e2 0x2ae62ed86268f6f)))) (q (q (q (w 0x1c0435ec6bd0e51 0x2a5e0fd8a968e53 0x1cf43b4c7f50ed1 0x1d3e3fa874e95ef) (w 0x27c257cc6411229 0xef428349f18a12 0x2bf634d8ad095f7 0xd2257fc5dd0d1d)) (q (w 0x129424f83610996 0x1e9e3f887a69603 0xffa581c36b0805 0x142c1a44b0580d2) (w 0x2c2623d8348960f 0x127a585c36107f5 0x27342514b0d8712 0x18ac10f85b8939b))) (q (q (w 0x13441a44b0f8c4e 0xdb42524b118996 0x1c5e38b82669627 0xd2258ac4e30691) (w 0x2a443c04b178712 0x13fc588849c9523 0x11d41a44b1987aa 0x19f4161865a9637)) (q (w 0x14245834b1d8cea 0x2c8625b8668963f 0x1b062ba86c105ad 0x16da591c47508d1) (w 0x2c9633a86790446 0xfea500c4251401 0x20fc0074b278856 0x454e873c907f))))))) (q (q (q (q (q (q (w 0xec01b873d8682 0x4cc09a80fb01ee 0xa5c54f4a9d8362 0xc840c74b29851e) (w 0x11d424f4b2b8102 0x78e0f1800e965b 0xd22597c4370691 0xf6c2ab4b318722)) (q (w 0xd0c1a384ef1667 0x2cde2c48676966b 0xb624f7c9ef03c1 0x14d445c47178e2e) (w 0x1241a44b39916e 0xdce1c483728093 0x1f4a59dc41b0a99 0x25fc4db47d38f2e))) (q (q (w 0x2cf61de83fa936f 0x2cfe33a82230cf1 0x2082586cb0d0949 0x15225a0c8af0126) (w 0xf542834b43930a 0x14f4088819a968b 0x2d263fe86de968f 0x263e34e898f0cd1)) (q (w 0x264c2a44b4b8c82 0x2d3e51d8808969b 0x1a8c5a8c69d09ee 0x2a4416a4b538a5e) (w 0x2a4622a829909f2 0x2d561cf83a70e79 0x2d5e1c883870b09 0x127a5acc9e90609)))) (q (q (q (w 0x283c0cf4b5b89a6 0xf843034b5d85aa 0x2d86142862896bf 0x1425b1c5dd0b89) (w 0x18b25b2c027071a 0x2d040cf4b678b3e 0x1e065a4878096d3 0x2d260b884fb12ea)) (q (w 0x113622b844d0e79 0x137e27284df0691 0x2c525b5c5890c59 0x10c45974b1589ba) (w 0xe940b084fa965f 0x189c12b8b5e96db 0x180c1a44b6f8c5a 0x66a5b8ca7b0c52))) (q (q (w 0x117c1e24b7382be 0x69c41d4b758692 0x840284b77902e 0x1292028c0d501a2) (w 0xac52b4b7986d6 0x1c45824b7b8802 0x1a74372819c960b 0x18dc3cb87de8dcb)) (q (w 0x8840274b7d8f0e 0x1ae439c875496ff 0x173a5c0c001075a 0x1f4c3ca4b838bf6) (w 0x163420c86148f2b 0xb5450287768fa7 0x2e1650782d4940b 0x28240cf4b878336))))) (q (q (q (q (w 0x282c0cd4b89891a 0x2e2e205854c9417 0x21025c6c1a910c1 0x203c3bb4b8f835a) (w 0x2e46247880f8d3a 0x20225c9c8090d39 0x1a743fdc7fb0ffa 0xd025cac6891013)) (q (w 0xf40a647478e8e 0x1a7450a87a8972f 0x230c2c585710f53 0x2e660e389f8942b) (w 0x15125cdc61f0ce9 0x1dda402c805131a 0x1fec34747778f2e 0x4745c847fb8d3a))) (q (q (w 0x2e463628810931b 0x1c725cec69d060e 0xb54408871d8e76 0xc424f473b8d3a) (w 0xb41fd4b9f8936 0xb6c3334ba187fe 0x2e9618983029747 0x2e9e30a87950a89)) (q (w 0x1e0a5d4c42b1741 0xb623f7c7ef0fe2 0xdd424d4bab8e3a 0x129c24d4bad973e) (w 0xfec5d08376975f 0x2ece4c2819c9763 0x26025dac4d31649 0x6bc40f499b9336)))) (q (q (q (w 0x2ee608e819a976f 0x15c24d3c9a70d39 0x85c33e4bbb8b16 0xd025dec5a70afe) (w 0x1f3434447418e82 0x26742c347cd8c2a 0x167c33a499d8afa 0xb940e38840977f)) (q (w 0x4845c74bc1915e 0x175243fc87f001e 0x2f161148bc3873a 0x2ec25e3c171060d) (w 0x4444204bc98766 0x2f360b884fa9797 0x1a723a2c7450681 0x8342ce4bcf8a72))) (q (q (w 0x21025e8c5710aee 0x129c261849f0242 0x2016402869c97a7 0xd025eac1711161) (w 0xa2440f4af795ee 0x1e1a5ecc1af17af 0x2e4434e47878f2e 0x2f6e08e82d49723)) (q (w 0x22fa5eec99b1185 0x2f7445f4a15942a 0x2f7e0b388b097bb 0x17442e780730789) (w 0x2e465c8830297c3 0x173a5f1c11d115d 0x2f9e2ac8be5873a 0x26465e789910a95)))))) (q (q (q (q (q (w 0x2d3e34e8b4f09f1 0xfaa5e7c47b0aad 0xdac24d4be986a6 0x2fb62cf862697d7) (w 0xfba5f7c0950339 0x1f44251875d0696 0x1a7453c880d020e 0x29240ce475d812a)) (q (w 0x2f7c4304a49812a 0x7641524bf189f2 0x8160ea8204854b 0x1582103c1d5040d) (w 0x75c11e456183b6 0xa9e0ec82a6847b 0xa82151c1d90545 0x73c11c42a183b2))) (q (q (w 0x260635289808473 0xd7a2ccc5650b31 0xce41d7435f866e 0xeb619c83ac875f) (w 0x8ea1d5c3390755 0x15942cd423b839e 0x16762b2859c8b37 0xa7a327c5690c9d)) (q (w 0x734100429f83a2 0x17ce2b385f28403 0x11722f7c5670bdd 0x73c11b445d8676) (w 0x80e0e68202846f 0xd6a1aec33706b9 0x74c2ae435b866e 0x272629989c88abb)))) (q (q (q (w 0x274a538c12114e1 0x14e44ba49d3838e 0x2fce29784fa92eb 0x2b0259dc6a91675) (w 0xce45c04ac183ae 0x29f60ed8a7c9703 0x2d5211ac1cf0469 0x14bc5a64b558672)) (q (w 0x113619d844c97eb 0x29225d3c6a9174d 0xd0c52c4a498a7e 0x2646299899094b3) (w 0x235bc6b70001 0x1ac400046b98d72 0x1ace35980008d63 0x7a000c6b50001))) (q (q (w 0x1b2c030401f8d92 0x38e36880e280c3 0x78235ac6e903c1 0x1bb40f046c98dd6) (w 0x1b4637781e08d97 0xad20f0c6f103c1 0x1cfc1a042b58e22 0xd063a183408dd3)) (q (w 0x1a72375c8110d39 0x204c355469d901a 0x1aae40a86aa8ddb 0x1b5236cc7fd0db1) (w 0x1fc400f46d58fe2 0x38e3f880e2803f 0x1b3a15ac7f10569 0x1f4403046cf8fa2))))) (q (q (q (q (w 0x1b6e3cb86da80c3 0x1d22377c7f50f35 0x1fd437c46f18fea 0x1ac63fb86b08df3) (w 0x1ba2364c7f70d91 0x1fa43ce46e98fee 0x1cfe3f487ae8e23 0x1aca3a1c7e90fc5)) (q (w 0x1fa436546b38fd2 0x1d063f487408d97 0x1b42000c7c90001 0x1f241a046d18f92) (w 0x1d263c587528683 0x1ada3a9c78b0ed5 0x1e2c3a246b78f16 0x1bf639c86fc8e8b))) (q (q (w 0x3a35cc7390d71 0x79c00741d583aa 0x76e0ed800e83cf 0x3a0e5c1cb001d) (w 0x76400741d783ae 0x7960f2800e83b3 0x3a39cc889001d 0x2274007476b9136)) (q (w 0x1e5e452800e8f17 0x3a3cdc85f001d 0x2284007479d9152 0x3e40e800e8f5f) (w 0x7ba003c00703dd 0x340f7400b8016 0x158c19e855c801b 0x15761ee8aee83df)))) (q (q (q (w 0x2d223e4c53d1771 0x1bc53e47d18a72 0x1fa63518bf48fc7 0x2a423f8c53d1319) (w 0x1a8c4c847f58a6a 0x12d425587448fef 0x1ff61a583fa896b 0x1d62406c3a517d1)) (q (w 0x203445a48119476 0x18b2406c4050856 0x181c12b81e90b72 0x2e9240acb0f1027) (w 0x1c0ec481d82ce 0xf8431541d98016 0x19a4506848c90bf 0x226e1d88bb09113))) (q (q (w 0x67244ec1610f91 0x22961f888a1948e 0xfec454c06d078d 0x2fac45a498d8802) (w 0x18b412b86069323 0x1eec34e4a0d8c4e 0x29f646088c316c6 0x67c08d81170d71)) (q (w 0x119607684649523 0x1db2226c3550899 0x1c5324aef8d72 0x16125a4c00b001a) (w 0xfb25b1c58903e2 0xb944c748a19142 0x25420a88a0974b 0x2ee60b08b469143)))))))) (q (q (q (q (q (q (q (w 0x71c0e0884110c2 0x17743fd4be98346 0x22823fdc8c11186 0x167c5b74bf58356) (w 0x2fe62ee88c297ef 0x2fee22a8bdf169d 0x2ff64d886c30335 0x41c40f8bdf034e)) (q (w 0x22dc5d68b01085a 0x218423a847b17f6 0xd2428488b90a3a 0xd2428488b90a72) (w 0x30060d38a4897ff 0x13ec601c45b16a9 0x13da602c53709f2 0x14dc22a880d1022))) (q (q (w 0x203621588b5074a 0x1a32603c34b07d5 0x1fbc4c04c099012 0x1fbe22a84b709f2) (w 0x2eb4580810717f9 0x21040b087ef116e 0x218423a847b038e 0x190428488b90a3a)) (q (w 0x22fc1a4851b118e 0x11ec2ab81a31186 0x176c34447ef8692 0x22e429c87ee9303) (w 0x12323f7c3490a12 0x12dc08884f9147a 0x1b743444c0b88aa 0x41c58785db0336)))) (q (q (q (w 0x302c45b8bad1602 0x11d40e3884102c2 0x21842ab81a30c82 0x22e428d88c70a3a) (w 0x11ec46287ef0a12 0x13e236ecbff0692 0x14e436e47ef97be 0x1b761a485091172)) (q (w 0x22c418987f90d19 0x2c0643088c71312 0x231c46286410a3a 0x26425ffc3490a36) (w 0x264645c8b390a6e 0x2fa2444c1131111 0x115427c87891356 0x26445ff4b3997be))) (q (q (w 0x142423a847b0dba 0x2fec43046dd8692 0x2e4c3198a329323 0x2f7c457873b1602) (w 0x264445b849f020e 0x11ec33c82db10c2 0x147423f84750a36 0x1b741a485091172)) (q (w 0x22dc40688c08dbb 0x2d22406cbad17c2 0x13e24c8c2ed05e6 0x21040b08b470f02) (w 0x1b72519c1a3038e 0xd2428488b90a72 0x207431984f88dbb 0x279c51d8b018d1a))))) (q (q (q (q (w 0xc4c4c48b930ff2 0x18cc3464b4782ce 0x2ffe2ed87cc97d3 0x11540e08a3310c1) (w 0x302e2ed85ce9467 0x22c40878299170d 0x71c42088af1782 0x18225c3cbdf0346)) (q (w 0x173c2ec8bc184a6 0x126c5f583f30abe 0x303e08384a2981b 0x2d52444c2e51111) (w 0x18da1a6c355069a 0x1ec2608c5590c7e 0x5843724c138e8a 0x7045c388608dcb))) (q (q (w 0x17143dd8774970f 0xe941a9855b0916 0x1b45324c1588aa 0x444407848c982f) (w 0x306614c88ae901f 0x1b9c5f74c1b9162 0x19045d288ae983b 0x4440d28bfc974b)) (q (w 0x308629c88b8983f 0x2b86570812314c9 0x308e2f585e913dd 0x22c2612c5dd0c29) (w 0x1d341ae4c27968e 0xcc433c4c298d72 0x127a616c4771857 0x27a440e4c2f8896)))) (q (q (q (w 0x58408782990336 0x2c060b38b009863 0x13da619c16109f1 0xb42524b7d96fa) (w 0x30de2c48626986b 0x1b742908c2710c1 0x231c28f86dc984f 0xd7a613c8b9184e)) (q (w 0x9142f94c398e96 0x2d4261dc5cb0b8a 0xf9c2a24b51874a 0x28ec4ec848b09ee) (w 0x202c5c989b10ee6 0x30fe00b835e987b 0x310620883ed12c2 0x2012621c09f0e79))) (q (q (w 0x84c2cc4c458822 0x18c44c786650b33 0x30ec405897b0ab6 0x1ba43a087ad0f86) (w 0x2bac1d28b5108a2 0xa243154c3b9726 0x30f622a8c3c988f 0x312600b86b90e99)) (q (w 0xfb4620845b00b6 0x2d442e484fb12c2 0x2e4c5758a3b074a 0x312e20889b10ebe) (w 0x310422d80551891 0x13dc27d896107da 0x6c0d04c418822 0x13d45aa809f07de)))))) (q (q (q (q (q (w 0x1e7c0f7863708b6 0x312c620839f0e8a 0x22f430a86610b16 0x12c425f887d1166) (w 0x1f6c37589ab0972 0x1d7c5c98a3b1016 0x10444c487cb1362 0x149429383489893)) (q (w 0x31360d488611897 0x27642088c4f8a96 0x2f5427d4c519362 0x314e2fa88c1074a) (w 0x10142098bd70c55 0x313462ac54b17af 0x22d462888c318a6 0x26c44ec8b931476))) (q (q (w 0x31462938be0989b 0x152a626cc4d1171 0x276427d83ed0326 0x2e4c4d88a3b0ebe) (w 0x27646274c53874a 0x8940aa4c4f9362 0x231c62688ba98af 0x1f1e35d87c6989b)) (q (w 0x151262cc4a71009 0x316e4d889d917ae 0x30ea62ec2811691 0x30ee2a2840b080e) (w 0x2e5262fca1f0d11 0x318e2ed8c618c82 0x165c30e820f0ccd 0x199c2c581ee98cb)))) (q (q (q (w 0x78415582af0c72 0x17a43a2879f18ca 0x12e4344868d0bd6 0x25ec50f87cf097e) (w 0x2e4c34e8c450fb6 0x319e20886411016 0x319c634c5dd0d11 0x31ae5c98a1f0c82)) (q (w 0x13cc2a083e51899 0x22cc43e88c518d6 0x112c24d4c6d917a 0x7bc1b3863718df) (w 0x18742c58661117e 0x1f0c3cf85f10492 0x22cc45e87410e8a 0x31ba638c4a706f2))) (q (q (w 0x31ce4b084f70696 0x129c2088c71073e 0x314c4628a7f0972 0x202c3ed87870ebe) (w 0x22f4459887d18d6 0x312420889b118da 0x231434e87cf188a 0x31ae5f1848c9893)) (q (w 0x128c24d80ed08d1 0x157c638c36718db 0x17d41a1834517c2 0x129c2a088c7189a) (w 0x16245d14c4d94fe 0xc245ec8629066a 0x1904344868d0bb6 0x287c405897b189a))))) (q (q (q (q (w 0x31525d1c8c51726 0x92c2f74c4d8bea 0x19042f7c6890d1a 0x1d043e18c4d118e) (w 0x22f45d1854b080e 0x287c46183e51166 0x231425c84bf1726 0x4c6024ba39182)) (q (w 0x21840b08bfd033a 0x152c209881f036e 0x301643e88bd0346 0x31361b385a10af9) (w 0x5bc1f8809f0d71 0x21f4459849b0696 0x1e1c1d284fb0ebe 0x2d4422d844b1362))) (q (q (w 0x2e8c62984070e8e 0x12e42618841180a 0x22f42538a7f097e 0x1b0c62484f31166) (w 0x23144d889d90f0e 0x231c2fa8c5a9747 0x1a242c48ab8980b 0x25ec60286410cca)) (q (w 0x10145c98a1f1016 0x2ae64d889d90a8a 0xabc10985e503c1 0x1d1433286890d1a) (w 0x30ec22886411696 0x101c55c88c116a2 0x287c5d185450816 0x202c5c989d912f6)))) (q (q (q (w 0x21f445988bd1362 0x179662488c3118a 0x18e255cc34518e1 0x127a5d1c2990ab2) (w 0xbc1024c05820e 0x31260f786389877 0x314e1c583870c4d 0x315631583910c51)) (q (w 0x30fe1f68c3f07d5 0xfc262dc2890c59 0x31c61aa848f0026 0x1ae263acbe3091d) (w 0xfbc1f580590026 0x19942cc866898ef 0x18dc070845c8b33 0x1e7c0f74c798c72))) (q (q (w 0x17dc1db85ce98f7 0x31fe18e800a98fb 0x10142098c5b103d 0xfac02c83ae9903) (w 0x48c5c74c8387de 0x118c532487f90fe 0x3216083819a971f 0x1f0a643c34b0945)) (q (w 0xa2419a473f8e7e 0x1a3416d83091913 0x2e32645cb4b0c82 0x322c646c8c70a32) (w 0x68c2a28413103e 0x26c45a68a1f13b2 0x179445c88c51726 0x316a645cc451186))))))) (q (q (q (q (q (q (w 0x2b7a647c6650b12 0x306c31e4c91989a 0x32561b3849a9927 0xc4c564c2991591) (w 0x5640bc88611162 0x29941e188af0a0e 0x19042538bd3173e 0x17bc3638c78992f)) (q (w 0x1e7c3e2876903de 0x2eda2f7c7451452 0x27641cd854b0876 0x18dc10287df0096) (w 0x16842ac89b70b0a 0x101c1a48c4d06ce 0x112c22f85ef0792 0x22cc45e85bd192e))) (q (q (w 0x12e425884bf094e 0x182c26188411172 0x30fa2f7c56b0c82 0x1da463c85bf17ae) (w 0x178c3748a290e96 0x287c3af86890bb6 0x202c5c989b10fb6 0x22f42b585ef1182)) (q (w 0x12e425884bf1166 0x13fc64b45ef8c82 0x190434485db0b9e 0x178c57b8c788ed3) (w 0x1a243b488c10ab6 0x202c5c987db143e 0x19042f788bf0abe 0x12fc45c88b3117a)))) (q (q (q (w 0x179453f84b90962 0x8122f7c8c51916 0x26dc2c28769842a 0x14541b385a118aa) (w 0x127257bc5f515be 0x13fc56f8c5315c2 0x157c2e783b70786 0x2bba570c5f515ee)) (q (w 0x18dc31c8c7901c2 0x15dc029866103fe 0xd2c53288af0ae2 0x22cc5e9849b173e) (w 0x12e425884a710fa 0xe842f385c481c3 0x1ae435687470d6a 0x299414d81f700a6))) (q (q (w 0xd5c2518123115e 0x19142b885730696 0x118c31b863d0cc2 0x22cc45e80e10896) (w 0x12e425f84a710fa 0x156c26188411172 0x2bac64881f7917e 0x202c5c987a70fb6)) (q (w 0x129c57088c10ac2 0x322c261884114fe 0x231c2f288b9118a 0xd9c56f41ff8bde) (w 0x32322f7c49b0bcf 0x22cc45e85bd18ce 0x23142f288b910fa 0x10444d889d90a96))))) (q (q (q (q (w 0x31a2570c1ff1186 0x198c31d4aef8c82 0x41c60d88af0e76 0x17bc22585e70946) (w 0x179445c8a7f094e 0x231c40587db1916 0x287c57088c115de 0x23140ff88c31726)) (q (w 0x29fc57088c103ee 0x1e9c4628c8b0bca 0x2e4c575880b0fb6 0x161c1c5857e83ef) (w 0x179661b857083ff 0x128a2f7c09b0e79 0x27840cd4ae186e2 0xe3c1ca89ca93c3))) (q (q (w 0x48c0908a6495ef 0x21841898c0897af 0x22ec46286410a1e 0x1a3261fc8c703ee) (w 0x287c31d84f905f6 0x202c5c987db1476 0x22dc61f88b908aa 0x22c446288c70c82)) (q (w 0x313608d8b54987f 0x3132629c3530915 0x13e424884f702d6 0x319e5d28840989b) (w 0x231c2ab84a709ca 0x210425b8ba498d3 0x2e964638c69038e 0x1024634c5e90c29)))) (q (q (q (w 0x322e1c38c6c8813 0x16845064c8d868a 0x41c6174c918686 0x3266225863a992f) (w 0x22ec36e850b184d 0xc4c4584c2783ee 0x22ec28788611937 0x2e4c50f868d03ee)) (q (w 0x327646388c50c82 0x70464fcc8d0aad 0xd142688c9d0a56 0x22ec61f8c270686) (w 0x2bdc4ee4c2783ee 0x1fbe51d87ee987f 0x2fec45b84d1193d 0x148c28688611172))) (q (q (w 0x7dc45d8c2713f6 0x2f842d0855e993b 0x2d5264fc5f51396 0x66c228845b021a) (w 0x21040b084f909f6 0x68c43e88bd038a 0x14345c388b89943 0x7dc45d8c27193a)) (q (w 0x2f2c24641f7918a 0x23025c3c4a709ca 0x3940824bcb993e 0x13e2613c15502ae) (w 0x144c1a44c9d992e 0x169458e4c9f8a2e 0x21842898c9f1947 0x17641f08bc0994b)))))) (q (q (q (q (q (w 0x18fc33b4bc18b9e 0x32a64c9854a994f 0x812655cc130b35 0xce2bf857d0066) (w 0x10142088bf71185 0x19f417a884097ef 0x31142a584a70366 0x10440fb89b113b2)) (q (w 0xd9c26b84a2995b 0x32c62538678995f 0xa243174cb385b6 0x207c2d586750d22) (w 0x104420984a71186 0x7dc2a58b4d080a 0xca65ac9b113b2 0x31742204cb7977a))) (q (q (w 0x317631486270436 0x32e622c81170921 0x22dc1a98be30921 0x173a65dc44b117e) (w 0x16ac1a44cbd8bee 0x17ba660cb1d197f 0xfc4227840b080e 0x31c465c848b07d6)) (q (w 0x13341a445ef86a6 0x1bc11e4c7189ae 0x33162d2857c9987 0x331e27484e10691) (w 0xfc4254809b1885 0x102c1a98cb90bde 0x167c64045ef880e 0x11fc58e4c4383ee)))) (q (q (q (w 0x33262cf8bbf1903 0x18fc665c9910ced 0x33362ed85f90d12 0x259e23d83db12cd) (w 0x287c4b38ccd0c4d 0x332425385450f1e 0x7dc463859f1886 0x141c2fc8cc29887)) (q (w 0x17bc1ce85cf0bb2 0x22cc45e88b71976 0x32ee2af88bf10fa 0xd14661c5ab1639) (w 0x333458d8bac999b 0x157c63e83e51976 0x276c405877303ee 0x55a65dcc430d3a))) (q (q (w 0xbd419a8ccf8316 0x207c4208c9f008e 0x6bc0d68bd910c2 0x32ec2a581a30352) (w 0x32ee4d889d903ee 0x15241a48bd914f5 0x276465d84a708f6 0x310c2af8c7d1362)) (q (w 0x32960d48ca49887 0x55c080865b0cf1 0x144c64f804705ea 0x6b4430881f1082) (w 0x152c0d181a9035e 0x31144d884a713b2 0x7dc62188c30822 0x19d2621c8b91176))))) (q (q (q (q (w 0xbd433e4cbb9822 0x21840d48cb499a3 0x310c65acadf0a32 0x32da621c8bb1172) (w 0x16246684cd38b3e 0x6b430a884119ab 0x335e4c48ca90f96 0x32aa5c7cb8f0935)) (q (w 0x186c1c28cab8422 0x26c35643858c2a 0x336653c8bfd01ba 0x8dc32482930c71) (w 0x21f445e86fd0d76 0x1d1c3238688846f 0x186c120858f046e 0xe843e985c70c2a))) (q (q (w 0x29f420885dd0752 0x156c45988bd1186 0x1f6c4c487f90f96 0x23045c98aeb1016) (w 0x1d7c2f783ea846f 0x8122f7c3530eee 0x1adc37b46fd842e 0xea410680190402)) (q (w 0x15dc65c87f1091e 0x22f41a985ef0ae2 0x1ddc2ad887d1166 0x230c2ee8cd68403) (w 0x15840fb8bf719a6 0x2f42106c8c71182 0x12bc25487450f62 0xd4c2f782010742)))) (q (q (q (w 0x156c43e88b3117a 0x128c0838cd88403 0x15c4514834b06ae 0x191c2c483c90816) (w 0x18f458e83490a96 0x112c23a81a90c6e 0x333464f8bad10c2 0x1e9c3ed8201116e)) (q (w 0x26c4405860b0f1a 0x22fc2ad82371312 0x21f445988bd041a 0x23040fb865d07ca) (w 0x2fdc402420d918e 0x22da11bc4a703ee 0x6b4100884109b6 0x202c5a68c450f4e))) (q (q (w 0x129c11b88bf1362 0x23040fb865d041a 0x22ec45c8c43196a 0x16ac30a88c28403) (w 0x23c067420d8b12 0xd141c88b1c819f 0x10540e4881e846f 0x27c35c87548743)) (q (w 0x32e41f78c830136 0x2dcc45843a986a6 0xea445b84a3020e 0x230c0d184090742) (w 0x33342ab85890716 0x21f44598237163a 0x1f2c2878861118e 0x1ddc3af86c31312))))))))) (q (q (q (q (q (q (q (q (w 0x1b7465188bf1362 0x80445c85090a16 0x2c721d4c5bd03ee 0x177410644098b12) (w 0x33342ab88c30742 0x231c4608237163a 0x142c36e89890f96 0x7dc10088b90a12)) (q (w 0x157c2eb420d8752 0x202c3ed86368743 0x804286820c8753 0x112c5a2420d9172) (w 0x1ec62858b148bdf 0x8040fb820d1172 0x8362c4857c8403 0x13e41aa816b16a9))) (q (q (w 0x2d4c3bb8787189a 0x115443e88bd1362 0x231c61e84a9095e 0x31723e9c8bb0402) (w 0x18fc32a83471302 0x167c5df8b1d0cfa 0x2f9c31c4981918e 0x5c414c863f17e6)) (q (w 0x22bc17a88b10cf2 0x335c0d685db1082 0x260446184110a96 0x1fe43c683e51572) (w 0x1f6c4d887871312 0x22ec3e988b71016 0x26060fb820109e6 0x2eb42258bd509f1)))) (q (q (q (w 0x1e1c0fb83e5199a 0x302a5f3c2011362 0x16245f98615073a 0xbd4458867d02e2) (w 0x10442a581ad1082 0x26042af8be71186 0x26c43c687cb0f0e 0x22ec3e988b71312)) (q (w 0x66a3e9c1f70402 0x31dc2484981993a 0x2d5446183550822 0x18f431f80dd177e) (w 0x21f42b581ef0c6e 0x1d143cf874708aa 0x2f9e45988bd073e 0x196a5fbc5890ae9))) (q (q (w 0x2ef45a44c43858e 0x2df41268bc2989b 0x194c10d85591692 0x18a433e8cb70c7e) (w 0x11542fa859f177e 0x12bc2548be696fb 0x1f6c61e84f909ee 0x202c3af87770f0e)) (q (w 0x8040fb84551362 0x2d225e1c8bb0b7a 0x19f4329821b04fe 0x17d42cf8bbf0c52) (w 0x264433e421b83ee 0x13cc55c8c4e97cf 0x10441008bc3116e 0x22ec3e9821b1186))))) (q (q (q (q (w 0x2f0e179867c8437 0x2d2263bc04502a9 0xf545f04c838ca6 0x2f9a64ec5f50b9e) (w 0x176c2fe86150b12 0x7dc2d88c4e996b 0x194c5a48be70822 0xd0c5f04c4f83ee)) (q (w 0x218265cc55f0b6e 0x7a465c8cad18a2 0x230c2088cb5189e 0xf94279855f193a) (w 0x86c10089890f96 0x313e0fb88bb0fa6 0x313c33a8b3f1971 0x32744618411196a))) (q (q (w 0x86c2af89890f96 0x7dc1f288bb0fa6 0x13da10dc20109e6 0x157c4d8878717ca) (w 0xd1c2fb8b1d0b3e 0x7dc10d8ccd0dba 0x1b723e9c20108aa 0x324a5f2c345068e)) (q (w 0x13dc1ce85cf0ab2 0x328c36e83e108aa 0x26c440587db0f0e 0x80410d81f717ca) (w 0x191c2068b54989f 0x6460586890c2a 0xd4c248857501ae 0xe7462788bf0abe)))) (q (q (q (w 0x1e1c3d384f909ee 0x202c3e587f90eee 0x230c2c489891362 0x21f445e87d3163a) (w 0x231c10d8be503ee 0x173a206c20108aa 0x17dc1ea87d38abe 0xe2c36e859f1817)) (q (w 0xf542bc85ce989f 0x31b41c586dd07c2 0x2f9458e820109e6 0x86c0fb840d116e) (w 0x16dc0f5865a98a3 0x313c6288bb51927 0x22dc58e8c6d0716 0x7dc10084f3081a))) (q (q (w 0x2fc2206c21b17ca 0x26c43c384550a46 0x2fc6206821b0402 0x31b4206838b13f5) (w 0x86c5f2820109e6 0x272a627cbf1116e 0x10543ae4c51965e 0x68c4308ca1103e)) (q (w 0xde464685570a46 0x26c4361878713f6 0x2fc445b820109e6 0x10346278c511186) (w 0x1f3210dc21b17ca 0x29f420885dd0c62 0x8045a883a51186 0x178c39e440d9182)))))) (q (q (q (q (q (w 0x17141ab834f00b6 0x22fc2ad85710b96 0x2bac5f9840d0b3e 0x114422d87870f4e) (w 0x2d444d8880b1726 0x7dc43e88b3117a 0x162410088c1074a 0x177462e88c2869f)) (q (w 0x18fc32a86890bb6 0x19d433e8345068e 0xf944c487f9163a 0x231c1a788c103ee) (w 0x31021a7c21b1176 0x2d44622845506fa 0x15ac2cf88c312c2 0xe940fb887d1166))) (q (q (w 0x26c43c3875f1176 0x1036100821b1182 0xd4c45b8c6f16a1 0x22fc2ad85710696) (w 0x230440587a7081a 0x10362c482010436 0x32aa2f1c6011899 0x258430d861506fe)) (q (w 0x176c2f188c30822 0x15ac32e88b3117a 0x15f42028c068bc7 0x306431c475d8c4e) (w 0x1f3645886750c7e 0x178c639875d1185 0x22dc55c83490792 0x1d7c3c3845508a2)))) (q (q (q (w 0x26244d88b510f96 0x23041d2856109e6 0x194445d82010436 0x7dc20686750ca6) (w 0xbfc458434f869e 0x172c33a863f0c72 0x1e1c3ed8aeb09f6 0x156c4d8880b1726)) (q (w 0x7dc206834f117e 0x80410d88c1074a 0x2d443188688869f 0xe944c48a7d0ff2) (w 0x230446185dd0402 0x7dc58e859f0436 0x1036463834f17ca 0xd2c1a98c6d116d))) (q (q (w 0x17142ed85e50bc7 0x29f43d38aeb165e 0x22fc2ad880b1726 0xe9427988c7081a) (w 0x2f94100821b1182 0xd3c4fd840d869e 0x158465b81f70b4a 0x17ca2f2c1f70436)) (q (w 0x183c1228bd10e7e 0x17142e58383079e 0x1e9c57583eb0ae2 0x26c44058b930ebe) (w 0x179445f855b0bc6 0xd3c5f2840d0d02 0x22f410d88c1074a 0x80427981f70cba))))) (q (q (q (q (w 0xd3e2288c028437 0x6d440f843518b5 0x31c426d88410fd2 0x30f446188b70b3e) (w 0x86c25381f7188a 0x311446141b58402 0x7dc10d84a70b3e 0x10362538c44879f)) (q (w 0x259c4e545e58436 0xf3c10d85e51186 0x18b20dac1b5118e 0x25841f588c3080a) (w 0x15fc019834b042a 0x15844d8875f0afa 0x23021e7c3cf036a 0x8041e783a5036a))) (q (q (w 0x17dc62341b59176 0xfae0d68548879f 0x22ec25384db1082 0x314a2f2c9890f1a) (w 0xfac45d463188aa 0x136c42089890f1a 0x26c43bb8631116e 0x80425381b5117e)) (q (w 0x203a0dac21b03ee 0x11542738841094e 0x7dc0da84d3116e 0x18aa0dac2010436) (w 0x15242a28bd9080a 0x8063ca854a83ef 0x86e15f83231691 0xd22318c10f0335)))) (q (q (q (w 0x214065473f87b6 0x203e30086988ebb 0x1ff210dc9910436 0x2d4c24587fd873a) (w 0xc4c580496188aa 0x2fc60d68b4c9603 0x300e25384db1082 0xfec2cf85791781)) (q (w 0x1fa2603c3bd1762 0x10144b04c19835a 0x26c43c687770a8a 0x2e324b0c8b71312) (w 0x17dc1a44c3d8a2e 0x141c0ac819c9883 0x26ac3b7848b0896 0x23c2a487990f1a))) (q (q (w 0x138461e8348988f 0xe2462381ad1082 0x22d41fd83ff0696 0x30f645b84a7036a) (w 0x2102626c36b0af9 0x258425384db1832 0x258625381b5116a 0x30f442083b1198d)) (q (w 0x2d340da88b5035a 0x26243c68545080a 0x231c4b088b91806 0x2ec24b0c8bb094e) (w 0x1ff2601c3fb0712 0x151424584f7080a 0x26c43c687770f0e 0x11540da88b51312))))))) (q (q (q (q (q (q (w 0x179460cc8b70ffb 0x2b7a2f2c4a71176 0x129c5f84c3d89d2 0x179445c8c3d1082) (w 0xd722f2c9611176 0x1ae45c0874d067e 0x13e400d805d01ae 0x1dfc246848b09ee)) (q (w 0xcfe2a2878d0ede 0xd761ff808f1371 0xe744b0c17117e5 0x1e344d5877f06ba) (w 0x6d445a85490f32 0x2fc6129823c86bb 0x157c2ec85cf00d6 0x30ba61ec3ff13ea))) (q (q (w 0xe741e08b5310fe 0x156c2b84c2f987a 0x31461a588bf189f 0x126a629c3fb13ea) (w 0x31462258beb18a2 0x3176629839d16a6 0x26021aec35d1161 0x23046178bd597aa)) (q (w 0x16240da88b518ba 0x1e9c4d887870d86 0x195433c4c5d9016 0x9fc4c88b4918df) (w 0xdb44cf84a298e7 0x317662e88c6933f 0x2d4c39d86350ae1 0x1fdc1ce88af0c1e)))) (q (q (q (w 0x177446085cf185e 0x19f416d86271186 0x22d45f5855f117e 0x41c24d834b036a) (w 0x1e9c58e8477093e 0x1fe434485db1016 0x317433a863f1312 0x19445924635918e)) (q (w 0x17ec2fa8349185f 0x27d41b0855f0b9e 0x14941a44c5d87f6 0x2f7c24d886106c2) (w 0xecc27b84fb0896 0x13da5efcc5d073a 0x3146629839d18a2 0x22fc2ad8c1b0c71))) (q (q (w 0x162433a8c4d0c7e 0x2f7c460856118a2 0x1e1c31a81b5116a 0x202c3ed87a71362) (w 0x2f7e1a28c2e8c6b 0x2f5c1ce80a30805 0x31b42518a8516a6 0x2fac1b5859f0896)) (q (w 0xd22542c4f31176 0x30345928b5388ee 0x6bc40f842f0846 0x1e342a581b5116a) (w 0x3342606c4051312 0x21046468c0d150a 0x26243c6854b035a 0x17942798635080a))))) (q (q (q (q (w 0x231c0da88b51176 0x1bc43bd84c8981b 0xdf4636835b08da 0x15cc2b8801d0696) (w 0x2a1445f855b0993 0x13cc32e88b50b12 0x303446088410906 0x33442a2880b0f4e)) (q (w 0x152c0d68841118e 0x262431a84050f1a 0x1dee45d85e5036a 0xdac542c47518d9) (w 0xfcc5c14c0d97d6 0x2e0e6468c6d0692 0x2f7c33c8b3f0435 0x30342af8b830ca2))) (q (q (w 0x128c61d85868437 0x2e0e1b58c4d0b4e 0x156c66a84830991 0x23042b08b83117e) (w 0x6b4420865d0436 0x15142a5877b116a 0x2624405878d0f4e 0x6d42798635080a)) (q (w 0x299210dc8bb0bca 0x25da264c0a50146 0xe7420185d30052 0x126c251844b09ee) (w 0x18d41f985ce8c6b 0x152c3c6877f0c6b 0x1dee20281b5116a 0x1dec3c785db18bd)))) (q (q (q (w 0xeb23bdc4050a96 0x124260dca290e9e 0x30be1fd834b0322 0x18fc61dc2f50cf1) (w 0x231c62fc68918bb 0x173c2c48cba9943 0x1f4a655ccb50c2a 0x32ac4618b7d0bea)) (q (w 0x306c1e683cb1942 0x115445988bd0b7a 0x2a425bec05d073a 0x22cc1ff8c2f011e) (w 0x30be0da88b510fa 0x16242cf8c251185 0xd642b84c25996e 0x37433a86ad0b12))) (q (q (w 0x156c31b863d0c7e 0x18f4156864e81bb 0x19441a44ca18c6e 0x230c2108bbf084e) (w 0x231c65085bf070a 0x101406e88bf184a 0x1d1c1a087e5185e 0x23042b083a31452)) (q (w 0x21f445988bd16fa 0x12bc32e81b5116a 0x26243fc87cb0952 0x1f6c3d387770d86) (w 0x1ff425988411016 0x13dc27c805d073a 0x37622a89b10f0e 0xfaa1c2cc5d0c6d)))))) (q (q (q (q (q (w 0x17f434c43a38966 0x86c06e88b687d7 0x152a06ec5e51176 0x132440f81af130e) (w 0xfec2018405011e 0x41c0da88b5077a 0x86c2b08b828437 0x2fac1b584630946)) (q (w 0x13260da88b5116e 0x301c3f2cc810ce9 0xef41fd836315be 0x141c0ac87c8930f) (w 0x23c4da4b7d877a 0x112c08e819f0922 0x22d41de88af16fa 0x1dbc3cc89ab036a))) (q (q (w 0x22ec2648ca50f1a 0x26d62f280dd1172 0x100c33e802b0df9 0x1bf61b18b570b4a) (w 0x2b7c4da8ca50a95 0xef44c384050dfa 0x132424181b5116a 0x22ec2f280dd1172)) (q (w 0x230c2ee8c5e8dfb 0x261e4208cb70b3e 0x23044c487f90966 0x2d340d68986936b) (w 0x23044c487f9136a 0x32dc2d28ade930f 0x261c46349b58ac2 0x132437e8561136a)))) (q (q (q (w 0x37445c85e51176 0x1bf656083fe8993 0x2e6c4c3c47f0691 0x26d61ee8a83046e) (w 0x2b7c34883910ce9 0x94c37e89b5936a 0x1bf61de85cf0bb2 0xd1c3448a0d17f1)) (q (w 0x230433a8b1d0c7e 0xd2c5c74b7d918e 0x156c6298571077e 0xd8456f4b83933e) (w 0x18dc225849b171f 0x162433a8b7d0c7e 0x2e6e460855b1706 0x22bc029829b0d71))) (q (q (w 0x112c43f874d0c7a 0x7424d84a306b6 0x15c42b9834b06fa 0x2fe645b887d1166) (w 0x15145fc85890f99 0x21fc5a647cd8a96 0x1f342028b9a980f 0x1e343fc87a70fb6)) (q (w 0x23042ad89891016 0x6d445a88b70dfa 0x1a4458e46fd9172 0xfec1a2838b0cea) (w 0x157c1de85cf1762 0x173c2ec8253136a 0x18aa3e6c55f077a 0x16b42ed834918e6))))) (q (q (q (q (w 0xec453e85c5199a 0x15c41a583fb073a 0x22d44638b7d0b12 0x26243fc855b036a) (w 0x2e4c575880b0f4e 0x16c0d049b59182 0x116424487470d72 0x30ec31f8637089e)) (q (w 0x2b7c2d588c30bbe 0xe7404785c50b96 0xd641a883fb0802 0x22f42c485710696) (w 0x6d445a887d1166 0x1e9c4d886c30ab6 0x2e4c575880b0fb6 0x26243c683a31082))) (q (q (w 0x26d41d1884119a2 0x1f3446089890f1a 0x22fc2af86fd0906 0xd460da88b51172) (w 0xe142428cd50ae1 0x152c2a281ad1082 0x1e9c3ed8351080a 0x156c4c4880b0f1a)) (q (w 0x1bf424187cd1182 0x22e426488bf0abe 0x22ec0da88b501ba 0x305c20040dd8bca) (w 0xd461b589f5133e 0x2f021c2cbeb08c6 0x1e5430d43a3877a 0x41c0cf44c98a96)))) (q (q (q (w 0x1dfc27b844b094a 0x15243cc878d1356 0x23c4bf8841035a 0x27d4200839d0766) (w 0x129c0da88b506d6 0x22ec2538c190bcb 0xd4407684a28dfb 0x1ff21a8cbeb06d6)) (q (w 0xd443cac8b714fe 0x22d406e88bb0dfa 0x101462c4351836a 0x29fc22a833e8dfb) (w 0x101437e8c0d116e 0x21f4459856b06a2 0x37445d81b5116a 0x30f219fc8b90b7a))) (q (q (w 0x21041a8c97f0766 0x2d3420288b7035a 0x22d425385450ffa 0x1bf64d889d9036a) (w 0x1f360da8c3d1169 0x112c24f8bd3180d 0xe741e084f714ca 0x6d445a899f0f9a)) (q (w 0x128a3e6c9b10f0e 0xfcc1e087fd90fe 0x152c30a85db0b9e 0x6d445a87cd080a) (w 0x1a743e789b113b2 0x157c2c586fd0f2a 0x22ec461833f117e 0xcfe45c80dd118a)))))))) (q (q (q (q (q (q (q (w 0x179437ec4051009 0x2a145f545e5894e 0x6d445a836b0bca 0x10141a845e59172) (w 0x27640d685451082 0x6d445a89b1169a 0xd846364351894e 0x1ac1ff47cd868a)) (q (w 0xd724dac3c10bb2 0x118424f8bd310fe 0x17dc1a489b514ca 0x22d4462899f161e) (w 0xd761a8855f036a 0x18d2230c6410ef5 0x1dfc23088c70bea 0x207c0d7854b0f1a))) (q (q (w 0x1f341ae8405085e 0x23142f2855f06a2 0x1e5445c81b5116a 0x37445d88b9067e) (w 0xd464b389f4867f 0x6d445a84a717ba 0x173a1aec8c50c82 0xef41c2855f18c6)) (q (w 0x86a1c2c1b5116a 0xdac5f584a308c6 0x173a230c1b5116a 0x22fc2af858b17fe) (w 0xd741c2840508c2 0x22d41de88c50c82 0xfea1aec8c3036a 0x86a1c2c3bd171e)))) (q (q (q (w 0xd844e1849b01da 0x231c1c2896715be 0x86e0da88b506ba 0xd8c6238c9f1719) (w 0x22d41fd83ff0696 0x1bf41aec8b7036a 0x17963208bdd070b 0x31ac0478489033d)) (q (w 0x100c40f81af188e 0x1dbc56f83630852 0x15143cc878d1356 0x231c45b835d080a) (w 0x22d41de8a7f0bca 0x22ec06e88c5036a 0xd2c0d48c4686bb 0x218420283fb07fe))) (q (q (w 0x173c2ed8519174e 0xd7445f855f0b16 0x22dc53f85e5118e 0x231445d88c30436) (w 0x22d419f83bd01ba 0x25fc278421b836a 0x27d4230842108f6 0x6d445a83bd1176)) (q (w 0x17d463088c686bb 0xd742af85cf0bb6 0xcfc1de80dd118a 0xd7610d81b5116a) (w 0x6d445a83bd0709 0x6bc647881e870b 0x25ec2a28549080a 0x1a2440087ff13b2))))) (q (q (q (q (w 0x176c2fa88c70c82 0x29fc1c2855f0b9e 0xcfc1de821b06ba 0x22d406e88c51176) (w 0x2f5c420421b836a 0xcfe25384c30946 0x8121aec3b31979 0x118620083858056)) (q (w 0xdac2c384f18432 0x22d410d8561189a 0x6bc5ea45e5836a 0x1e344d5877f08f6) (w 0x22e445d85450f32 0xd24217881f080a 0x3741b5899d0842 0x158462685e50722))) (q (q (w 0x17960da88b50436 0xcfe19f80030409 0x118610c836b08c1 0xd2422f847b17d5) (w 0x11841c8899d0842 0x161c10c833f0bca 0x231445d836b189a 0x22d410d856101ba)) (q (w 0x13c42be433f836a 0xd2c63a44618b0e 0x22d44d8877708c2 0x176c0fb4461836a) (w 0x158423088b683ef 0x22ec19f8a7f0dfa 0xd6a19fc21b01ba 0x15cc374801d0e96)))) (q (q (q (w 0x162c20c84170c86 0x22f44618a1517ba 0x1e9c45f81b51166 0x112c25244619016) (w 0xe7403684f710fe 0x18b2278c3fb0802 0xd2c2b8858917b2 0x13c645f84f10bcb)) (q (w 0x22d45a6854508c2 0x26243c6855b036a 0x202c3d389b10f0e 0x18d624188c5117e) (w 0x22d4461858b18a1 0x1e9c4d88787036a 0x129c45c88bf1016 0x13d4642849e8dfb))) (q (q (w 0x176c31b85c50896 0x13c46288b0f0cc2 0x18d425387cd0dfa 0x156c0da88b51172) (w 0x1e9c4d887870d86 0x2e4c575880b0fb6 0x1ff2278c8c5117e 0xfec1d883bf12fe)) (q (w 0x11842f281ad1082 0x6d445a8b4d0a8a 0x1e9c4c4878d0ab6 0x120c46288bf1016) (w 0x18dc3308b8288c3 0x118425380e10896 0x6d445a84f109e6 0x202c3ed87a70ab6)))))) (q (q (q (q (q (w 0x2eda070c8c5117e 0x2fe42c588c3085e 0x10142a2854b094e 0x6d445a848301c2) (w 0x1e9c4c4878d0ab6 0x231445f880b0fb6 0x185c12085c681c3 0x1d1410581e10bc2)) (q (w 0x190c322866b0ae6 0x2f742c58419082e 0x21f445988bd1186 0x26243f587cb0ab6) (w 0x2e4c575880b0f4e 0x7dc2e24461917e 0x101446083fb073a 0x17c39e41f78a8a))) (q (q (w 0x176c2e285c70796 0x642c485910c4e 0x123c2b8844f08b2 0x7dc1a585770916) (w 0x29fc2a2840508c2 0x22cc45e80e1116e 0x156c0da88b510fa 0x26c43bb89890f1a)) (q (w 0x2e4c575880b0f4e 0x38646088c5117e 0x3820fbc6e90e95 0x37445d821b067e) (w 0xc8c18f8b4881bb 0x86e08e819e81c3 0x13ea19fc3d51611 0xffa230c9b10f0e)))) (q (q (q (w 0xe2c1fd44f1811e 0x17961d989788b23 0x26e231ac4211585 0x109c58546619686) (w 0x1dee1a18bc88dfb 0x10023cacaf71611 0x1ff61b589f51152 0x200658783d71025)) (q (w 0x682409c5a316c1 0x21f60b884fb0f02 0xa7a43fc3d51635 0x1624506429f8e1e) (w 0x22a623984688e1f 0xdac25180ed17d5 0x15f41ca899c9167 0x25e63f58664917b))) (q (q (w 0x33123efc7770fbd 0xf741a44a1586c6 0x29f61b2840094cb 0x122a53fc4550919) (w 0x19045ee4ac388aa 0x137c63388c496fb 0x155c29084a7162a 0x6d445a8be51402)) (q (w 0x3740df8b83918e 0x44422a8b88971b 0x2e0e5c180dc9713 0x115427b8a3d0921) (w 0xd2c1b088b70222 0x28041ff8401073a 0x1b740da88b517ca 0x12725cdc84101ba))))) (q (q (q (q (w 0x140148ba788d2 0x29e25dbc36114ae 0x28045db88b70222 0x6d445a80dd17ca) (w 0x6ec4208b9b011e 0x22e45c181a30aa6 0x374290850f0dba 0xecc2b04b83971a)) (q (w 0x2e361a1899d07f6 0xdac4628b0f16f9 0x3745f28a0109a6 0x2df625381b5116a) (w 0x115456187ef0ee1 0xf841a58b7d116e 0x129c295834314b2 0x3745f28a010aae))) (q (q (w 0x231c45c81b5116a 0x2e323b8cb8310c2 0x2f945008bdd06d6 0x23140da88b501ba) (w 0x161c0608b7a8fdf 0xf5c40085610c56 0x2dee20083fb0766 0x2dec5be85db1729)) (q (w 0x2c4446286410fde 0x2f9450084d309a2 0x231c0da88b501ba 0x22da3f7c4a70ee2) (w 0x3743f78b399672 0x1dc45c188611172 0x314c20488c48fdf 0x287c2e788c115de)))) (q (q (q (w 0x230c4058b930f4e 0x27d42af83e1118e 0x1fbc5c1852b07aa 0x22d406e8be51402) (w 0x27d43e94409836a 0x22d406e8be51402 0x1ea462947ef836a 0x189c2c487ef1182)) (q (w 0x14ac1ea83e10812 0x22d45f28a011706 0xc12204c0dd036a 0x102459c47a993ca) (w 0x218406e88b90ee2 0x142c58844099706 0x23123f7c0dd0ee3 0x1b7458a8b39974a))) (q (q (w 0x3745f28a010a16 0x1fbc45b81b5116a 0x13fc24d47ef8812 0x2df61b08b7b87f6) (w 0x6d445a8be51402 0x2e3606e850b0dba 0x157c1d18c9b0ff5 0x6d445a8b8310c2)) (q (w 0x2ce21d1c8c70812 0x2e3445b83a31946 0x28043f7850b0dba 0x10240da88b517ca) (w 0x41c53c43a381ba 0x10041fd8b19011e 0x22d45f28a0106c2 0x142c36e81a3036a))))))) (q (q (q (q (q (w 0x3044bb47fb81ba 0x157c31685d90183 0xfec1ff83630716 0x2f9450083bd1742) (w 0x18dc24286649633 0x1e9c3ed897b0ae2 0x22fc2c4855b1016 0x2c644608c9116de)) (q (w 0x22dc66688c50c82 0x142c36e83a30ff6 0x280420487ef0aae 0x6d445a80dd17ca) (w 0x1dcc5c343a3918e 0x11541ce84f70f06 0x13441c488b707f6 0x22d45f28a0113f6))) (q (q (w 0x102606e83a3036a 0x22e236ec3891319 0x138c4fd44098812 0xe2457b898c8fdf) (w 0x2fec45b47fb8686 0x21844fd88b90f9a 0x6d445a84090a46 0x19d20dac3a301ba)) (q (w 0x1f4445844098d22 0xe8c28681b49633 0x194c33c40dd81ba 0x3841f08698836b) (w 0xe542d6866d0692 0x180466543a388f6 0x23141d186270d22 0x231c35488c30d4e)))) (q (q (q (w 0x194c33f4b398d46 0x180414289911692 0x320a5c1c6270c5a 0x384315869904fe) (w 0x18044c88678970f 0x2e0c2d68b870d22 0x1a9c4628b391707 0x1a8c46386a91186)) (q (w 0x1a625c3c9671673 0x3845c6c3db130e 0x2e6e1c8861f0b5a 0x2d245d2c6530d31) (w 0x18a45b0827f01c2 0x3843008be681c3 0x231459c8b871736 0x231c35488c30d4e))) (q (q (w 0x19da59cc8bb0d46 0xa144c88b490ca6 0x6ac5c44b8784fe 0x139c45b8841012a) (w 0x1a7c46284a709a6 0x1a844618289103e 0xccc2ab4b8981ba 0x30544604b899712)) (q (w 0x2c5426985f7116e 0x231435088c3094e 0x22da5dbc5db0d3e 0x28ec27c8455175a) (w 0x11d40b08bef0dbe 0x7241a48861103e 0x155c1f081a30382 0x22fc5c4862b176e))))) (q (q (q (w 0x230c45a859f0b56 0x37434f88c50d42 0x23141f08b149713 0x19542954bb78d3e) (w 0x155c33f83e10382 0xa144c88b49176e 0x2e24313862d04fe 0x1a844618b391172)) (q (w 0x374463869f118a 0x157c23a880c9713 0x22e430f859f117e 0x1a7c4628b2f09ba) (w 0x2ce45c484370862 0x37446386a11186 0x2ede23f8674901b 0x37434f88c509ba))) (q (w 0x230c5c48b2f101a 0x37459c88c70d42 0x2e263f78556901b 0x27ec2d285e3117d) (w 0x2e2445a85530a36 0x5e39672 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(15,127242025229758921382625287),(25,127558852821160),(36,954875282531164297),(40,515043509127709532471063355532),(48,128451098641342737766514699),(96,797231153094451334),(103,7674638247921580048399),(110,8590704686),(112,9335174030111239110702),(113,127242468005662085500534803),(218,1139547609419415733),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,810746350761476242),(237,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(247,194620672491619),(251,12064621030353373036610),(255,127008761258150),(256,13614273640482575351840),(257,10847144907794660253702),(258,11275657350),(259,15436406918),(262,127008761233513),(269,10551960996359283408910),(282,2170465435547780508135207559380998),(283,1135044009792250057),(284,10994736874783114616842),(285,10994736881380184383498),(286,11544125578),(335,14757656497436332810258),(336,12416606354),(337,1474739),(338,12081062034),(339,1466514),(346,127243722429311588778786836),(354,12684796050),(415,14564286664),(416,14794739153262386675778),(422,2028466291749552967052931537059858),(423,247615513981987629636415406086),(424,1040450825364299978),(429,12027664488512367419398),(430,1085496717980852429),(431,12027736550504451858438),(441,977398780709625990),(450,11275657359),(464,1062978720112394410),(465,9335174030111037661230),(468,576524530555273298),(469,12175256455500821782538),(470,12175328513094859710474),(471,12175328519691929477130),(487,1085496716772876433),(501,1139544861915447469),(516,1139547610829095128),(518,8006463450871166124111),(550,16617195862012035674647215646167023626),(558,12470404365078758055954),(560,576512435457441818),(562,981902380739747991),(602,122408203798455938494070850),(612,316946806196395084415894945824),(623,123709622419609),(632,114363102478351),(679,106390195037559123614105625),(686,1067481768574460076),(687,1884387),(688,1917155),(712,1049453076279804105),(716,7627077366491404415415201427030088),(717,13282196222757367775272),(718,13282196226605859799080),(753,5132066194291409446465821978714158),(754,1058459725644046478),(755,1139537714016346311),(759,120410281820243),(760,13429788191944845393964),(761,13429788193594314162220),(792,10551960978765553811481),(794,132505379938511),(807,13724936103172250435636),(816,316941969976580766937620152334),(846,28455207006),(853,14905550244087023403104),(854,14351864145614343323654),(855,8486466158039661658246),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,1878033483897847834),(863,3449143),(864,31435871654542306642804758),(865,3514655),(866,3547451),(867,3121523),(868,14499591230488700059682),(869,14647165183078376472610),(871,3481873),(872,14794739135668052885538),(874,3449113),(876,3416349),(877,3514653),(878,70730204205267426326708425),(882,4722789871264544825358),(883,19261292638),(884,14499591248083033849922),(885,28992077918),(886,14610402338907670577248),(887,3187043),(888,3187015),(889,229255959691314),(892,3186987),(894,1085485721589465289),(895,3383599),(898,20335034462),(900,3547439),(903,9298244509316631068777),(904,3252579),(905,3383607),(907,16624574910307145563291670),(910,3547447),(915,3383611),(916,1364623126377611290),(920,13208332681418425950255),(924,80273610948675),(925,4722789852024635015190),(926,2028448957264014187361744988487686),(927,14228791496),(928,14647165200672710262850),(929,3252597),(930,14942313105852063088706),(931,15052993570294320398402),(932,3318091),(935,3187019),(937,3318099),(939,3023183),(942,53199119357155448965939336),(943,3514703),(948,11879637126),(949,80273610948709),(951,3383639),(952,123709756743895),(953,3449175),(955,3514711),(957,8671005660219488985293),(959,3383643),(960,2842911),(963,3514715),(965,1035908187906162790),(968,3088737),(970,1139543212648243404),(971,1080944184179867760),(973,702641815480746012),(974,1116972981198831736),(977,3383655),(979,3449191),(980,1562782060006162458),(983,1053922586415644778),(984,136904298946777),(986,3383659),(987,2973999),(989,3481963),(995,13466573562360965169186),(996,1288077325875019802),(998,981903480452669641),(999,3481969),(1000,409868251980627990),(1001,129758144544970),(1003,15200693644016407478328),(1004,3039535),(1005,3449203),(1007,3039575),(1009,129757607059595),(1010,138555177107672),(1012,563003285842886688),(1014,38690238458685894813351992),(1015,139104932864217),(1016,576509136654090295),(1018,27506272395444807218184214),(1019,563003285842821152),(1021,76473450403172853042766025),(1022,70730683825120790760251596),(1024,623996742093032377856596467912),(1026,576514084926324816),(1027,3383667),(1028,25569525854),(1029,28186771550),(1030,1135026966689988654),(1031,1139544862318100653),(1032,2842959),(1033,132506990731433),(1034,623996742093032377856596476104),(1038,11585118278274758623261),(1055,684627416971264024),(1071,132505111470256),(1086,3468397754109376249870),(1087,14161633480),(1089,80273610948662),(1091,80273610948666),(1092,2596448045819238029366478682644505),(1094,927821796849270862),(1096,963869287847886934),(1098,981864992377716826),(1100,1008886590141939807),(1101,69521315265630145689002184),(1102,10551947485560401297437),(1104,34155622747824186221346833),(1106,28412671679812289194835982),(1108,119861331779730),(1110,1135006073687965820),(1113,1040450275608486035),(1118,9150666051479267909830),(1199,1008885488952279089),(1200,1558298803491651643),(1201,196819561537603),(1202,196819561537571),(1203,1777873),(1204,113813011112078),(1205,1360113478899417105),(1206,3383583),(1207,1400645875545718798),(1208,2941231),(1209,9150621011627119288416),(1210,1288079525166710806),(1211,94017909022854),(1212,15200693644017212915800),(1213,3449209),(1214,123151745507355),(1215,119311441690777),(1216,856740953351547361661750083610),(1217,126458467762203),(1218,2892063),(1219,16443343048),(1220,27717009502),(1221,316949223900419807795522879510),(1222,8634058125577939419334),(1223,4722911482202540408888),(1224,136901614207022),(1225,23690477662),(1226,4722803383716452892704),(1227,3481959),(1228,1914086473058533414),(1229,38690090862213657397018712),(1230,9150666051479267770566),(1231,972895730972352647),(1232,119311240405195),(1233,977397681265098894),(1234,15034073183),(1235,24764219486),(1236,116562259992721),(1237,3547423),(1238,1950110317845626894),(1239,11142297321521979711530),(1240,28723642462),(1241,2482463),(1242,1058470171206344843),(1243,968386083359498375),(1244,10551960998558575099918),(1245,15034171487),(1246,11142315338119512449038),(1247,8043712770668483002454),(1248,1013423728900579470),(1249,118211527385238),(1250,72846340956976084891861126),(1251,1364642366287462414),(1252,1288082823433101326),(1253,1139543212648366288),(1254,7933050326129072193686),(1255,1121523864993988761),(1256,1139543212648317130),(1257,1121520012542247048),(1258,1013424278857842841),(1259,1085491219751624864),(1260,3514721),(1261,3481935),(1262,1085491219751575712),(1263,2744623),(1264,38689205319400780829245462),(1265,707150362641645626),(1266,2842939),(1267,3416379),(1268,2580767),(1269,1134987379708313724),(1270,1008886590141939808),(1271,2028448957264014187371642338213922),(1272,123709756678351),(1273,1139534415280070816),(1274,1040449725382910154),(1275,139103322185881),(1276,1139534414675706009),(1277,16980385992),(1278,3481903),(1279,1396217593001721878),(1280,123709286916303),(1281,14362984543),(1282,1544765462205054998),(1283,1292563883072208918),(1284,2810143),(1285,28413003779752411122581526),(1286,9298244509318241714380),(1287,2547999),(1288,1292565532339650582),(1289,117658147283078),(1290,1121523315976560841),(1291,4722789847626051534862),(1292,139102919491784),(1293,1396148323769171990),(1294,1117015867252219958),(1295,3416445),(1296,9187451414198067822728),(1297,1121530462063755417),(1298,11548112178695171801122),(1299,8301755493230639169590),(1300,14315123807345938333762),(1301,188574029463602),(1302,1418664672638681126),(1303,18136064257745605194104854),(1304,1414163272303042586),(1305,8301759964392459001902),(1306,3383631),(1307,2892111),(1308,139104395993297),(1309,3416411),(1310,2842967),(1311,36572035410388215885144078),(1312,968388282987126926),(1313,9298172437973059895374),(1314,1013424823445880886),(1315,2744607),(1316,2951834874649145196561),(1317,9187528005075795230806),(1318,136354475286653),(1319,136355549806721),(1320,1139543210836205744),(1321,136354475286582),(1322,1135039057694302232),(1323,936862535235272838),(1324,1013426478284120262),(1325,28413003779752411122548750),(1326,14631485535),(1327,136354072559711),(1328,13208413754460270542886),(1329,136353267253343),(1330,130306356682952),(1331,15034138719),(1332,126458870415455),(1333,1053965465020031071),(1334,1117019166458519654),(1335,28411527860064937077555214),(1336,118211795427475),(1337,132505111175335),(1338,9150670557827942449320),(1339,126454307012635),(1340,576512431497592846),(1341,132505715417264),(1342,936862535436583047),(1343,12617996334815991488534),(1344,129206173802669),(1345,1135039063399211180),(1346,981903480452702406),(1347,94905289007684416478355482),(1348,132506721845357),(1349,1711438235534565436),(1350,1878071421747273788),(1351,1035947767102824487),(1352,8296213658008971232580548394336266),(1353,3039543),(1354,113812742193233),(1355,11179190810219624415279),(1356,16926990841658739207225358),(1357,1400645325454360590),(1358,3122240455364105195389349438561857214248787978),(1359,2028404384168011861222355525255174),(1360,3416435),(1361,1670866251771428886),(1362,4280086008654115258390),(1363,8707872123468460720224),(1364,132506990542897),(1365,11142315338119445266446),(1366,455615435328185125307208048783),(1367,977373487780929670),(1368,2941243),(1369,936862532081139847),(1370,1666400589724663858),(1371,1364623676401967146),(1372,1040451375187288265),(1373,2580783),(1374,1396148323836420118),(1375,136347495784491),(1376,11544125583),(1377,12617996334815991488582),(1378,1414162722278686746),(1379,3121467),(1380,38690238436137107062186010),(1381,1058466322848465038),(1382,72846488503903778604712080),(1383,129207784038539),(1384,113643749955255696299327544),(1385,1139543212648317098),(1386,203426093613106),(1387,129207650312287),(1388,123155503636504),(1389,15033163830),(1390,1666385743700254775),(1391,16980336840),(1392,1040450275608019079),(1393,12507342870528068485154),(1394,15033163822),(1395,128657893703775),(1396,13355929156954310008879),(1397,3416427),(1398,2974007),(1399,14020102025499160485995),(1400,1950091627960090666),(1401,1085497268072218825),(1402,1044962122311188519),(1403,1139543212648243401),(1404,1135020363916157006),(1405,1058466323049865370),(1406,113643491664804369251631160),(1407,14020102025498623565884),(1408,7708172398800220013483082117505053),(1409,1040449725315760270),(1410,114363102093451),(1411,123709756702920),(1412,14564294856),(1413,968388282987135177),(1414,118211594494102),(1415,9150670557827942711496),(1416,123709622509772),(1417,968389382498336903),(1418,136904298930380),(1419,119311240364231),(1420,409868251108212758),(1421,14161641672),(1422,1135044010866049236),(1423,15101288648),(1424,113643749955257344492765209),(1425,14631461010),(1426,9187577558973267247304),(1427,1085491219147604166),(1428,16616688732438838669006218255830958086),(1429,6383294111765882896523),(1430,118761685950614),(1431,132506252378321),(1432,128107333427404),(1433,123709555318944),(1434,9150598488137598763160),(1435,136905573728361),(1436,15033442350),(1437,106389641527148872540094481),(1438,1058466322915647686),(1439,136905573990569),(1440,9664118799),(1441,10589007612394208952352),(1442,120410617782426),(1443,4722929484506220421149),(1444,98967590600750),(1445,4722929499349828960312),(1446,576514084926324768),(1447,576512435457507354),(1448,4722848419712927940687),(1449,134704336044232),(1450,2028466290842674116885172300431366),(1451,127007620407462),(1452,1292566082363932698),(1453,1121520016703504534),(1454,28411823044005510519111694),(1455,138554371817644),(1456,132506990739625),(1457,127006881423399),(1458,109412682498185),(1459,1121528813870252208),(1460,10552186180188875522070),(1461,132505111232617),(1462,12765628835850292420637),(1463,1135039612953886928),(1464,8892375597952793968813),(1465,10551960980964577091606),(1466,64987548258139110620332170),(1467,702645114417455128),(1468,1040449725517127830),(1469,8080646800015755960518),(1470,8080646800015755960521),(1471,900821639964467334),(1472,262466865186225991416331452422),(1473,9335174030109896736814),(1474,1292563883072307222),(1475,9335174030110970224686),(1476,1139547610023592096),(1477,871548476862227118711013711904),(1478,1139540462124204220),(1479,1139531116678078663),(1480,4722789854223926706202),(1481,27918336094),(1482,576529479565672542),(1483,55616491349509745386070151),(1484,139103322103961),(1485,9335174030111037595694),(1486,4722789853673566847002),(1487,118761685926023),(1488,114363102478471),(1489,1666456664481947703),(1490,1139547610761625781),(1491,65894427130827613953769618),(1492,1085491219147604103),(1493,1950088878576943126),(1494,8486475169637500305608),(1495,118211594469465),(1496,8486466158589753508040),(1497,1589822347655987214),(1498,75264635363109005894017224),(1499,136904768684245),(1500,10551947485558857768985),(1501,13208413754460270772294),(1502,1121523315976634537),(1503,1121530463808970968),(1504,1135039063265132746),(1505,136904768684201),(1506,129758143275051),(1507,1414180314733232170),(1509,5132046382716940112936796062302254),(1510,1558297154224209979),(1511,123709354016928),(1512,7302553858654636807934968194465862),(1517,1396163716999209010),(1519,9335174029561080512725),(1520,8707921672962785788108),(1521,5838848023),(1524,14020102025496609914931),(1525,1040450275608510671),(1526,1121528814205984976),(1527,10551960991959693344785),(1528,15906201738),(1529,1558298803491651610),(1530,34155622747824185818685457),(1531,1612416766616059942),(1534,576512431497625622),(1536,2951834874648943869969),(1537,8486479672687237652682),(1538,118761685925911),(1540,576529479565557820),(1541,132506923614413),(1543,118761685827607),(1544,203426094669906),(1545,13318999627365622546498),(1549,2150183031385254387290908018622474),(1550,4722789864667475034129),(1551,4722789869065320218649),(1552,14630510638),(1553,20771479616325677961960456857401491490),(1555,534854176828936409132123234440),(1556,2068998919981883390543564107759622),(1557,136905573990561),(1558,1121515068766970017),(1560,309513422935679176542257389593),(1561,1558297154224275485),(1562,968389378673074311),(1563,132506990542953),(1564,14462706768234112671750),(1567,9335137998014946812064),(1568,1085497818096500936),(1569,138554908508349),(1570,4722875442960160981071),(1572,13652184952591946137650),(1573,16980181149),(1574,1044962122311327951),(1575,1612347497450889286),(1578,132506990485680),(1579,70427898814747242860322966),(1581,132506722107537),(1586,931042135440921994812029796393),(1588,111225898334040836526440525),(1590,981903480452710598),(1591,1121515068766748853),(1592,136903762043084),(1595,65288783422205408773849233),(1596,111838108835818465202454612),(1597,222108463186019),(1598,1085496717980950733),(1599,851274898848587915),(1603,118761685434439),(1604,1085470876638642321),(1605,8043753311868605309129),(1606,981903480452686025),(1608,9298244509318174605513),(1609,76171366621309774797111496),(1610,1040450275608510665),(1611,118761684885527),(1612,203423812059186),(1614,9335137998015014060238),(1615,14698479773),(1619,136904768422005),(1620,576514084926259232),(1623,1121523315238314134),(1624,136905573728345),(1625,136905572950073),(1627,1121523866068074712),(1631,1121528814004502732),(1632,9298280541962477666508),(1633,9298280541962477666505),(1635,136903761952921),(1636,1135044011470151896),(1638,1135044011470029001),(1639,65288967957200140548382856),(1640,136904768684185),(1641,1121528813870399704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209567,get4 s2209567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c45fc3310cf9 0x58420a8a490bc6 0x7040e48861103e 0x22d445c8b890346) (w 0x1a94462880d1672 0x43c5ae455381ba 0x210445782990bc7 0x2540d388b105b6)) (q (w 0x21845e4c67d19a2 0xe4421c881f0a46 0x23142a9896713f6 0x2ce445a88c30d4a) (w 0x27ea2a9c80d01ba 0x2f8c58c4bd3872a 0x210429188610362 0xe9458884df116e))) (q (q (w 0x316c46085ff103e 0x23065e989cb0c4e 0x1b7c51d8b6d1795 0x218440f816117de) (w 0x7040e489fb0a3e 0x22e446085570346 0x203406e8b39116a 0x1d7c3de48c18aa6)) (q (w 0x154c51c88c09633 0x154e06e8b39101a 0x189a406c6c50609 0xe8c460c34907c2) (w 0x1a9c462847b0ff6 0x1aa446186a3118e 0x10842138b089673 0x2ce635488c31672)))) (q (q (q (w 0x19fc4c8c6011321 0xd243288b9b01c2 0x2ce45c18421084e 0x1a8c46288c3118e) (w 0x154c06e86a70d52 0x108651988b681c3 0x19fe1f08bed1805 0x231458a84d307aa)) (q (w 0x1a84461842b0d3e 0x38445d855301ba 0x22c461888ae9467 0x71c42081a31172) (w 0x28cc2ab81c110c2 0x154c35088c30856 0x38445d80dd118e 0x3843f788ba9163))) (q (q (w 0x1fec4fd47ef9162 0x1a9446187fb8856 0x154c06e87ef118a 0x1fbe45880e11176) (w 0x27cc45c87cd0841 0x22c44fd85530fde 0x28ba070c0e11176 0x2e1c53d44218532)) (q (w 0x1a8c46386a7118a 0x2b7c1d186a91186 0x1aa446186a7118a 0x38406e86a3118e) (w 0x1a7c3d888c48747 0x1fbe28688c68aa7 0x3741d188bb0aa6 0x107c58a43a381c2))))) (q (q (q (q (w 0x1a7c3f788ba8aa7 0x231a3f7c8c50d4e 0x1a8c46288c31706 0x230a458c6a70d52) (w 0x1a7c46286a1199a 0x142c1a480dd118e 0x22c445d850d0a12 0x22e61d180e101ba)) (q (w 0x2cba462c59f117d 0x22ec4618a338a12 0x37446386a30d42 0x22d259cc8b901c2) (w 0x14644308b9b1792 0xe8c56f843b103e 0x230c45c80e11672 0x207e45d80dd0d52))) (q (q (w 0x207c070850d1671 0x207e07080dd0fde 0x230c463842715bd 0x218635486a31162) (w 0xd243508cc31185 0x1434284850b118e 0x207c3f788611176 0x37606e80e10746)) (q (w 0x196a070c2570d31 0x1fbe33b83a388fa 0x308a40fc5590ae5 0x13e2430c64d0c96) (w 0x3b40ea48b182ce 0x1be411d48b5805e 0x175446c46f98d6a 0x231e26a84a29173)))) (q (q (q (w 0x268a59cc3130d1d 0x2c4c1b684a308e6 0x16542cb8c229627 0x2e1e32088dc9707) (w 0x2e6e0b4816d0d71 0x2f260b5816f0d6d 0x2f2e290851d0691 0x220a528c43514a1)) (q (w 0x1da25eac00d0016 0x1c5ea47698056 0x26164c289b897ab 0x17525ebc55f0bb1) (w 0x11ec5834bd987ba 0x296e0888a5a960f 0x2f52232c47308c9 0x1425eec321063a))) (q (q (w 0x14606a82250732 0x2f8e05280a31105 0x220a5f2c167150d 0x2f525f3c0e9160a) (w 0x6725fcc2eb05e2 0xd225fdc1610a72 0xf842ea4bff86c6 0xc4c3208ac8980f)) (q (w 0x136c49e8adf127e 0x12941b081590d36 0x118c074849f134a 0x23a40bb886f14ce) (w 0x13c40cc4ac99376 0x2694181872f0d86 0x259c49f83130532 0x127c0ac83b115be)))))) (q (q (q (q (q (w 0x118c07484a506c2 0x5dc4378a67134a 0x69458489bb11d2 0x21bc5648ad9021e) (w 0x12941b0849f02ee 0x26944dd846301d2 0x161a278cadb14ce 0x270c5324ac98ac2)) (q (w 0xffa606cb3d0b9e 0x3a444c4c15814e 0x2a1c5638afe982f 0x157c5e04aff8626) (w 0xdb405284009833 0x30964b383fa9847 0x2c92617c2990c71 0x19ea618cb1d1926))) (q (q (w 0xf744da467b8c7e 0xdb41b088990692 0x2b5c4d285cf14ce 0x2a0c37e83489877) (w 0x94c61d8b3d07ba 0x117c2af85cf0bb2 0x26ec4d28a6708c6 0x259c24d4c3d95ae)) (q (w 0x2e3e5c78c47967a 0x100c014806b1131 0x157c2ec8c3b181a 0x2b5c5c7846308be) (w 0x2e3e4dd89a514ce 0xeac15686cb0ea1 0x18f40fa85df0bc2 0x99c2e385cb0c6e)))) (q (q (q (w 0x1f2c38487b5100e 0x176c30d45e18faa 0x18dc54982d68f6b 0x19f431f82db1527) (w 0x1f2c3da4c0d8cea 0x128a37fc6ff0baa 0x9aa3dac49b116a 0x7c44c546ff8dfe)) (q (w 0x15842be85870b12 0x133456c893d05ca 0x41c623869b099e 0xdac5f58adb094e) (w 0x299c5bc89bb0a66 0xec41a8498b934a 0x15842be83950692 0xdac5f58c471316))) (q (q (w 0x262e4dd89a514ce 0x26945338c250935 0xb5c0fd8ae4984b 0x19ac3f9871d1877) (w 0x129c534869b0b12 0x126a628c533127a 0x24ea629ca6708f6 0x171457e85db0c4e)) (q (w 0x1c6438987bb0fd6 0x314462989a11876 0x2b9c4c58a6914d6 0xe7408384a7188e) (w 0x2b6c638893d05ca 0xec44bf8ad9094a 0x126c4dd89a5184a 0x21ba2e2c53314ce))))) (q (q (q (q (w 0x1c4e289868d0626 0x57c56cc51310dd 0x171c343830495fb 0x1e9457587ab0d8a) (w 0x1a1c1198ae48d0f 0x1a1e53485890ae2 0xd8456f84cd0fc9 0x26ec53389a50b8a)) (q (w 0x1e9450f8712984b 0x30942c486870ae2 0x2b9c1a5869b15fa 0x24fc4c58a6914d6) (w 0x26942e2836115be 0x1a1e53385331376 0x8bc149859315c5 0xc14181857118f2))) (q (q (w 0xc4c36287a3100e 0x1c4c43788030ff2 0x13cc29e869b0a26 0x14cc44b89351376) (w 0x1a1c49e864108da 0x2b7c49f88e915fa 0x29a44dd8ae714d6 0x17141b0834b1316)) (q (w 0x8be2998a67134a 0x141c24f806f182d 0x8bc56b847b0bb2 0x299c2e2836d1376) (w 0x8be4c5855f134a 0xf6c58284f11131 0xd241d8836d0a0e 0x299c2e28361045e)))) (q (q (q (w 0x8be4d289bb0a66 0x2a9a278c23311d1 0x1c24135826f12be 0xf840fd85770f56) (w 0x23c051834915ca 0xffc44c834b06c2 0x118c2998ba107f6 0x26944fa8a6908be)) (q (w 0x299c4dd822f09fe 0x17165c78c3c8b27 0x1714535859315b5 0x13fc4d289f514d2) (w 0x164e53389bb045e 0x2d5c2b081f10dfd 0x1a1e1c884050afa 0x13cc1f284f10bc1))) (q (q (w 0x14c2258897126a 0x29ac57384631132 0x25dc3438a690b8a 0x20b404989c30052) (w 0x24ec572842912be 0xd244d28361084e 0x13fc2c9845f07b6 0x14cc53389bb045e)) (q (w 0x7ec60644f18d36 0x13c430e897315b6 0x1a1c53485c514d6 0x112c34d802912ee) (w 0xd844b3840509fe 0x257c4e181070722 0x2b9404984271276 0xf6c1a48429105a))))))) (q (q (q (q (q (q (w 0x26ec533822f08be 0x100c29989a50b26 0xf6c1a4836109fe 0x26ec533822f08be) (w 0x1cfa117c9a50b26 0x1002278c50708ea 0x90c54f4593939a 0x17865a28b088b8b)) (q (w 0x15f42c382190409 0x1bfe14c82d28d0f 0x24e2389cabb0609 0x178239fc8e90466) (w 0xc0a2f0c49f161a 0x2aec1804899945a 0x9a24c5c26912e7 0x2fc42e747298e52))) (q (q (w 0x1edc2e449a58bb2 0xe542c249bb84d2 0x28b614c8886939b 0x13c2533c36b0b0d) (w 0x29a620183ff070e 0x1a1a535c3670691 0x7d454f4aa786d6 0x156c31b41f583fa)) (q (w 0x2b5e14c88d89577 0x18ea56dc2791045 0x176c2ea4ae58532 0xcdc0fb835a95cf) (w 0x11261ed844883ef 0x2de257ec70904cd 0x164e1b58b030b26 0x11ce23984931345)))) (q (q (q (w 0x124e19e8563153d 0x2d161ca838b0945 0x1e925c7c1fb03dd 0x1a546214bf195d6) (w 0xedc1f085d6981b 0x175e4b9826c876f 0x161a4b9c4a7190d 0x158460bc02b005a)) (q (w 0x30ee2c48616984b 0x119a2d9cb450b65 0x24da61ec50708ea 0xe2c2004c4783f6) (w 0x15fa628c427141a 0x10145b54c538b3e 0xa3c186830096d7 0x317628e8a0098b3))) (q (q (w 0xd8c4e64c5f8aae 0x27cc2a98b8898c3 0x319e1b189fa98c7 0xdda620ca7b1881) (w 0x137c2ab43778712 0x1dc03c8a9e98d7 0x31d62ad863898e7 0x176263cc5ab0c4d)) (q (w 0x209a640c5d107ae 0x1872641c0a10126 0x28453c4c85882a 0x311e62388d2990f) (w 0x352647c11d0919 0x57c4344c93810e 0x57c43b4c9b91c6 0x17e42e84ca191e2))))) (q (q (q (q (w 0x329608e8b5c9947 0xfc2655c41107d9 0x32b6488894d06a6 0x221a578caf10dd5) (w 0x32d6006800b000e 0x181a280c5011645 0x32e6314862d07ba 0x161a65dc4630939)) (q (w 0x11fc32c4cbd8696 0x10e021814e8cb3 0x330e209841b1221 0xa92662cb2f0c59) (w 0x15842bf4ccb81e6 0x335e2fa862899ab 0x336617682f3000d 0x233266dcb330a55))) (q (q (w 0x156c46b4cdd86a6 0x34c1ef808c99bf 0xf8430243df8196 0xd0c1a2852a8c0b) (w 0x1816302869899c3 0x338e24f8b9f0249 0x339621984390691 0x11162228343088d)) (q (w 0x53a223c4110a95 0x33a60e18ce7808e 0x3242675c1c90aad 0xcd2676c345165e) (w 0x18a2677c217042a 0x1f6c31e4cf18b3e 0x33d62d68bc299e7 0x19da67bc5f50d31)))) (q (q (q (w 0xe9427d4cf985e6 0x33f621d834899f7 0x11a4636800506e9 0x34061ca85ba99ff) (w 0x9aa681c2330b8d 0x12dc4444d0593be 0x341e2d283489113 0xee01d803913dd)) (q (w 0x2572684c3bd07fd 0x2936526893f0d4e 0x26662ad89990d39 0x2112230c16708c1) (w 0x16ea685c8f3096e 0x12dc4274d0d8722 0x12cc49e4d0f8962 0x212a687cd0f10b2))) (q (q (w 0x332a261c9190986 0xd1c2214ccb857a 0x130c4914d11868a 0x1b1c34544c39a1e) (w 0x126c1c58bac9a1f 0x24e425988549a27 0x345e23b84689a2b 0x155a68cc393009d)) (q (w 0x2e0c30d4d1b8726 0xa3c39d4d1d8c3a 0x48c0aa4d1f85be 0x137c4ee4d218082) (w 0x10f46414d238686 0x11f46204d258856 0x310633e8cb90cee 0x115453f87df0c79)))))) (q (q (q (q (q (w 0x31461a18c508fbf 0x18c2693c5ad1971 0x343d74631834a 0xbcc1768cd90016) (w 0x126c1c5867c9a53 0x15be2b7826a9a57 0x2012696ca1d0a91 0x201620885310d52)) (q (w 0xffc697c389067d 0x31144668d318802 0x331c11788d314a6 0x236c0ab84a709be) (w 0xa2405d80c7018a 0xa45094d33810e 0x13ac1cb814d019a 0x2f9c55683fe89d7))) (q (q (w 0x259c4bf8c2307aa 0x34d629084de9427 0x259c23d8a1309d6 0x13ae19a8d33031e) (w 0x55c01180c917cd 0x3a45564a1382a2 0x145c1ea817b07fe 0x259c2758b05198e)) (q (w 0xcd4699818f1426 0x13ac62288cc89d7 0x236c5ea86a90202 0xccc144827d0506) (w 0x2342509c32b065e 0x6bc64f8547130a 0x233419f867e8a8f 0x151c20d841311b6)))) (q (q (q (w 0x331c26d84e9094e 0x151e27388d3045e 0x19fe142827f17a9 0x284c5a085471041) (w 0x234c11784a71192 0x6a45a6454789ce 0x23341ec83fe930b 0x23c0508b41019a)) (q (w 0x129c4c243d9915e 0x17fc5d2867e930b 0x1a8c35488df11b6 0x234c2a38863130a) (w 0xcac2738cc7045e 0xa0c5b284008a8f 0x2845a083d9119a 0xf664578333011e))) (q (q (w 0x8cc46c833f180d 0x1b8c4fe82690452 0x9bc0af81a5033a 0xd0c42188c9115e) (w 0x19824c2c54707b2 0x327c46f88d10d46 0x104446646619896 0x6b43304a1391b6)) (q (w 0x2614431852111a6 0x129c464834307b2 0x2332330c5471086 0x22bc04780a11346) (w 0x237c57b88da930b 0x8cc35186a911b2 0x27f43c682690a92 0x26140cf86e312da))))) (q (q (q (q (w 0x22bc23d83490712 0x4440d684a71192 0x31c458a88cf11a6 0x151c421826f0cc2) (w 0x14f426988ce8a8f 0x8a42ea4661845e 0x218a556c26911b2 0x108c4664ba582be)) (q (w 0x108e45780a11682 0x151e33089670a8d 0x9a411482331171 0x1aa430e87d50e12) (w 0x2ccc1e983dd11a6 0x261c4578423080a 0x9bc1c8862511b6 0x162433c88c90666))) (q (q (w 0x189619785470cfa 0x23642e889b50479 0x185c20885dd119a 0x157c4c487cb0c3a) (w 0x2f5432988df0c12 0x1872330c8db0d52 0x20840d7841b0402 0x1694330820184fa)) (q (w 0x236c354847f0692 0x87c2c4867904de 0x234c117832f0cfa 0xccc2a386250aae) (w 0x16ac32a83488cc3 0x19f433c86610cfe 0x7d232ac32f0a8e 0x674118822b02d2)))) (q (q (q (w 0x27f4361826904d6 0x237c351869d1362 0xaa432988d7035e 0x19fc2cf8b411042) (w 0x235444088cb0512 0x218a330c8af04de 0x26e40af88d1193e 0x2dcc43147d5833a)) (q (w 0x23340a884eb020e 0xcac3ea80a107b2 0xb2432a8343115e 0x198410f81ed0516) (w 0x18942ab822f11a6 0x151c33c867d0666 0x1b9a45cc8c9065e 0x2840d04be78d52))) (q (q (w 0x63c08388cd02b2 0x210c043815109d6 0x22e40d481ad10c6 0x7b4164828b17ce) (w 0x236c10f86550656 0x155c11788d30cc2 0x19e433e83330c4a 0x22bc464832f0a8e)) (q (w 0x19541008bd48cab 0x234c33088db0d52 0x87c3128557045e 0x151c33c867d0b12) (w 0x2324197833304de 0x208420d8ca88403 0xa0c5ea45478d4a 0x151c46d462584fa)))))))) (q (q (q (q (q (q (q (w 0x218a2a3c6250cfe 0x26e40af88d10a1e 0x234c3738655833a 0x236c35288c90a8e) (w 0x2d0410088dd0cfe 0xf4c5ec45478c4a 0xe4c08381548cc3 0xd240b885570342)) (q (w 0x148428e88d109be 0x218c4d886c30a1e 0x6ac0d388d31086 0xcbc1998547035e) (w 0x19fc46d86a51192 0x20845a0820111ba 0x2c442ab45478c4a 0x234428589f11173))) (q (q (w 0x14fc29c88cf119a 0x1b925ecc22f0a7a 0x2344431869f034a 0x210c1ec852111be) (w 0x135458889fb160e 0x2f6410088dd09a2 0x2d1a1ecc3330aae 0x289c43188d10d3e)) (q (w 0x237459a85210a16 0x2bfc46d46e587ca 0x2364506815f0d3e 0x143459e886311be) (w 0xe7443e88d10a1e 0xe54088898507f6 0x137c1a488430712 0x22bc1ec88cf0dca)))) (q (q (q (w 0x2f6410088dd1192 0xf66199855708f6 0x1a7c4678c1f1085 0x237c58884df02be) (w 0x143c286850b10c6 0x113424746e591ba 0xe9c51d877309f2 0xde436f86e1073e)) (q (w 0x44427781a110fa 0x129c46a88810906 0x1b7a1cfc12902e2 0xc4c0d28655151a) (w 0x148446f88630d3e 0x233c2688b1113f6 0x234423d88dd073e 0xe7e5ec85570dca))) (q (q (w 0x1bac1d287091559 0x218c46f869f08c2 0xf54290851f07c2 0x23441cf884309be) (w 0xf6446680a10dca 0x2324457826f0aae 0xccc5ec820111ba 0xf66011804e873f)) (q (w 0x11360ab81510192 0xf6c670852b0902 0x2cbc672828a88c3 0x26045dc88ce8cab) (w 0x1cbc0d286c30f0e 0x11840af83031086 0x218c146831311a2 0x147416588df0a12))))) (q (q (q (q (w 0x195423f84810a36 0xcac197839f12ce 0x151c0f681eb1192 0x236a1cfc33317b2) (w 0x1f545a082891a3a 0x1e643c989ab0f9e 0x220446581ad0a9e 0x210a230c26f11aa)) (q (w 0x11b42408461089a 0x11364b38405068a 0x233a230c10102ad 0x1b9608381111386) (w 0x10a43c9c0a11199 0x26ac3728b69033e 0x210c0d6854f0f32 0xd24296839308c2))) (q (q (w 0x22bc19788df089a 0xaa40f588dd1192 0x234c1998bd90a8e 0x1014100839f14a6) (w 0x218a226c3db12ce 0x57c468852d8a32 0x554421454f82e2 0x1b961c981070dca)) (q (w 0x6a4421846110c5 0xe4c37289e1035a 0x1322372c40517b2 0x188c43188db0352) (w 0x1b945c68c4b0bb6 0x10144b3844d0a9e 0x2324195832f04de 0x234c1998bd90a8e)))) (q (q (q (w 0x1136100839f14a6 0xe74264c3ff1199 0x67427d808f0142 0x1e643c689ab0efe) (w 0x233443f83fe8a9f 0x41c04780a1093e 0x1322372c19b033a 0x1326457808f0142)) (q (w 0x104c46d82891041 0x1b923eac54b088e 0x153c2a48a1d0dce 0x234c1998bd9115e) (w 0x1134100839f14a6 0xa3431f82ca8a9f 0x604181868d01ea 0xc4c36c89e7143e))) (q (q (w 0x1e3c3728d2c90fb 0x218c46f887d0dbe 0x153c4688c9f15be 0x2324457832b065e) (w 0x234c1998bd90a8e 0x1134100839f14a6 0x15242648bb28a9f 0x2f642a784a7067e)) (q (w 0xe7c52988d30666 0x2f8a264c44d0402 0x126c2518a5701da 0x23341b0899f0802) (w 0x15243ea84a7143a 0x294c469833317b2 0x153e2268201073e 0x233c0aa81111085)))))) (q (q (q (q (q (w 0x10041b08389071a 0x41c04780a1119a 0x1e644d5819b033a 0x22bc19784c90a9e) (w 0x1136226833317b2 0x218c64f89930a9d 0x11340b8815f11a2 0x294c1998bd91192)) (q (w 0x682226c201073e 0x54408384c98dce 0x63c0508159081a 0x236c2758d33119a) (w 0x210c43182890202 0x6bc0d681a91042 0xe7c4698a53089a 0x804457832b065e))) (q (q (w 0x8061998bd90a8e 0x19e21cfcba11829 0x113626e840d88fe 0xbbe66382ef08c1) (w 0x1192275c2570ab9 0x11fc6064465892a 0x140607885008a8f 0x7622a7c5391799)) (q (w 0x109c63c41d9801a 0x1b9634f8a8a8abb 0x29fa373c53d191d 0x14dc5b6478f8a6a) (w 0x21f629c8c328fab 0x32324c0c53f17dd 0x14e44dc4985871e 0x26e60d28bb89327)))) (q (q (q (w 0x124a10dc53d0435 0x1aa4223449383a6 0x289e26b8d2a888f 0x306a52bc34714b1) (w 0x1a8457f4a598672 0x2a2e0f48d2694ff 0x2d2a4cdc6a51335 0xd0c44d4a8d8d3e)) (q (w 0x228629f88a09137 0x2e0a556c6a518c9 0x159c4304aff8aca 0x7d60e681f490c3) (w 0x2a4252dc53d14b5 0xc0554a918a7a 0x14d456140a98152 0x2b0e26b87cc8157))) (q (q (w 0x111a5a3c5311955 0x1a9457744478a62 0x2d2e29b8b5095df 0xf1a5a8c53f17e9) (w 0x21ea281c0710a06 0x30d25b4c93f0352 0x156c2b94b6d8052 0x2ece1de8a689707)) (q (w 0x15d2303c3430c0d 0x181c2dc4bb986a6 0x15fc0ff85ba8c0f 0x1b2439082e6979b) (w 0x173c039823c85cf 0x105448440738ba2 0xc4c372423d905a 0x174464086088d93))))) (q (q (q (q (w 0x2c006879c8e43 0xf04357479d800e 0x1e3c48c4bd98006 0x19044924be3924e) (w 0x2fbe1d285ca97cf 0xb2a5fac5891705 0x115431b4c078cae 0x306e32c880e981b)) (q (w 0x76a60fc5211621 0x30ce003800b001a 0x196a61ac00d03a9 0x4443c74c4588ee) (w 0x30c623f8c3098cb 0x16462db83910b21 0x31ca63cc58b0ccd 0x60c0c080f701f2))) (q (q (w 0x323e23e8656991b 0x127c25283891611 0x34761e48b149957 0x19e2693c4b70f1d) (w 0x19f2695c65108f6 0x1742696c391071e 0x32e2699c72104ae 0x202437246078c0e)) (q (w 0xef45d848098d3e 0x19dc1d1867c9763 0x18e21d1c2f30b4e 0xbb46194d0f9a1e) (w 0x212a67cc67719f2 0x2c445bd4d378a7a 0x14241a48d3706c2 0x21325bdc22f0a16)))) (q (q (q (w 0x2dee5bd8d378a72 0x8bc5bd89f11a6d 0x34e629f884896f7 0x3441f4b7b96f6) (w 0x1eba69dc0070016 0x34f6006800b000e 0x34fe006800703ad 0x3400580071119)) (q (w 0x24340fd88cc911b 0x7de23881f69a83 0x1a4e33b86930c51 0x350e33e89670c59) (w 0x18aa6a2c2850b5a 0xd246a3c5ff171a 0x34ac1a44d498ca2 0x16ac6a486990bfe))) (q (q (w 0x188433b4d2b9a86 0x57c4364d438d32 0x352e0ce89931a93 0xca6a1cd431a55) (w 0x1f641334d4d8b3e 0x156c0fd87d98c72 0x80414c8d4d0f16 0x2d241198c3304de)) (q (w 0x2b4c69e888704fe 0x34005800703ae 0x350c31f86531866 0x34ae695827f1a8a) (w 0x329e31c8589194d 0x7ec4cb87db0ae6 0x1e2c396872b0ab6 0xa641198d4d0602))))))) (q (q (q (q (q (q (w 0xc245698d3d1692 0x1c61981d7196a 0xc7c191800d0016 0xc7c1918bd51a56) (w 0x1f6c3704d439a56 0x35226a7c6391a8b 0x16b43494d4982e2 0x1a4e6958d43050a)) (q (w 0x18a2695c5ab13f5 0x1a4c6958d43865e 0x17fc58a84089aa3 0xb4a204cd2b1aa2) (w 0x2bb60fd8d0315da 0x224408e83a50fa1 0x1441cf8d13111a 0xbb41798bd505ea))) (q (q (w 0x1e6c0d983310ce6 0x11d444a83c7011a 0xd2465a8adf1896 0x18842d5859f0c3e) (w 0x27b417a8d3b0bfe 0x1c2fa8d3d0812 0xbcc300800b001a 0x1a4a1cfc69305da)) (q (w 0x156c57644099322 0x1e2c65a87d18532 0x34f41cf84090066 0x30cc005800d000e) (w 0x176c2fa860117aa 0x1a4c17982ed05b6 0xf342388c12873f 0x18e41bf82110b3a)))) (q (q (q (w 0x15cc2bb85cb0c7a 0x156c11987d104ce 0x1c643dd899713fa 0xa6416987151542) (w 0x2b4c694440983f6 0x1ce43c58cb50812 0x197430581d70ed6 0xbcc6198bd505b6)) (q (w 0xbb4003869305da 0xbcc005869305e6 0xbb4006869305da 0x30cc6a6869305e6) (w 0x2d2434982ed05e6 0x167634982f305da 0x203a300cb1b173d 0x9fc34986290cde))) (q (q (w 0xe7e1cf859d0646 0x167608e810f1095 0x2362349c1fb0d81 0x27b2360c8c90466) (w 0x1ce6005800d000e 0x2392407c16110c9 0x233a4c8c8450222 0x16762ce88430222)) (q (w 0x2bb60d581ad1059 0x2c6e13489b31325 0x1e2a5a4c00b001d 0x304e005800d000e) (w 0x43c04981fb14dd 0x34a6422882311da 0x277e13489df07d9 0x1baa58dc0931635))))) (q (q (q (q (w 0x10bc3164afd95fa 0x229629f88a49a57 0xb5a6a8c6a10d39 0x15c2e24d53823a) (w 0xcd22e2c26b04ce 0x68c1698d5585b6 0xbf4405819d0d7e 0x57c3184d578612)) (q (w 0x35c14b82d89ab3 0x82c15881e09ab7 0x169c5e14d5d8ad2 0x357e05089089787) (w 0x9aa6b0c78110f9 0x11545724d6383e6 0x199c2b686fe95cb 0x262437587eb0e3a))) (q (q (w 0x195c31a89ca8adb 0x32c631f8cb09acb 0xfb41a983a51295 0x7ec4a54d6787de) (w 0x35a613589bd11b2 0x13ea6b5c35307dd 0xa6446747a98f52 0x5c4049819c9adb)) (q (w 0x31a620b8c689adf 0x80a5c5c4bf1715 0x9142f840198032 0x17c630e8617082e) (w 0x35c617182df0d75 0x1172617cbe7185d 0x1eec2e34d7382e2 0x2b8e571845c9aeb)))) (q (q (q (w 0xffa6bbc3bf1169 0x1ab26bcc0a3077e 0xef45d44d7b82da 0x35f62cf86769753) (w 0x35426bfc4e70cf1 0x10026a8c5dd1aea 0x3606215862d0af2 0x1baa6c1c43d0c55)) (q (w 0x258448b480d901a 0x2a224b0c39d077a 0xef452e4a898b12 0x10b42ab4d859406) (w 0x362628e8ce49b0f 0x148426f8d8b8aae 0x29740b88b909b1b 0x7c416c4d8f922e))) (q (q (w 0x143c4354d91820e 0x226a6cac15f1b27 0x27a40d0489b883e 0x365448b4d97860a) (w 0x33942ab4d9582e2 0x366e08c86ac9b33 0x1a8c299817113c1 0x367e2d18cd69b3b)) (q (w 0x1cea3eac7810fa9 0x11c432742fb85f6 0x233c14c88e48c9f 0x326631f8c989b43) (w 0x368e117850d14b9 0xffa6d2c1731739 0x2e42224c9690892 0x1a9463c4da78532)))))) (q (q (q (q (q (w 0x1b7c4f38a309b53 0x36b619188909b57 0x310433e847d16e1 0x24845258cf11afa) (w 0x356c5c84b71923a 0x356e375871d052e 0xd226d7c5891a55 0x29ee3158a7b07c2)) (q (w 0x18e26d8cd2d0691 0x1e840f081ef0c92 0x7cc06b86b90d6e 0xa6437f8abd03f2) (w 0x36be1448dae8c93 0xb4a695c2891a55 0x2e726d9c2e303e6 0xb626dac169052e))) (q (q (w 0x124a6dbc26d032e 0xc446db81f903e6 0x36d45ce830102da 0x1b1438e870918b2) (w 0x4642494db58dd6 0x15b416c82e3022a 0xa64375871d03f6 0x1aec0f986fe8adb)) (q (w 0x15b40f787a11ae2 0x246c2de8809061a 0x8c4375871d111e 0x15b614c8db50456) (w 0x15b46dcc233123d 0x2f9c61782991b6a 0x233c491880b0fb6 0x1a8c11788e5116e)))) (q (q (q (w 0x29a26dac9251232 0x23c050890512c2 0x36ee0b8891702b2 0x358a6bdc1691af5) (w 0x1ab419a86b504de 0x45408c81a305ea 0x27240d0819d1096 0x2726447891b11f2)) (q (w 0x7e40f98d7b0d69 0xc0462c8db70622 0x1b1438e8709173a 0xac43464d638dd6) (w 0x83c08c8d7b0d6a 0x1c2437f82d904d6 0x8ac4c487f90e3a 0x246c44782991ac6))) (q (q (w 0x1bac3628a3111f2 0x1e846ae8c489b7b 0x7e43248b9b0d6e 0x5a46dd8dbd03f6) (w 0x1c744d887871462 0x202c3ed86eb0d8a 0x8cc48f822b0462 0x223c35182991ac6)) (q (w 0x1752324c8f91236 0xa2413e85e50c12 0x25840de82db066a 0x99448288290dfe) (w 0x272404780a10126 0xc4c18682fd10d6 0x8ac48f86490612 0x358c11482330462))))) (q (q (q (q (w 0x1b0c3c387090e3a 0x36d414c89b10dd6 0x23e411789190d46 0x22dc467888f1236) (w 0x366a324c8e5124a 0x1ec46c34961822a 0x7cc59449c98392 0x3126115823103f2)) (q (w 0x7242f28b151b0d 0x28404989051052 0x1fe43724d9b811e 0xa6418087278e4e) (w 0x364e1898d929b6b 0x1a7c6b18a5d1b6a 0x2494447891b11f2 0x167455e4db58532))) (q (q (w 0x7ec5b882db05ea 0x1afc134826d04de 0x233c396872b13fa 0x361c19f83fe96e3) (w 0x24144148c510392 0x2840498d9b1a4a 0x36541838b71011e 0x2dc646782991242)) (q (w 0xc4c04982791315 0x143c4e4886b1052 0x1a846b18a0314ba 0x23e46da892316e2) (w 0xa64492888f1236 0x1f6c617498b919e 0x249434f880b0ada 0x364c687456d97ce)))) (q (q (q (w 0x17542ec85db0ab2 0x2f9c2b68a5d1b0a 0x15b614c89250d3e 0x35fa5b8cd951721) (w 0x54408081030cb6 0x41c2ce84e705ea 0xbf443581a10382 0x26c43618b710626)) (q (w 0x196e4678299124a 0x5442ab8481165d 0x68c2738b7185ea 0x6840ce81070b3a) (w 0x41c5b8859c97cf 0x7ec669891c96e3 0xa6445b8b7105b2 0x320458a4b71919e))) (q (q (w 0x18e40e0855916e2 0xc0c189868510d6 0x1b844f38aa10d7e 0x24846ca8be70dbe) (w 0xa64492865b0d42 0x8a42b689231b36 0x262c119891f119e 0x9e430b465b916e)) (q (w 0x19d43e785891496 0x15ac518863f0e5a 0x15642af83131a1e 0x176443588290bb6) (w 0x27242ea8b151b2a 0x29746c2850b0a1e 0x248c32d869b1406 0x8a4119891f0ada))))))))) (q (q (q (q (q (q (q (q (w 0x239432482991316 0x15b649288b7119e 0x2bc2324c4bf0a89 0x9dc430465b8466) (w 0x262e58a89dc924b 0x14845008b150aad 0x2c52525c51d1393 0x2dc62ab8af18a42)) (q (w 0x2f9e35a86ef03dd 0x18f2617ccd71241 0x7bc327c6390c9e 0x1bbc66bc7e719a7) (w 0x3692687c6b50d76 0x36c22e86b70462 0x2a8431c863d0c86 0x245a6c2c7531726))) (q (q (w 0x5ce0b98d938a32 0xc946d2c15f10d5 0xcd40dc8da49b6b 0xb6c172884b1b6a) (w 0x162c6174da585ae 0x9ac2ba826f0b12 0x3692617c0130036 0x99c136826f032e)) (q (w 0x2a7a6d2c233060a 0x8c411582df185e 0xc046d982d305b2 0x7ec447891b11f2) (w 0x1e9c6d2891f0532 0x356c4f387090e3a 0x7ec5c986eb1016 0x30be18f8dac953f)))) (q (q (q (w 0xb7c6d2c9610d69 0x246c47c86ff05b2 0x36b614c8db3111e 0x7840f786450c71) (w 0x5a435b4db58f3e 0x8ac6d681f91b6a 0x196c1808db30462 0x2a8438e82991462)) (q (w 0x2a7c5c986eb13ce 0x2394447891b11f2 0x8bc2b688b7119e 0x2a7e48c89230d4e) (w 0xe741de8b471209 0x8a46c785d91b5b 0xc0416c8197123e 0x157c14c8a310cb6))) (q (q (w 0x1bac3af89e70e3a 0x15ac0fd89b11726 0xe7c49086a9119e 0x30bc2d38cf89b77) (w 0x11c45714dbd8646 0x156431c863d0562 0x363c2798dad0bb2 0xb640cb826b04ee)) (q (w 0x223c48d86ff1ab6 0x2a844d8875f1722 0x247c375871d0e12 0xc0411582290cb6) (w 0xa643548b9313ce 0x17c42c48cf895c7 0x1adc34c87c50bfa 0x18f431f80df1b7a))))) (q (q (q (q (w 0x223c47c85590c72 0xe7c49086a90d02 0x176c61d47c5923e 0x97c3e285d10afe) (w 0x8c457181f103f2 0x1f2c48f83010452 0x196c5c889e71542 0x247414c8b931312)) (q (w 0x8bc46788e51b76 0xe7c49086a9116e 0x1f1648c856d153e 0x2a7e04e80990d6d) (w 0x2b8e123822b04cd 0x1c245ce819704d9 0x8c44b04c3b8dd6 0x36cc16f86b51876))) (q (q (w 0x1c7457186ff05b2 0x248c35386eb0e12 0xa64447891b11f2 0x1f04378835a99f3) (w 0x18742f884110832 0xba2378c6a90aea 0x1b442e287230216 0x9ac00986f10b1e)) (q (w 0x355a378c2af03f6 0x8cc378826f04c2 0x2b8c37f82d91876 0x1c2438e87a70f96) (w 0x1bac40589890d86 0xe7c49086a91362 0x7ec14c8cf90cba 0x2394447891b11f2)))) (q (q (q (w 0x15b434088b7119e 0x1bc63e28919045e 0x8bc48c8cf90f89 0x33e647288cf116e) (w 0x5960b2817310d5 0x5ce39a81630635 0x355e35a86d10d5a 0x91c6da816d0d6d)) (q (w 0x23e40cb80d704d2 0x2e4c550888f1236 0xa645ce86eb0e12 0x5c46c94d5b8d4e) (w 0x11726c9c30f10d6 0x18f40b381630c86 0x1cd40f7831b0c72 0x35c436887530f42))) (q (q (w 0xbec68f8d931b6a 0x223c48d85bd1ab6 0x2e745c98aa10d02 0x35ca0b1c6a70532) (w 0xacc4c7863b0972 0x1ab4123876d0d6a 0x65c06b89bd0d72 0x223c48d88f9157a)) (q (w 0x1c743848b931542 0x1d4e14c86a70dd6 0x21ac68fc1ff1895 0x1d4c16f8d57061e) (w 0x58c48f856102ca 0x223c48d88f9173a 0xa64353891d0d02 0x1e8432286ba82c7)))))) (q (q (q (q (q (w 0x361406d81ef0c76 0x6845c98aa11b6a 0xbf41328db50d6e 0x58c11982310456) (w 0x7c40fc81f30532 0x2e4c3618aa119f2 0x23e449186a71362 0x233c472888f1236)) (q (w 0x2464117856d116e 0x335a0b1c6f10f8a 0x25843e047538f42 0x1aec10782130be2) (w 0x30ec11982310ea6 0x2b8c16982d9055e 0x2a84447891b11f2 0x1bac38e87091726))) (q (q (w 0x17c635489890f96 0x167417a81c30669 0x9a413782791052 0x23e45cd4753832e) (w 0xe0c2cd4ae3911e 0x91c125861b0c2e 0x1b440b984928707 0x1f9c32781650706)) (q (w 0xbec1578ae30f66 0x223c48d8b9d0ea6 0x19741848681119e 0x1c24550839f1242) (w 0x35b44c487cb0dd6 0x36c55e41659726 0x7bc3d086b9055e 0x343c15986390c76)))) (q (q (q (w 0x59411982310456 0x35b42f881f903e6 0x2e4c3758aa10e3a 0x2394447891b11f2) (w 0x1f141178681119e 0x1aa445b86f10cba 0x15b40b1839f1242 0x17d431541639232)) (q (w 0x5ce23d8a7a82cb 0x36d217dca030991 0x36cc16986b703f6 0x45411982310456) (w 0x2e74550871d0232 0x13265c986eb0e76 0x166e6cf85a319a9 0xcd41758c1b1121))) (q (q (w 0x166e0e3859b185e 0x8c411582a91b49 0xa1413f82691122 0x2414050859b04de) (w 0xb542ce85f19732 0x7cc4fe86bf123a 0x1cb439581f103f6 0x1a944908a311132)) (q (w 0x233c6ca8da30992 0x248c47c891b111e 0x1a642ac8ad48c9f 0x8cc48f85f515a6) (w 0x279c55083070452 0x16742f8891c8de3 0xb4c16a81f103f6 0x1bc438087151b66))))) (q (q (q (q (w 0x1a94490864f0612 0x23e46ca8da30992 0x248c467888f1236 0x8ac6d244c9916e) (w 0x23e45ce82fb0462 0x284501888f1236 0x8ac24942fb920a 0x1f6c13686390462)) (q (w 0x1cac08c811513fa 0x17c61818a2f0e5a 0x1bc4137870104d5 0x17c62f88309066a) (w 0x166c36f832b0de1 0x7ec167891d0342 0x197c49085f103e2 0x365405082fb0d4a))) (q (q (w 0xb8c16f82db1406 0x212c5cc8905038e 0x3684264892305ca 0x15b445b88cf11ca) (w 0xbd46bf44c982c6 0x2e2469689fa8b37 0x71c327c2f50be3 0x16746d1873a8cbf)) (q (w 0x1bc646782990cbe 0x233c14c850d1b1d 0xb640fd8d0e8ea7 0x2a8435f82330456) (w 0x66436f86e10e52 0xa6404981ab04f2 0x7242168b888333 0xb8417d81991052)))) (q (q (q (w 0xabc32f884b0b3a 0x223c48d86f10ea6 0xe7c490865d0d02 0x6666ca88cf0532) (w 0x212c318852310d5 0x28c439786c30cbe 0x66434d8d95119e 0xc1c6cd8db885f7)) (q (w 0x1c5436189e70342 0x26f468746f18e36 0x9e41878aa113fa 0x21ac36f86e30126) (w 0x7240e0819b1052 0x17c4447891b0346 0xb6c15782e103f6 0x16743788abd05b2))) (q (q (w 0x1a6c17d865f1096 0x19743408d950332 0x233c14c839f1242 0x15b445b88e50992) (w 0x26cc134416382c6 0x2b3c0378a688333 0x95c2ea42fb8bb2 0x180c65f4257849a)) (q (w 0x33f2264c62b0c5a 0x17c6264856d886a 0x34232fc2330601 0x1f1c2f946f1810a) (w 0x168421d862c8e53 0x1f161c485848ea7 0x264a3e3c6530c09 0x16bc1a447e78142))))))) (q (q (q (q (q (q (w 0x223e1d28ae89097 0x2dc2448c43913f5 0x26f244cc51d165e 0x332389c2330e26) (w 0x310431448b7827e 0x2466320887a919f 0x5d248ec34b0b09 0x9b20bac6b30dae)) (q (w 0x124236bc19f1366 0x1f2219bc3370676 0x1cc24d9c11d170a 0x115443e473186a6) (w 0x29ee658863a9407 0x236a56ac0931031 0x13a571c8d70b3e 0x104441a4ae98732))) (q (q (w 0x24ea617ccc3104e 0xe542764c3b8d42 0x13b633c867708f6 0x10bc2d682870c59) (w 0x3106050819e850f 0x2272658c00b1a7d 0x269c30e489d9686 0x285e0fd8a169687)) (q (w 0x32fe4ac85f512a9 0x1102564c34b1591 0x5844974cc387b6 0x1f545fd4cd790ee) (w 0x33e64d58bfa8fab 0x35aa67ec17117f9 0x1992682c1fb1a0a 0x19f269fc5690aca)))) (q (q (q (w 0x4744684d578b3e 0xa043784d5b922e 0x28ec1e584fa8de3 0x2d226b6cb931952) (w 0x7625a4c007001a 0x140bd4d73857a 0x10bc3784d7f8006 0x36160b888c88de3)) (q (w 0x25526c7c6510cf1 0x1b4c08f4abf957e 0x1b4e54d82d8823f 0x2a6e27d834f09f1) (w 0x2ee2324c40b0c91 0x12040a74bb983f6 0x81c1134d9388f6 0x1c006879a840f))) (q (q (w 0x343cb4d958016 0x18f26cdc00b000e 0x27ba6cfc29908aa 0x27be451894511fe) (w 0x368631482591971 0xba26d1c40501a1 0x8cc5e34a25944a 0x1e3c0c884f8978f)) (q (w 0x9346584da588aa 0x36e60d488649b5b 0x306a6ddc1fb1705 0x33e43c44dbd8646) (w 0x254c1cf895499f3 0x5844504dbf92ae 0x35bc41948a1874a 0x35bc4134dc191de))))) (q (q (q (q (w 0x6a40d788189adf 0x21e45f289309b87 0x2f96479895512ba 0x257443c815f150d) (w 0x6bc4114dc591e6 0x1aa4351895a9b8f 0x23c411989529b93 0x7ac0f6828a9b97)) (q (w 0x373e05088e29b9b 0x23c22ebc2330bad 0x9e44134adb95b6 0x57c4c04dd19222) (w 0x37560d48b729ba7 0x209a5d2cba51191 0x69c4374dd7835e 0x208c0af88189bb3))) (q (q (w 0x377665082791bb7 0x24b26efc3c303c5 0x6a444e4dc19b82 0x37862598b4c913b) (w 0x3400580071129 0x6b40d4883a9bc7 0x379e2fa88129bcb 0x37a6498817111e5)) (q (w 0x366a6f5c0931045 0x205a6f6c27d0512 0xcd26f7c1af035a 0x26926f8c1bd04fa) (w 0xc746f14df3877a 0x326c5fe4df58642 0x7b46de4df7990e 0x37e62fa80729b7b)))) (q (q (q (w 0x1d25eccacf17b1 0xc846f84dfb87aa 0x23d40b889329be3 0x37fe45e84a29bfb) (w 0x24c41581711045 0x31fa700c19f0336 0x37144aa4c7f8642 0x238c6b789069b8b)) (q (w 0x15ee2bd862c9adf 0x37fa701ca8d12b5 0x8cc4ab4dff86d6 0x35dc4fa4e0591ea) (w 0x26746868beb1572 0x2f341b58c4d117a 0x26767018958917b 0x30d26bbc36b0945))) (q (q (w 0x1f5a61ac00b000e 0x5c448347d79312 0x67c0cd80a11b9e 0x38607086049c07) (w 0x1f5a1f5c32307d5 0xdac4d14e078b16 0x196632c83ea9c13 0x7a414285a31971)) (q (w 0xc424b83729c17 0x6e463f833486e7 0x383e19383349c1b 0x2194708c16111cd) (w 0x385613783349c27 0x269e13c89a71909 0x21b25a1c58b1685 0x2e5270bcb7312ea)))))) (q (q (q (q (q (w 0x271c1344e198bba 0x345668a891e938f 0x386e42284b311c9 0x387641b80971225) (w 0x3572281c3d50a05 0xa0c6f64d5d839a 0x14ee29d8d6a9bdb 0x36f26b5c5331ba9)) (q (w 0x7b432c4dbd873e 0xe8e0f583a28cb3 0x2e2a634c6a118d1 0x1a9c3244b8b8a62) (w 0x306e0f68c1a8c93 0x3122652c53d1949 0x6dc6c64c4983a2 0x2276297889c9b1b))) (q (q (w 0x1ca2450c1a71141 0x14cc4f045678ace 0x1ca629a8d668a67 0x2ca20eec1dd0705) (w 0x1a8c604438383a2 0x2ca629f8c8693c3 0x3692604c53f1839 0x6c46464c1d8a6a)) (q (w 0x2e2e3538b8a990f 0x33ea298c5310c91 0xe3c11b46498a6e 0x14d629a87de846f) (w 0x2782140c2810be1 0x14dc54d452f8a5e 0x17c620983ec8a6f 0x32aa129c2531961)))) (q (q (q (w 0x177449c47df8a02 0x20dc25b881693c3 0x32360888b729537 0x8cc6e582791065) (w 0x155c5e784ee9963 0x33ee68588e489df 0x21326b3c16710f5 0x20626d2c82b0356)) (q (w 0x69c5fd4dd58356 0x20e4499887b0126 0x387e0d2887a97f7 0x1ce2710c1a510ed) (w 0x6945b94e23863a 0x2ddc0d28dd49c4b 0x26c43618d4a96ef 0x155c36e84ee9bab))) (q (q (w 0x389e20a853a8dbb 0x23e236ecb350db9 0x9643904337866e 0x239425888e891f3) (w 0x6000829e91cb 0x20b214fc60714e9 0x55a303cdc31bb2 0x215a59ac5571a32)) (q (w 0x257c49d4d199c42 0x37660d2886e9b87 0x38a64a682791061 0xd6a607c34b181d) (w 0x249430a4e2b8e9a 0x258c4b286670c3a 0x86445e49258b16 0x22f66268a671bfe))))) (q (q (q (q (w 0x258e189815f0605 0x10cc6728b111659 0x259664a83488867 0x2cea596c8e511e5) (w 0xb6c70a4b3b835e 0x37fe208853a992b 0x241a50cc3611431 0x53270ac8e319fa)) (q (w 0x63a716c0fd036e 0x2abc0a64e2f836e 0x129c6024aaf82a2 0x7440e9863c980b) (w 0x2b4c1278c1a9c63 0xf5c5874c1b9bf2 0xf5e4c683fb0686 0x93e569824f1bf1))) (q (q (w 0x1aba569c63507f5 0x35e2357c07100d2 0x13c459e4d79885e 0x14fc4834e33877a) (w 0xdbc2af4e358a72 0xc1de8acb134a 0x38e629f890c9c6f 0x24aa71dc53f1221)) (q (w 0x14e44994e3d8a72 0x390629f89149c7f 0x1002721c539125d 0x14242334e4580da) (w 0xd2c2258bae88cf 0x25ec5dd8abb0cca 0x1fe43ff87a3100e 0x1e8e2c5855b0d36)))) (q (q (q (w 0x2bba5d7c5391259 0x126428347a38f46 0x391e29f890e9777 0x2aea3d1c6410f45) (w 0x1b1e34d86890d8e 0x110a724c4d10f99 0xf8440a4e4b846e 0x20561eb8361161e)) (q (w 0xdd2060c0c10c55 0x76c5334e4d8716 0x22ce1b588b30f6a 0x238a727c53f11c5) (w 0x2802728c86912c6 0x14fc4664e5388be 0x2bd62c48af48a7f 0x201c55a82991c9d))) (q (q (w 0xb940e38d389cab 0x58a69cc53f045e 0x14e4468453d8a7a 0x39661d98b109caf) (w 0xf0472c899f1165 0x308272cc22f13ea 0x14e44734e5b83f6 0xb940e38d368a73)) (q (w 0x22ca69bce57045e 0x39764fa87fd076a 0x267c4fa83c11165 0x17743638e389cbf) (w 0x38ec225863f0b4a 0x333451386790cfa 0x8bc2ab8d3914c6 0x199a730c2db1c82)))))))) (q (q (q (q (q (q (q (w 0x1c744bd82d715ea 0x2bbc08388030ffe 0x33b41b38e3b0946 0x391c29f822f0d36) (w 0x283257ace410c82 0x142c588850d1a26 0x1c3c3334a0d845e 0x112c55d88070fd6)) (q (w 0x1a6c3d18e3b141a 0x143472086410a16 0x2bd47238e39045e 0x2c4428483490a1a) (w 0x30aa387c22f0a16 0x38e422586c70c7e 0x38ec2d28d130bba 0x1c3c5318ccd163a))) (q (q (w 0x39842b08e410aae 0x2c4428483491c8e 0x1b1e117850d0a16 0x19f427f85a51831) (w 0x34e45318ccd144e 0xd24588850d0aae 0x1b1c11785090a16 0x94102470f85b6)) (q (w 0x16842c2839b14e6 0xb5c5b18666804b 0x1f84403871d0fd6 0x945e085590c6e) (w 0x128c22584ff020e 0x143434d83670936 0xccc4e24025845e 0x126c5cf8d13100f)))) (q (q (q (w 0x1a2472a87f8938b 0x112c27f85cf0bb6 0x942ab869b138a 0xd242868e410c82) (w 0x8bc2858b110a12 0x2af472749c58a7e 0x2f0427f8cab020e 0x8bc285853f0a1a)) (q (w 0x162c33387f30e3a 0x38e42af89c51c76 0x2c4429f869b004a 0x1b1c284850b0692) (w 0x143472086410e1e 0x13fc5e04025845e 0x2c742d28d130abe 0x14340128a63199a))) (q (q (w 0x142428583491622 0xd22012c6c7045e 0x1dc411746c796fa 0x142428586c68e1f) (w 0x9611780250e1e 0x7b416286550669 0x2dec613815703d6 0x155428782db05ca)) (q (w 0x142c1a483930aa2 0x2bd2363c22f0a12 0x1564549470f8ac2 0x1c3c2c28bc103e2) (w 0x190424d844b0a7e 0x2f04723470f9c82 0x1c3c71c855f0f46 0x298c23184ff0d8e))))) (q (q (q (q (w 0x270c11b849b020e 0x1434720853f0aa2 0xe1c1c88b2f1c76 0x8bc284850b0692) (w 0x27c4117453f804a 0x9629e80250a7e 0x20544fa83d50ff9 0x38d452e822f0856)) (q (w 0x1e8c71e453d804a 0x158429e8e43117a 0x27ec71f8a5f175e 0x8bc52e8e351c92) (w 0x27d4587453d804a 0xb5a29fc3d507c2 0x1a24401871d1cb6 0x38f458781070bb6))) (q (q (w 0x2f3c72f8cab1a6e 0x14fc1a48b1108ea 0x395c52e869b0856 0x8bc4fd8e3f0c82) (w 0x14fe0128e3514be 0x8bc4fd83d51781 0x34dc3498c208d13 0x9472b822f179e)) (q (w 0x32ac24d81070696 0x1a241a48b1108ea 0x396471e855f0b16 0x14f429f8e4314be) (w 0x8bc52e8e351c92 0xfcc60c4689804a 0x280423a849b17d6 0x14f429f86890aa2)))) (q (q (q (w 0x29741178e4913f6 0x14e21f9c0251c6a 0x1e945508c750532 0x11fc636834b0ae2) (w 0x395c16d86790c7e 0x134c3f285890ab6 0x944fd8a5d07e6 0x2aa41354539845e)) (q (w 0xffc1a4808f07c2 0x41c24f887f08ea 0x1eac384871d05ae 0x395c71a81fb0ae6) (w 0x297411783f309a6 0x156c29c8c21004a 0x1f942c48baf1c7a 0x134c4cf8e5d13f6))) (q (q (w 0x297471a83f3045e 0x30c45924539804a 0x39744fd85390a7b 0xfcc11784d3133e) (w 0x14e60128a5d1c6a 0xd241ea83e10b9d 0x3042e9453f88fe 0x3061ea83e107fe)) (q (w 0x126c083834b0d25 0x3041a48475093e 0x308429f867905b6 0x38f44cf85571cae) (w 0x38d429c8e5f0abe 0xfcc26987e50b12 0x8bc01289fb14ba 0x27ec29c8e5f0a7a)))))) (q (q (q (q (q (w 0x9452e84d31c6a 0x38d43e6822f07e6 0x297411783f309a6 0x2fac59240c1804a) (w 0x1094500847508fe 0xfcc26980c10856 0x8bc0128a5d1c6a 0x24b453f88e6804b)) (q (w 0x8be25b88488183 0x33406982550119 0x4d407c803a87e7 0x2a1c464403b8266) (w 0x31b2099c8d910c6 0x85454545398696 0x8566a6859f0afe 0x11d423f8beb1769))) (q (q (w 0xe1c24d457189a6 0x1a2611b8b748ba7 0x53c0aa82c10209 0x1a9434f895a820b) (w 0x1a6e6b389328d27 0xb601680290945 0x1b1e34f86a112b1 0x33f453c80951055)) (q (w 0x1c3e0128e15004a 0x1dc6012817109f1 0x213a3d1c9750f02 0x1ea23d2cdef15da) (w 0xe9401281670626 0x1ff63c086488fcb 0x940fd870504d9 0x200e1ed885e8e0b)))) (q (q (q (w 0x20561ed83e1161d 0x14242fc0eb0541 0x2dc2028c3db07c6 0x1a4c4ae49c58382) (w 0x27864f0893a8d27 0x28364838411125d 0x155a513c4390aad 0x297e21c8a5d838a)) (q (w 0x66a4dbc369136d 0x53a531c025140e 0x3152539c0fd0242 0x27a41834a7f8bea) (w 0x244c35289109527 0x255435289529553 0x24c4352892e9577 0x2424353891295eb))) (q (q (w 0x1ce4353879c961f 0x2afc353893896c7 0x2dee01280dd0466 0x2df649886a7124d) (w 0x2532513c1c9144d 0x20da5d7c94f0d4a 0xc0a5dac6a5082a 0x13444fd4bc182e2)) (q (w 0x308667c887c9833 0x2122349c6c70d25 0x21a2618c869034a 0x7ec4104c7590fa) (w 0x1ff40ce4cf99062 0x1a8c48a47fd804a 0x278449f4d139212 0x34de2ac89a493c3))))) (q (q (q (q (w 0x34e623a847b1759 0x35364a681fb11b5 0x30ee6e48c3b127d 0x31026b3c0951045) (w 0x281e0878025140e 0x33fa5a7c025169d 0x244a67fcbad1a72 0x2b1c40e4af995f2)) (q (w 0x307c55c481d8d92 0x1c9c1814ac79796 0x66e012819a8e4f 0x122a0cfc025033d) (w 0x942a6448b804a 0x152601285488a9b 0x6820cec0250339 0x9427d41a1804a))) (q (q (w 0x13e601284f889f7 0x152a27bc02509ed 0x942a2454b804a 0x123e012848e8a8b) (w 0x1232248c0250921 0x9427e448d804a 0xfb601283ec89fb 0xfc21f7c02507dd)) (q (w 0x9453c43f1804a 0x29be0128a6e94f3 0x2d325aec02516b9 0x945464b4d804a) (w 0x2dce0128b72951b 0x262239dc0250e75 0x944c74989804a 0x1bae01286ea931f)))) (q (q (q (w 0x2e4a405c0251015 0x944d84b93804a 0x1a76012869c9363 0x2e72444c0251111) (w 0x945fe4b9d804a 0x2c060128b0097fb 0x32b206ec02501b9 0x944ca4c1f804a)) (q (w 0x22c601288b0932b 0xea24ccc0251331 0x9465443a9804a 0x266e012899a9953) (w 0x277a318c0250c61 0x945ca49df804a 0x32b60128d4a972b 0x2022694c0251a51))) (q (q (w 0x945c84809804a 0x1ea601287a89723 0x35426a5c0251ab1 0x9432d4d51804a) (w 0x35660128d628cb7 0x2bf26b1c0251b2d 0x9450b4afd804a 0x34160128d04942f)) (q (w 0x20326b6c0251ad9 0x944d6480d804a 0x365e0128de0935b 0x369a2f1c0250bc5) (w 0x946e04da7804a 0x271e01289c69b83 0x26726e4c0251c0d 0x9470c499d804a))))))) (q (q (q (q (q (w 0x35be0128d6e9bc3 0x1b5a4d3c025134d 0x946ea46d7804a 0x17c601285f09bab) (w 0x38026f7c0251c2d 0x947124e01804a 0x32360128c8c9c0f 0x37da3ebc0250fad)) (q (w 0x947014df7804a 0xcde01283369c07 0x282a5a1c0251685 0x9467e4a0b804a) (w 0x31060128c4099fb 0x13ea012c0251675 0x26e64dc839d0f02 0x33fa59dc1111415))) (q (q (w 0xbb46374e15963e 0x1cbc361898098df 0xbcc3f78cf49c2f 0x1fbe1cf81eb0b5a) (w 0x123a70ccbab0f55 0x28142464e258eee 0x38d669488c8940b 0x132271cc1fb0da5)) (q (w 0x282424844c984fe 0x21cc18988ec9413 0x23bc3ea88649c77 0x2c7a3eac8e711c6) (w 0x38f61cf87b1199a 0x29dc47687131295 0x187c5f047139c76 0x28ec27c44318862)))) (q (q (q (w 0x115463a4e3b8dbe 0x247a482c905120e 0x2342394c3a50e52 0xc4c36f89e71462) (w 0x21b4499884d191a 0x7040e38d49073e 0x203a63ace3d0346 0x15f2407c19b12ea)) (q (w 0x129c1a58bbf1822 0x2a843b9878f0922 0x167440786df0dc2 0x7040e384830b3e) (w 0x21ca4bac4550346 0x120c482835310fa 0xe7427b490588aa 0x12441a58905164e))) (q (q (w 0x1b7c3708a3b0ee6 0x38f422a8975101e 0x239a482c1a30382 0x24124bace3d18ea) (w 0x71c24189750b3a 0x30524bac163120b 0x140048cff10fe 0x167c23b8469165e)) (q (w 0x33340e4867d0cf2 0x127c19884d3073e 0x11de71e897509a6 0x11940768c2d08d1) (w 0xdd2232c4771c7a 0x2e7c24d8ccd118a 0xdd64828163073e 0xdd4462c4d302c5))))) (q (q (q (q (w 0x30aa1bac465120a 0xffc1ea83c70a7e 0x2e7c0928009014e 0x119423b81c9038e) (w 0x157c71e81c119c2 0xe7c1ba842b1992 0x2414462890502c6 0x1196049882886eb)) (q (w 0x21dc49084551841 0x67a23bc6a1125e 0xec44fa453f812a 0x231660783ee9053) (w 0x2b1a482c50d1309 0x13043a349758a1e 0x15c450044bb8976 0x5cc2ab44c1884a))) (q (q (w 0x2b1e3c6854a8ae3 0x16ac5a94bbf882e 0xfba5a9c67d0cf2 0x101c2a54c0f8142) (w 0x305652383ee9823 0x6722dbcb450b6d 0x42435c4b4582be 0x6660cc819e9843)) (q (w 0x82c1334c2b8126 0x2de62318b78985b 0x33c263aca370a95 0x27642a24c8d8bf2) (w 0x33fe35384b11362 0x35271fc96702ad 0x1baa720c14f12ce 0x391e0d08e439356)))) (q (w 0x1752724cc4904d5 0x8cc5ce4e4f8bf6 0x153451b83ee9cab 0xecc727454d8822) (w 0xe3c1c48b3c946f 0x1c9f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,10847144907794660253719),(15,127242025229758921382625287),(18,1585329197751664657),(22,118761685377159),(25,127558852821160),(29,209530010094338696736556621852831749666599765115322385),(33,65289410570967669760229511),(36,954875282531164297),(40,8597106073040023912593),(48,128451098641342737766514699),(57,129758144512172),(84,13825605775),(85,1540281106246066246),(96,579421829454921940609269997594),(103,7674638247921580048399),(110,46),(112,9335151511563211866289),(113,127242468005662085500534803),(130,534854175943384603354314457224),(143,118477903405421912725274630),(153,94909310618605151255388186),(177,1753174),(178,1139543212648169648),(185,132505715474608),(186,1825580289944514897476308764278790),(204,1771099123350495215630),(205,157232310468630),(206,157232310468622),(207,157232310435854),(208,157231907782670),(218,1139547609419415733),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98968060395688),(237,124804368777350),(238,911232676960712175905661231149),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(247,194620672491619),(250,2089335797133173826439968242941962),(251,2373289537630070148210128476233734),(255,127008761258150),(256,1450038),(257,10847144907794660253702),(258,11275657350),(259,70126183868681498328629382),(262,127008761233513),(266,9298280541963685781730),(269,1288077325875019790),(279,7600743172038122463310),(282,2170465435547780508135207559380998),(283,138555176919241),(284,10994736874783114616842),(285,10994736881380184383498),(286,8265069165717538734161),(295,1139543212648317117),(297,130304208887976),(299,129206173704365),(320,1121528812594897041),(323,1121528812259319953),(335,623996742093032377854448730280),(336,12416606354),(337,1474739),(338,12081062034),(339,1466514),(346,127243722429311588778786836),(354,12684796050),(371,247605237042488134778759692312),(375,75263159357832243644145800),(381,8670987648569691422859),(411,188030850195478),(415,14564286664),(416,14794739153262386675778),(422,2028466291749552967052931537059858),(423,247615513981987629636415406086),(424,1040450825364299978),(429,12027664488512367419398),(430,1085496717980852429),(431,12027736550504451858438),(441,119310837670039),(442,136905372737697),(443,1035947225669755014),(449,2028404386284037923462673126735878),(450,11275657359),(463,16980582641),(464,1062978720112394410),(465,138555177099433),(468,70376529608786),(469,12175256455500821782538),(470,12175328513094859710474),(471,12175328519691929477130),(475,1058470171944525994),(487,1085496716772876433),(491,614091105900292572028834799814),(492,900812294585450633),(495,435806883542358030672054009992),(501,139104597401773),(502,1504246261309063182),(503,1504246261309030414),(504,1504245711217672206),(505,515044717463179285298995609736),(516,19940691831599649017217128282678812719),(518,136903694917816),(528,2213875031462281166870),(529,114912722862095),(536,596758131924656327539518218446),(537,1013428127685329041),(546,1080987069898670224),(547,1585329197751590944),(548,8855446075510126411918),(550,136904298897592),(558,12470404365078758055954),(560,65288783476248604570755208),(562,963849490866233359),(563,1013430327044628626),(569,977399330801049742),(571,594277113210060625258047864846),(581,1540279456911474758),(582,1540279456911474710),(583,1540279456911376406),(584,1540278906820018198),(585,29922832695026112912244742),(602,122408203798455938494070850),(605,123314123386405014953541657),(608,9187559536327413866703),(609,1117015867252736089),(612,1121528812595183789),(623,123709622419609),(629,130307833077937),(630,9187577550176100221080),(631,74961702814824861019668632),(632,986403230916870298),(635,190221619183690),(636,190221619183642),(637,190221619118106),(638,1558295504352788506),(640,1728667),(641,15705137307),(662,139102918197276),(663,563013731606028348),(664,1585333595798102089),(665,4722803376016112959510),(666,3615971714397513334806),(667,856684733688636761329962795014),(668,981903480452710471),(669,12322888959833724805134),(670,9298280541413661409480),(671,1288072926284922897),(674,1585337444088873040),(675,2007229),(676,1585337444088872992),(677,1585337444088807456),(678,316946805790526174150630047758),(679,190221619118139),(681,1121520016837714127),(686,1121528814205788361),(687,1884387),(688,1917155),(691,307042983687456028022492430370),(694,132505379938449),(695,91277773661069779199713294),(696,1085491219214500000),(701,8892371089404491858087),(712,8855486620551492485288),(713,1040449725315334286),(716,7627077366491404415415201427030088),(717,136905574064281),(718,14362542103),(729,9150666052579047956630),(731,8855486620552029077654),(738,3367548648892260790728930442054176270729756678),(745,972895731106586825),(747,32340979549720044529565710),(752,986406529988247702),(753,2066283061724913541134),(754,1058459725644046478),(755,1139537714016346311),(759,120410281820243),(760,12322861933837510909966),(761,13429788193594314162220),(768,972895730703859847),(770,9335151511563211866284),(771,123155772473377),(786,98967925956662),(792,1288059731944095769),(794,132505379938511),(804,1558304301049831450),(807,1139547610023198873),(810,8301989711201145553064),(812,139104865837229),(813,4722848401019082522671),(815,11585037196439035723823),(816,129206643695786),(829,1121523865061097589),(831,132503232192566),(835,127008761233542),(836,5111783779247333337862616169144458),(841,138555110064257),(845,9298140883638609731611),(846,3473536),(853,14905550244087023403104),(854,14351864145614343323654),(855,8486466158036507517062),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,1878033483897847834),(863,3449143),(864,128646484713515),(865,3514655),(866,3547451),(867,136355549028477),(868,1711436585998180381),(869,14647165183078376472610),(871,3481873),(872,14794739135668052885538),(873,16624574905800796888285198),(874,3449113),(875,1734183115005916004366),(876,3416349),(877,3514653),(878,5030617005654120920731282910216344),(882,208915598876732),(883,1540279456911474743),(884,14499591248083033849922),(885,3539072),(886,14610402338907670577248),(887,3187043),(888,72845418363038630533013646),(889,229255959691314),(892,2150183023526277184971203076702218),(894,1085485721589465289),(895,1396148323836420134),(898,4722830383870988599310),(900,3547439),(903,65894057876144377401966614),(904,3252579),(905,579425457376132966859451785230),(907,16624574910307145563291670),(910,3547447),(912,9298240006267967209642),(915,4612230986971608399898),(916,6774904233079173723743311811403790),(920,108202661326189092844003375),(924,1008905284121591904),(925,576491542320398358),(926,2028448957264014187361744988487686),(927,1053965464549842987),(928,14647165200672710262850),(929,3252597),(930,14942313105852063088706),(931,15052993570294320398402),(932,3318091),(935,3187019),(937,1085494517279621265),(939,3023183),(942,53199119357155448965939336),(943,3514703),(948,11879637135),(949,80273610948709),(951,3383639),(952,190221619183675),(953,3449175),(955,3514711),(957,8671005660219488985293),(959,3383643),(960,2842911),(963,3514715),(965,1035908187906162790),(967,1540281106246066198),(968,3088737),(969,113253321924623),(970,1139543212648243404),(971,1080944184179867760),(973,702641815480746012),(974,1116991675178483832),(977,409872650027139094),(978,123155504037921),(979,3449191),(980,3357640720776872411162),(983,1053922586415644778),(984,136904298946777),(986,972895730300936330),(987,2973999),(989,3481963),(994,1044962121707233446),(995,76473745650166568704188588),(996,1288077325875019802),(998,981903480452669641),(999,3481969),(1000,32644945196729962531840047),(1001,129758144544970),(1002,70730204155699233122680846),(1003,576527279736946744),(1004,35062464555869065940647974),(1005,3449203),(1007,118211191464086),(1009,129757607059595),(1010,37782879876059936313393181),(1011,10551947481162623344672),(1012,563003285842886688),(1014,38690238458685894813351992),(1015,16712081577),(1016,576509136654090295),(1018,27506272395444807218184214),(1019,563003285842821152),(1021,9335137992516919042255),(1022,3948013102772791754766),(1024,623996742093032377856596467912),(1025,16174915760),(1026,62128917250127),(1027,72846340956976084891738246),(1028,8389599292),(1029,3440768),(1030,576493741612023834),(1031,1288115261442097174),(1032,2842959),(1033,132506990731433),(1034,1117025214175748296),(1038,4612231004014038630429),(1039,1612413468148555814),(1044,8523382168583667310797),(1055,684627416971264024),(1061,1085495617529675945),(1071,12416606359),(1072,2535600817311215543840439949131810),(1086,190221619183645),(1087,14161633480),(1089,80273610948662),(1091,80273610948666),(1092,38690090862199362336251929),(1094,927840490828922958),(1095,109411771653779054783848495),(1096,139103322120337),(1098,981864992377716826),(1100,1121528813467205789),(1101,8486515704233438339277),(1102,38689205305894383684870173),(1104,4169446095851568209937),(1106,2914918868503589240846),(1108,119861331779730),(1110,1135006073687965820),(1112,1558295504352665629),(1113,8523368657784717525126),(1114,116009685147786),(1115,537328847096122237376208683148),(1116,1013428127618662560),(1118,9150666051479267893455),(1119,136904768684193),(1120,1085495067773894856),(1122,100953275899579284265820174),(1123,1013428126947156118),(1127,76171514199765411257778348),(1138,1008923972396064826),(1148,76171182140359338062487722),(1154,1139534415212978377),(1164,1134992876125462556),(1166,127558852329543),(1170,4193041052453414041352769845756149384232763439),(1199,1008885488952279089),(1200,14351864157160289263626),(1201,1414199006430904349),(1202,8523368657785053659340),(1203,1777873),(1204,113813011112078),(1205,1360113478899417105),(1206,3383583),(1207,1400645875545718798),(1208,2941231),(1209,118207567044679),(1210,127008694263965),(1211,94017909022854),(1212,15200693644017212915800),(1213,3449209),(1214,123151745507355),(1215,119311441690777),(1216,1288072926284955665),(1217,126458467762203),(1218,119861197545673),(1219,16443343048),(1220,3383424),(1221,9187564039926302974112),(1222,8634058125577939419334),(1223,576527280542253112),(1224,117657945194519),(1225,1288079525166710798),(1226,576514084523606048),(1227,3481959),(1228,576519583088295974),(1229,544999334170386520),(1230,9298276037806114144312),(1231,972895730972352647),(1232,119311240405195),(1233,977397681265098894),(1234,129207784521866),(1235,4722875446807444709393),(1236,116562259992721),(1237,3547423),(1238,238046415110158),(1239,11142297321521979711530),(1240,3506304),(1241,3209985700644520198170),(1242,1058470171206344843),(1243,968386083560824967),(1244,7489787969322870849561),(1245,32644945066119525420056590),(1246,11142315338119512449038),(1247,8043712770668483002454),(1248,1013423728900579470),(1249,118211527385238),(1250,136904298856605),(1251,1771099123350495248398),(1252,9187491975185640456349),(1253,1139543212648366288),(1254,1040450824424702118),(1255,1121523864993988761),(1256,1139543212648317130),(1257,1121520012542247048),(1258,1013424278857842841),(1259,1085491219751624864),(1260,3514721),(1261,3481935),(1262,1085491219751575712),(1263,24181431311148993462222862),(1264,9298240005718076661856),(1265,707150362641645626),(1266,2842939),(1267,3416379),(1268,2580767),(1269,1134987379708313724),(1270,1008886590141939808),(1271,594245071879327059109264850984),(1272,123709756678351),(1273,1139534415280070816),(1274,1040449725382910154),(1275,139103322185881),(1276,1139534414675706009),(1277,16980385992),(1278,3481903),(1279,1396217593001721878),(1280,123709286916303),(1281,190221619224605),(1282,26599578134316626766872598),(1283,23878351220449002249256985),(1284,1292580927314640918),(1285,3247018808625516986390),(1286,8855419053355559501905),(1287,2547999),(1288,1292565532339650582),(1289,1080977166776803382),(1290,1121523315976560841),(1291,4722830383871055749134),(1292,9335038907827156017351),(1293,1396148323769171990),(1294,1117015867252219958),(1295,3416445),(1296,9187451414198067822728),(1297,1121530462063755417),(1298,297135834677144667480610062360),(1299,123709555286161),(1300,14315123807345938333762),(1301,188574029463602),(1302,657601420891447347),(1303,18136064257745605194104854),(1304,1414163272303042586),(1305,132506252435665),(1306,3383631),(1307,1139539912234213546),(1308,139104395993297),(1309,3416411),(1310,2842967),(1311,36572035410388215885144078),(1312,968388282987126926),(1313,9298172437973059895374),(1314,1013424823445880886),(1315,2744607),(1316,2951834874649145196561),(1317,1121520016166224029),(1318,138555109933185),(1319,136355549806721),(1320,1139543210634641553),(1321,136354475286582),(1322,1135039057694302232),(1323,123708951339206),(1324,262473514573395310948597170186),(1325,3247018808625516978190),(1326,1013428677374058641),(1327,1013428676904296593),(1328,13208413754460270542886),(1329,2066283055127843782678),(1330,130306356682952),(1331,1040455773166624934),(1332,986402131404865678),(1333,1040449725651321031),(1334,1117019166458519654),(1335,1771099121151471960078),(1336,118211795427475),(1337,65289927079803932852248712),(1338,9150670557827942449320),(1339,126454307012635),(1340,70370891841550),(1341,13651712112013326565426),(1342,936862535436583047),(1343,1139543212648112304),(1344,129206173802669),(1345,1135039063399211180),(1346,981903480452702406),(1347,94905289007684416478355482),(1348,132502963200105),(1349,9298280541963685331113),(1350,68727597629496),(1351,1035947767102824487),(1352,1012721393541574235948188811274),(1353,1292565532004139034),(1354,113812742193233),(1355,11179190810219624415279),(1356,16926990841658739207225358),(1357,9150269686874108518416),(1358,3122240455364105195389349438561857214248787978),(1359,14942159963120948363279),(1360,3416435),(1361,1670866251771428886),(1362,4280086008654115258390),(1363,1040455773166624902),(1364,1117024662808698958),(1365,11142315338119445266446),(1366,113652604392412726822567977),(1367,455612715245090992391564951686),(1368,2941243),(1369,936862532081139847),(1370,1666400589724663858),(1371,1364623676401967146),(1372,1040451375187288265),(1373,1117024664687747178),(1374,1396148323836420118),(1375,136355146301483),(1376,11544125583),(1377,1121516168412782793),(1378,1414162722278686746),(1379,1855553421731037216),(1380,128658363957319),(1381,1058466322848465038),(1382,72846488503903778604712080),(1383,129207784038539),(1384,113643749955255696299327544),(1385,1085484072322023622),(1386,702640709861343247),(1387,128649974472755),(1388,1008926727349207068),(1389,1080943079298834479),(1390,1666385743700254775),(1391,16980336840),(1392,1040450275608019079),(1393,1121524407836917814),(1394,13651113082135461191735),(1395,129206173646957),(1396,1049431081818857606),(1397,3416427),(1398,123154966257689),(1399,1711436585998622827),(1400,136904298930333),(1401,1085497268072218825),(1402,1117024663614005338),(1403,1139543212648243401),(1404,1135043459364593742),(1405,1058466323049865370),(1406,576487143736950822),(1407,2535600816102142132265419658395682),(1408,940939013525417482114432458781),(1409,1040449725315760270),(1410,114363102093451),(1411,123709756743880),(1412,14564294856),(1413,968388282987135177),(1414,118211594494102),(1415,1117015866715676750),(1416,123709622509772),(1417,968387729405624455),(1418,136904298930380),(1419,119311240364231),(1420,2974031),(1421,27505239328232134907527185),(1422,1135044010866049236),(1423,15101288648),(1424,113643749955257344492765209),(1425,14631461010),(1426,9187577558973267247304),(1427,1085491219147604166),(1428,576504186167099414),(1429,6383294111765882896523),(1430,1117015867252219962),(1431,132506252378321),(1432,128107333427404),(1433,123709555318944),(1434,4564077006535383658608659358941318),(1435,136905573728361),(1436,14020102025498287628317),(1437,3247018808625516986393),(1438,1058466322915647686),(1439,136905573990569),(1440,9664118799),(1441,4722911480553876881456),(1442,1288061931168702478),(1443,12322934001327489499150),(1444,810742502202146832),(1445,576519582283087951),(1446,70375254458400),(1447,70374851756058),(1448,4169319985712596197393),(1449,9187564034978970435768),(1450,2028466290842674116885172300431366),(1451,127007620407462),(1452,1292566082363932698),(1453,1121520016703504534),(1454,2066283061724913516558),(1455,138554371817644),(1456,132506990739625),(1457,9150593965844059193473),(1458,109412682498185),(1459,1121528813870252208),(1460,1135030261869674529),(1461,132502963167313),(1462,118211594018951),(1463,1135039612953886928),(1464,1121520016233332893),(1465,1288061931168702486),(1466,64987548258139110620332170),(1467,85772108693537),(1468,8523382168583599734931),(1469,9150639026026702135339),(1470,1117015867520983130),(1471,900821639964467334),(1472,262466865186225991416331452422),(1473,1612347497450889254),(1474,1292563883072307222),(1475,136347831410742),(1476,1139547610023592096),(1477,12987052816778052313120),(1478,1139540462124204220),(1479,13060772240176380764199),(1480,576493741612089370),(1481,3408000),(1482,70377133736044),(1483,55616491349509745386070151),(1484,139103322103961),(1485,15089733922307694616582),(1486,576493191252230170),(1487,118761685926023),(1488,114363102478471),(1489,1666456664481947703),(1490,10469425179),(1491,65894427130827613953769618),(1492,8892389113150192607367),(1493,1950088878576943126),(1494,8486475169637500305608),(1495,1117024664419311718),(1496,71032878391039350506381512),(1497,1058466322848104590),(1498,9150233649832362909775),(1499,136904768684245),(1500,108202698242195238399959087),(1501,8080642289268698595479),(1502,1121523315976634537),(1503,15200693639617891115040),(1504,1414180314800414770),(1505,136904701575337),(1506,129758143275051),(1507,11585037213481465954351),(1508,14942272563556993163270),(1509,15101132957),(1510,9150666051479267508390),(1511,123709354016928),(1512,7302553858654636807934968194465862),(1513,139103859122393),(1514,98967590600758),(1515,129208052957354),(1516,8671005666816961405067),(1517,1396163716999209010),(1518,103915124400182),(1519,9335174029561080512725),(1520,8707921672962785788108),(1521,103371422700298189270614038),(1522,777502516148493557004636192815),(1523,262474119626695491017844785186),(1524,14020102025496609914931),(1525,1040450275608510671),(1526,1121528814205984976),(1527,13355924648408021327914),(1528,2974055),(1529,1558298803491651610),(1530,1612416766884765734),(1531,1612416766616059942),(1532,101716369547318),(1533,86447494243329625943932975),(1534,70370891874326),(1535,1040448076048335047),(1536,2951834874648943869969),(1537,8486479672687237652682),(1538,118211593576471),(1539,623996741022914030708003848340),(1540,576504185160417297),(1541,132506923614413),(1542,1666395640378908759),(1543,1504246261309030447),(1544,12987084341975443939360),(1545,1035926881885814886),(1546,1292577078822617102),(1547,127008760782983),(1548,139103322185943),(1549,1139547061341741282),(1550,12766687180113255784481),(1551,827016490278240978391219650574),(1552,123615100178949695544049670),(1553,968388282986668167),(1554,128658363768967),(1555,534854176828936409132123234440),(1556,2068998919981883390543564107759622),(1557,1771099123350495215633),(1558,11142090152090762821673),(1559,1080977169931051089),(1560,927827295346475041),(1561,124806650757288),(1562,98967590600871),(1563,132506990542953),(1564,14462706768234112671750),(1565,138554573062273),(1566,986405979695562898),(1567,9335137998014946812064),(1568,1288072927291637782),(1569,138554908508349),(1570,138554908500148),(1571,1035951066040360999),(1572,247607957310063223079140941863),(1573,16980181149),(1574,1044962122311327951),(1575,1612347497450889286),(1576,9298244509316563935374),(1577,1121528813870399654),(1578,132506990485680),(1579,70427898814747242860322966),(1580,11585118260682304167978),(1581,132506722107537),(1582,123709085573277),(1583,1013428677307007133),(1584,1040450824827379878),(1585,1139547610023583904),(1586,1540281106246066201),(1587,1139537714418933959),(1588,13577366650333038387277),(1589,1013424279059169433),(1590,981903480452710598),(1591,136903694917813),(1592,136903762043084),(1593,16616688715103144019930474951534026758),(1594,1508776250423509024),(1595,65288783422205408773849233),(1596,113643749955257346237980728),(1597,222108463186019),(1598,1085496717980950733),(1599,103915124400267),(1600,129207784546474),(1601,113259361722383),(1602,111225898279992691517685777),(1603,386577385510921004679042050606237191643142),(1604,1085470876638642321),(1605,8043753311868605309129),(1606,9187564045425672847533),(1607,138555110105305),(1608,9298244509318174605513),(1609,62871706577752443885592712),(1610,103364830896177),(1611,118761684885527),(1612,203426094538802),(1613,113260167282715),(1614,9335137998015014060238),(1615,14698479773),(1616,131951865233435),(1617,1085496717980573866),(1618,3209985700644520198158),(1619,13651712112014400438322),(1620,70375254392864),(1621,118211594518678),(1622,10552519480646496944142),(1623,1121523315238314134),(1624,72544182901655031775617067),(1625,136905572950073),(1626,98967590600762),(1627,1121523866068074712),(1628,9298244509318241452204),(1629,8080646800015084404883),(1630,127008760971335),(1631,9335169524304802873450),(1632,9298280541962477666508),(1633,1008921229322158224),(1634,1085495068646342832),(1635,136903761952921),(1636,1135044011470151896),(1637,16443400371),(1638,1135044011470029001),(1639,65288967957200140548382856),(1640,136904768684185),(1641,7545972555182002948027001006882866),(1642,128658431598758),(1643,1080983767806246939),(1644,136901614207111),(1645,76170628652458287555674268),(1646,927798153926205494),(1647,126451018653750),(1648,138553096478876),(1649,972895731106119826),(1650,123709286916241),(1651,65289410570967669760229521),(1652,7969898747490334834833),(1653,123709555343505),(1654,9298244509318174744777),(1655,103365435777184),(1656,1121528814205984944),(1657,231453774987314),(1658,136905372663977),(1659,1139544862318485692),(1660,1035907082286850064),(1661,1117010365533331514),(1662,576510784042172438),(1663,66526963753040),(1664,1117024664621359272),(1665,13355929156955920621615),(1666,255041945181199821217651351566),(1667,1121524415823773900),(1668,1058466322915647630),(1669,1116976276444995642),(1670,1117024664621293736),(1671,503638508511075218679651362702857299361826),(1672,1080981022584717456),(1673,1135030265225158734),(1674,8634085150470546735193),(1675,134704805863570),(1676,1080949682677350433),(1677,1013428676904353929),(1678,136904298930253),(1679,1139537714485706909),(1680,65289927187896921448718471),(1681,1085491218744606873),(1682,1085491219280551951),(1683,12618117932005862875158),(1684,569498362565343814608765706272),(1685,132506722099345),(1686,136903225057464),(1687,14564286663),(1688,119310971953294),(1689,9298240006267967250602),(1690,123709622034585),(1691,129206173384803),(1692,1035946126091075784),(1693,810742502202212376),(1694,1053941280395296874),(1695,1693423836756484184),(1696,1035941169227751463),(1697,132506990739641),(1698,3039519),(1699,9335137981520594567344),(1700,119857236893723),(1701,1288061932712206361),(1702,1080990361922691111),(1703,157787704016946),(1704,563012083009732650),(1705,1396163716999208998),(1706,103365905481785),(1707,1121528813870317752),(1708,21270183481367067735327128900281384994),(1709,119861129461783),(1710,1819518574713471015),(1711,1008919572671488015),(1712,157786026164253),(1713,2213875024314650247182),(1714,74962440806199844895621327),(1715,79170139275279),(1716,91282533492991351870316558),(1717,1288082823701569558),(1718,4722803382066446860314),(1719,86446239810682816666394656),(1720,123617129618052973334986786),(1721,134702188298408),(1722,1914089222441812010),(1723,1040450275608486038),(1724,1085487920612253835),(1725,14351864159359312551942),(1726,1121530463808970936),(1727,14631002247),(1728,72846304049984285953097870),(1729,1085497267669303441),(1730,6107349019),(1731,1013428677307007121),(1732,123709085163665),(1733,1013428674152865937),(1734,123705595469969),(1735,1139547609419653304),(1736,1396207703839662130),(1737,959354691829022856),(1738,810742502202245148),(1739,576514084456103961),(1740,1013428677642551441),(1741,1080962878159519856),(1742,37782510941179011878092822),(1743,13651032017342168522807),(1744,9298244509318241558704),(1745,6493974569610265067601),(1746,981868291314892833),(1747,576493741612130330),(1748,13872496542763753201720),(1749,1292566082364039194),(1750,98967926169768),(1751,132505043869801),(1752,1121512869475221688),(1753,11437526291494759424041),(1754,67133518578305132504567109716080394274),(1755,767614100285683728870908674075),(1756,85768417001505),(1757,13208350699117684908079),(1758,16980517037),(1759,1053910490579599466),(1760,86446830160536372779540512),(1761,1080987065535692849),(1762,94909975115782900746747951),(1763,79171347234849),(1764,4722911480553876947000),(1765,1080992560945946667),(1766,131953543487632),(1767,113253590360079),(1768,8855364976073895190575),(1769,10551893426970166534161),(1770,8043483048051938164750),(1771,927820694585720865),(1772,1008892084880678937),(1773,85771570864144),(1774,8855139796090580492315),(1775,8670956114573656211590),(1776,576529479565713515),(1777,981883686357368922),(1778,85772108308513),(1779,1139543212648358057),(1780,136354072559643),(1781,79168729899023),(1782,98967925956720),(1783,10552519480646496944150),(1784,101166680875153),(1785,1058470171944542346),(1786,981888633891168346),(1787,7600761190282103619606),(1788,1139543212648317100),(1789,7563930766829495091339),(1790,138553095847963),(1791,100949475365906288218857486),(1792,10552519474048621871126),(1793,10552519508133482332182),(1794,1135035757279698987),(1795,1288061930967343126),(1796,8523373161384681005198),(1797,1135039612953878697),(1798,6789194545029046280331),(1799,76169115848285464615452828),(1800,119850659979291),(1801,119857236885531),(1802,8486515702584237998280),(1803,1418677315478700049),(1804,1616822506151526422),(1805,963853889651286074),(1806,9150512881256066572303),(1807,1134992876326101017),(1808,1080949679992348697),(1809,8264992619920727711840),(1810,1932092624492609558),(1811,100949475365900790123339790),(1812,8855473062466562695215),(1813,15052930516600733884422),(1814,55616380669045303061651592),(1815,56825306493165181198278796),(1816,24830951459),(1817,8670956116774760267930),(1818,69518843086589820649463840),(1819,1058466322848006279),(1820,31131869222130632009891854),(1821,157786026164250),(1822,136905372737755),(1823,7711567773113227837576),(1824,435803256506617749804300730504),(1825,2351232),(1826,936862535571259531),(1827,70370489188366),(1828,50180385245266858240042181398203031566),(1829,76171514195249168723312784),(1830,1049465170840576134),(1831,1058466323519627465),(1832,11585483105583132950578),(1833,8302021239699354034383),(1834,4722848400468722704410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209567 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25aa6cbc6a91b2d 0x2c8c24f496b84f2 0x204640883ec9caf 0x2c8272cc75707d9) (w 0x11545a74b218c82 0x282650481a09cb7 0x26ca72eca7f13f5 0x13f272fc29902be)) (q (w 0x10546004e6188aa 0x313e4cb8c4e9803 0xf12210c11d0841 0x305429f43c587aa) (w 0x319c4c64c15812a 0xd245f6877a98cf 0x1a622aec55d0c6a 0x1e1c324466f8cde))) (q (q (w 0x7ec14c87d88ef7 0x92c12283048fb3 0x92e14c8a04848b 0xfb2502c4550921) (w 0x27744fd4a47948e 0x398e2ad87d897db 0x178a732cb2f0c4d 0x24c0ce4e678532)) (q (w 0x23b450b88c89cd3 0xf545d04d699ad2 0x39ae22a84f89743 0x39b66f7880f11cd) (w 0x2e32737c1671b4d 0xf4c5f04e718bea 0x3fc0ab4be18b9e 0x39d63e7869c9ce7)))) (q (q (q (w 0x124273bc6a11229 0x1ca41f64e798eee 0x1bce3798b928e53 0x6825a5c4551695) (w 0xfa42484e7b8142 0x18c21f4c4fd0342 0x10bc3154e7d82c2 0x3a066918bca9cff)) (q (w 0x34c0c28029029d 0x18b20c2c03d01aa 0x10d406a4e838b46 0x1eec34e4e85810e) (w 0x3a2614d82d89d0f 0xffc20083b117fd 0x106c2a543b19352 0x297e2728a5e97ff))) (q (q (w 0x7b43e34e8b93f6 0x146c2d08cc48f8f 0x6ec7404e8d93f6 0x3a3e3af89b09d03) (w 0x16062c087690801 0x6823b4c39d07d9 0x198c5724e919ab6 0x1c7408e86e7157a)) (q (w 0x1e0c3ed87730f12 0x374c431466388aa 0x68c0e481c11042 0x1e261ea83fa8f07) (w 0x9ac1368cb115b5 0x11bc02c873c9ba7 0x35b4458854f01b6 0x1b0c0ce80130f0e))))) (q (q (q (q (w 0xe040af8bfd1362 0xeaa39ecca9169a 0x12bc3a34e938796 0x2b4446b4e958952) (w 0x26c2568c8dd0d4a 0x3a5e1a98e259c4a 0x2e5274cc80911b9 0x2844614e9b8c82)) (q (w 0x100469785569d3b 0x3a744888d2f87fe 0x24c4614e9d811e 0x101474e81c9106a) (w 0x148c5b886929d3b 0x2c7c27186929d3f 0x30643494ea18a1a 0xd2c52d4ea389a6))) (q (q (w 0x2c5442b8d1914ae 0xfea52bc4a709ce 0x2e641c488571372 0x248452b869313f6) (w 0x3a8c43b892f19ae 0x26e62ab8e9f1d42 0x14344978cd709f5 0x335e36f8a3b14af)) (q (w 0x388452d819f07ce 0x101474e89b91222 0x256425b81110d26 0x27ea4dcc4051d3e) (w 0x215c202869313aa 0x346423b49b99372 0x256c2ab8ea109ce 0x120c2028e9d1712)))) (q (q (q (w 0x10144dc8b711372 0x26e6751855688ef 0x10144dc84771241 0xf2c4f744779276) (w 0x4d40308381097a 0x1b5418780b30706 0x1b8c6398d630332 0xa5c0f98c490dc2)) (q (w 0x298c0fc8b73051e 0x3284172810f147e 0x23fc46d88c311e2 0x256443b89451146) (w 0x20d40e081a31d3a 0x11dc0e388570392 0x335c0ce40619276 0x68c0e0887702ba))) (q (q (w 0x2ce49d84771d3a 0xec01c820f0169 0xc5418b80fb13de 0x228c47f818302fe) (w 0xc4c4784039928a 0x68c05ac1830077 0x1dc0ae81c110ee 0x72441a81c110ee)) (q (w 0x1dc059895a80ef 0x5740ce86df0db2 0x70443b81a31d3a 0x296a03bc93b08ee) (w 0x256a059c38106f6 0x1b7c51d81c114ae 0x11dc74e81a3033a 0x12b409841359276)))))) (q (q (q (q (q (w 0xec0c0415d8222 0x70443b803b81f6 0x1b7c36c81c710ae 0xc5674e81a3033a) (w 0x169435c83571299 0x2c7c098867d01ee 0x2a7449780b105b6 0x128c08384fb0072)) (q (w 0x228c49084c709a6 0x70443b81c9106a 0x1dc32e81c710ae 0x1b5436f8a3b0db2) (w 0x67437186cf0dc2 0xd2c1a0877d0e8e 0x1ba43b2841d114a 0x23fc0308135062a))) (q (q (w 0x3a7423b81a3128a 0x169458f43179276 0xb6c43e867d125e 0x4c409784a7090a) (w 0x2c40bf412f8222 0x307c35680f7025e 0xf94452831706aa 0x1ba45148765083a)) (q (w 0x20d44a288a311fe 0x215c0e088770392 0x28ec36c8077038e 0x276c37086d50dbe) (w 0x3a740d1819d0dc6 0x11dc0308135062a 0x13ec49740779276 0x1b7c51d8379163e)))) (q (q (q (w 0xf4405a40b1833a 0x1b6409a80b100ee 0x68c74e819d0dbe 0x24ec23b81c110ee) (w 0xdc07d815c80ef 0x1d8c3b386ad0e82 0x70465080768163 0x328203bc93b08ee)) (q (w 0x2d649d84770382 0x7ec48883e70ae9 0x236c4618591129a 0x22fc2c485b10b4a) (w 0x1b843d38077073a 0x3a740d180b5033a 0x24ec03084e308ee 0x4be2698e1481f7))) (q (q (w 0xebc3d6855b17a1 0x282425684550dd2 0x4bc49081111676 0x23fc1f2840f07ce) (w 0x215c0e48835128a 0xf2c030865d038e 0x67437087a700ee 0x11dc74e81a3016a)) (q (w 0x4be4a680fb1276 0x1074058845710f9 0x27ec29e40b18166 0x3a4c058892109a6) (w 0x251445188ff025e 0x70443b81c9106a 0xf2c03081c710ae 0x1b5436f8a3b00ee))))) (q (q (q (q (w 0x68c05a819d0dc2 0x3ec49d84771d3a 0x24444fa8920825f 0x4d6202840f0166) (w 0x3a4c4fa80b11241 0x251445188ff1222 0x21dc0e48835080a 0xe740e388570382)) (q (w 0x1b7c51d80770796 0x2d40ce86e10daa 0x24ec23b8e9d0346 0x115449040b1825e) (w 0x57458f892e82bb 0x24ec49081111412 0x82c07c89ee82bb 0xe454e813100f2))) (q (q (w 0x7c1a0877d098e 0x14dc228810d006e 0x27ec497895b09f2 0xf9c0ae8483163e) (w 0x3ec09781350162 0x20d44a288a311fe 0x215c0e088770392 0xe74030865d038e)) (q (w 0x28ec36c80770796 0x1b3c37086d50dbe 0x68c05a819d0dc6 0x7e49d84771d3a) (w 0x4d401bc03b0e81 0x72441a894511fe 0x71c42b81c110ee 0x1b6403b83cb073a)))) (q (q (q (w 0x68c05a819d0dbe 0x1d4449d84771d3a 0x18432e87490d56 0x23fc20780368073) (w 0x1b7c36c8877128a 0x14f201bce9d033a 0xde4059892109a6 0x1a0401c8037083a)) (q (w 0x1d243a786ab0ec6 0x7040e488350ea2 0x18432e81c710ae 0x68c05a80770796) (w 0xde49d84771d3a 0x17c46d8ac511e1 0x1b7c4f38037003e 0x68c03b80b5033a))) (q (q (w 0x7e49d8e9d08ee 0x2f401081490099 0xe6c2c28401042e 0x16941b185570cfa) (w 0xf342b3403789c6 0xee74385ca8073 0x1360558d5b091d 0x219203bc4e5067d)) (q (w 0x361a03cc86d0a9e 0x297c583407780ee 0x1ddc02640b19b0e 0xfec1a581631362) (w 0x13542738693085a 0x2c41448d87094e 0x23c203bc9f900ee 0x2022058c92f02e2))))))) (q (q (q (q (q (q (w 0x1a5c5af40b38612 0x2eac37540b584b2 0x3e63428638817b 0x39f207dc2991739) (w 0x27a44b1410d9ac2 0x4c614c8d4b025f 0x68209ac6a11361 0x258c0af814993d2)) (q (w 0x5fe2fb855c82bb 0x23218ac55f1835 0x18e06980d500c6 0x186a17dc3bd05f5) (w 0x43c67e43179cb2 0xdee0db8ce686af 0x26da1c1c51d087d 0x8a44ef43cb8686))) (q (q (w 0x103e04989c687a3 0x2c2220ec04702ad 0x10fe0a68151072e 0x11de2b686350151) (w 0x19dc3288b170cf9 0x131e05083f0895b 0x128a272c09314dd 0xfc066453d89b6)) (q (w 0x15760e180d4807f 0x12322c8c96702e5 0x6b442946ab9456 0xd4c50246d5926e) (w 0x28042a98bde8dd3 0x143428f83c68aa7 0x22a468b86788e93 0x1d8e26e8d8e8e9f)))) (q (q (q (w 0x8f6617823d1275 0x124a3b2cc2b1061 0x2d1443d47678426 0x4440cf477d91ea) (w 0x229672189928f5b 0x20b44af87a509c9 0x2dec35388e89153 0xe7c68948c3957e)) (q (w 0x10541f74921961e 0x26e64e488cc936f 0x1002357c0030d5d 0x23c24e4c40307a6) (w 0x27560d1887716e6 0x27be49d895f14dd 0x1eb2097c12f16e5 0x206441d886b0126))) (q (q (w 0x366c352879c8f5b 0x281673b89109033 0x28263ce869f1159 0x1192515cb450f59) (w 0x2642232c0931536 0x20da4c8c19f1456 0x103a515c82d0d4e 0x14343fd440f82be)) (q (w 0x1a7c48947fb93e6 0x212e4258cc494af 0x152252dc34515bd 0x14543ef4a9b8962) (w 0x2a7611486d68fbf 0xcd2583c9ab0341 0xda587c28305e2 0x70c5874037884a))))) (q (q (q (q (w 0x2c5e3548bfe961f 0x2efa590c69f1641 0x71403b4b3b8d52 0x2dee1a28d3880ef) (w 0x61240ac3431029 0x1a846f04185836e 0x2eae3518b4c836f 0x1325a1c6a51685)) (q (w 0xd141c1404d8906 0x1eb65bb87ac8707 0x2492344c3d30d11 0x1a8c2a549258d3e) (w 0x2f463528dc8977f 0x3a6a2a6c6a90a99 0x10ac2184bff8d3e 0x306e0d68d968863))) (q (q (w 0x1a1c1c3470705 0x308a60fc2f105d6 0x38243da4c239352 0x299c60b836b0006) (w 0x29941ff47b5954e 0x1edc1364a6592d2 0x2ed40304c2f8b92 0x21e40af88f280c3)) (q (w 0x20d25dacca10d4a 0x24ca639c8370d4a 0x20da662c9310d3e 0x23d266bc8390d3e) (w 0x13ea673c8f30d3e 0x1a7c43c48119022 0x1a6e66281670d36 0x20ac4978e271255)))) (q (q (q (w 0x1a9443b4917922e 0x35247084d1790f2 0x23c435288f29a73 0x5c40a48bc09ab7) (w 0x21ec35088768293 0x1a403684f09783 0x37946ec884e80db 0x13e43c0819c89e3)) (q (w 0x213408788d08f03 0xb94087873a9ac3 0x13a6c7c84f127a 0x54e0a981510386) (w 0x238a6cbc2e5131d 0x234a6e4c90702e2 0xb944984d8f9b1e 0x32b4709819c9bb3))) (q (q (w 0x213c0878bfc9bc3 0x6bc3fb4e1191a6 0x32a23fbc907104e 0x1102710c1af0826) (w 0x18b42ff856d070e 0x1b0c0ce4e438c52 0x2c6658c83ec9cb3 0x233447183571091)) (q (w 0x4847164e77920e 0x39f605089109c5b 0x94e2e782530bb1 0xc1a743c34b0ae9) (w 0x115414c84fd13ca 0x3a4e08e88d693cb 0x95a74dc04b184d 0x259c4604e9d867e)))))) (q (q (q (q (q (w 0x2c5433e48c188f6 0x3a8620888f09d3f 0x122c3738cdd1d25 0x391437e448b891a) (w 0x2dc237ec3610c6a 0x10f41c14cdd9b12 0xe0e29088b919ca 0xe0c290842d1171)) (q (w 0x362607582a68707 0x11d45008e4513e9 0x3322722c36b17d6 0x2072749c59f1182) (w 0x176c3f6481d8532 0x1fb6316862b0b12 0x3a8e26989d71c29 0x15be641856f07dd))) (q (q (w 0x162c29d87570c39 0x27e64fc8b768eaf 0xcd2752c1a71b29 0x3a94753c31f05d6) (w 0x27ea752cb770516 0x7ac17884df1d36 0x3a6e28f851b0a46 0xa2c7528ea71691)) (q (w 0x346c6134ea596ee 0x3a9e4c288b89a37 0x3aa64fd850d0a3e 0x20844188d05104d) (w 0x345c3ab88789d57 0x1d5e0d3887710e6 0x3aac3ab81a710d1 0x10142ab47579906)))) (q (q (q (w 0x121c5688a449d57 0x3a440d08771023a 0x2b6c4d58a3b12f6 0x1d643ad85571bba) (w 0x3744714853b0ec2 0x3aa40b18eab0eae 0x27ec68d82db05ea 0x3a6c75281ed09be)) (q (w 0x2ddc4fc80dd1906 0x147c28d85230d02 0x9e468247578a1a 0x228446c49f9812e) (w 0x228646d88631042 0x44c14c8aa315c9 0x291641d886d10c6 0x1e8a551ce5f11a1))) (q (q (w 0x29145518ad188aa 0x22c451e8490948b 0xe941f64aa388aa 0x554160814e95cb) (w 0x5840b888648583 0x346e6a48e129a0b 0x377641981a710e9 0x126141804900c5)) (q (w 0x2082031ce3b0335 0x47436188cd1302 0x2032709cbfd1362 0xd2c6074e298466) (w 0x1af635e86de9c77 0x2342703ca111c0d 0x9e44ac4d859b0a 0x21e44cd88729d23))))) (q (q (q (q (w 0x2c4455c4ea590ee 0x3aae0e38d229d53 0x367a756c3751781 0x2a8418384fd0b86) (w 0x115436f89e71476 0x21d44368d1b1cda 0x218a2e1c8650532 0x28f44584eaf85ca)) (q (w 0x20ea458c4550f1e 0x268c6414eaf9d5e 0xf745b34eb1811e 0xd1c0bf43dd99e2) (w 0x23bc2ad88ec82ff 0x337e66f88d89d67 0x26ba75ac4b11329 0x14543ca4eb78466))) (q (q (w 0x11ec72783488f2b 0x3ae63af83f09c9f 0x2c7a11dc6fb0475 0x162c6dd4a5f94be) (w 0x2ba61128ae89d77 0x198e22a86630ee1 0x20224e5ce711395 0x39d430e4ebd8626)) (q (w 0x16e41ca89d69ceb 0x303448d45b58b6a 0x246e2b485631252 0x2162606c0931069) (w 0x248e491893118ca 0x2e82632c3b31349 0x1ddc2464ba187b6 0x2ace0148ab2891b)))) (q (q (q (w 0x9721ebc63507ad 0x36fa12ec08907c2 0x18ba75fc6a70d46 0x16ea760c3db07c2) (w 0x2ffa761c399044a 0x26243c685450c1e 0xc446b888628c1f 0x35c642e887110ca)) (q (w 0x165c57f82ab1b69 0x1904352866718f2 0x1d1c3a28d710bd6 0x20245ff87db0bd2) (w 0x219c42e88711016 0x165e32081b70d4a 0x12e425f89890fd6 0x35c643788790d4a))) (q (q (w 0x35c44c4860f12f1 0x21e432086a510de 0x142c4bf89648c1f 0x1144227886d10d6) (w 0x1e840f783a90896 0x17ac57f86bb08da 0x21c44048bff055e 0x6dc352886710ba)) (q (w 0x19941098eaf0c82 0x19044cd86a50cd2 0x11444c487ea88a3 0x183c352860b1d4a) (w 0x1fd2228c8790c82 0x71c19a47f585b6 0x199c30e82db04de 0x13142ca83811076)))))))) (q (q (q (q (q (q (q (w 0x18721c0c3090d4a 0x7bc2c58c79192a 0x101455686b50dde 0x1a9442e88710aae) (w 0x1bcc1d482ab038e 0x165c25e846f1076 0x1fac18485eb0702 0x26244048bff0f96)) (q (w 0x1a940db8451094e 0x6de30788790c82 0x1742155c36b0b09 0x28f427c438191f2) (w 0x92e22a824a88a3 0x2a9c1c2802f1625 0x27241a444bd94ce 0x13e62e98bac898b))) (q (q (w 0x32262c36b0989 0xea22cac31d0642 0x2d543cf864703de 0x165e1d383a50d6e) (w 0xe0a2e9cbb719b5 0xb945034383837e 0x183e51988b88bd7 0x2e12377c10f1855)) (q (w 0x23e6087863105ca 0x30aa4b2c1a71cd1 0x348c58f497984f2 0x142c4c58b1e9393) (w 0x27f4724840e9317 0x37ca51ecb450dc6 0x43c6204aad85f6 0x361c03b859095ff)))) (q (q (q (w 0x36c27e4077838a 0x26c43c3816b17fa 0x716114819881b7 0x141c1ce8c7507d9) (w 0x6744b68ac696ab 0x2fca563cb5502b2 0xb9416b4b55873a 0x258c4f48b44970b)) (q (w 0x15ee2bd8400976f 0xfa253fca7f1ce1 0x12ea1f4c457022e 0x29fc0b244579842) (w 0x391430088b282cb 0x12ee58888b90886 0x1644459c9dd1795 0x10ac62984ee94ff))) (q (q (w 0x314e0e38c6a9843 0x682635c1ab0a7d 0x114c31e4c7582e2 0x1f0c3568741052a) (w 0x18442f985670f82 0x16400b82490422 0x2e0c1368afd06fe 0x1a744cb86eb0e12)) (q (w 0xec1e68b931542 0x3af441d42498ab6 0x134c42c84d11796 0xa5660c885b108a) (w 0x20ec229c1c11165 0x1fe414a868d0626 0x216442d869f1312 0x216442d8641108a))))) (q (q (q (q (w 0x17ce1a286fc8acf 0x159c14a8ccd1c29 0x1d041ba89d68e83 0x159a3a0c2950ace) (w 0x159e14a87411992 0xe2c1b4880717d9 0xa5428689fb18da 0x1d062b3851b0ace)) (q (w 0x27ea3e0c50d0acd 0x1d043e087c39572 0x338a2b3c2950ace 0x231429f474188d2) (w 0x241422147c1812a 0x39ba459c3db1c96 0x213442d86a10626 0xe0c58f89fb1076))) (q (q (w 0x210c14a88b3144e 0x23162b38857108a 0x143442d86a11c8d 0x41c2258771109a) (w 0xd2c51d84a30936 0x57c5a28a490dbe 0x20ec40b8415012a 0x155c4e281a30392)) (q (w 0x215c14a8849118a 0x2e42462c8450ace 0x1f32482c6a10626 0x241442d89fb0a1a) (w 0x210c2b388570532 0x20ec14a815f118a 0x23142608845138a 0x33f442647cd8ace)))) (q (q (q (w 0x12ec083845f0346 0x107c2168d7717d6 0x211414a84251402 0x21642b388570d4a) (w 0x207442d44bb8f9a 0x20ec58f89fb109a 0x211442183450a3a 0x1612462c7cd10b2)) (q (w 0xe1c1c889c31b22 0x2ccc0d187c0938b 0x339440b89c50886 0x26ac38e875f118a) (w 0xa5414c86eb1362 0x1f3442c86a5108a 0x12ec42484051086 0x20ea25dc56710ae))) (q (q (w 0x2f2c42d884d103a 0x210c21289f313e2 0xa543e68859108a 0x143455a885a918b) (w 0x385427c89850896 0x202c3ed88450532 0x1f3442c86a51086 0xa542b388570976)) (q (w 0x9e406e44f9918a 0x187427c81c9102e 0x214c2c589890f96 0x215c35284050976) (w 0x12ee3e688590ace 0x2d144fd808f1481 0x1bac48289ab10b6 0x1f3442c86a50532)))))) (q (q (q (q (q (w 0x20ec0af81a31086 0x12ec42285570382 0x13e62b38857052a 0x57c27c8c091091) (w 0x7040e4883b102e 0x1a9425d85570346 0x215c42287cd10b2 0x223a25dc2950ace)) (q (w 0xc243dd86990bb6 0xe9432487a90f0a 0x8cc6ac44f98466 0x1d41148d588acf) (w 0x21442b388550786 0x202a30ec83d108e 0x1874567855919e6 0x216c351856710aa))) (q (q (w 0x178422582990a32 0x2403f8179024a 0x2144423883d0006 0x187642288411086) (w 0x21642ac83b718e1 0xb42258ab50c7a 0x118c57d478596da 0x1e163c2883f015a)) (q (w 0x63c1f6832b1b45 0x178428380e5073a 0x268406640e588c6 0x141c67180230a26) (w 0xfc5ba47a98bc2 0x15644d283b70d12 0x112c55a863d10b2 0x284072883f0f52)))) (q (q (q (w 0xa643c28bb31092 0x210442d8843108a 0x33645a98720807f 0xd2442c855909ae) (w 0x112c22f8ab50c7a 0x2114421829910b6 0x2d1c62d885681cb 0x327c28989a1072a)) (q (w 0x3942838ce3073a 0x39642080a1000a 0x2d1c16d8c8910ad 0x41c1ce818d0e76) (w 0x20fc23185e10a0e 0xfc042808701ca 0x1e145d988490142 0x1f6c4d8875f0c3a))) (q (q (w 0xa646ac82291016 0x211c422884110a2 0x210c42d86a3107a 0x3965868c9e807f) (w 0x21240508e47020e 0x118e4208b6d1c6e 0x112c2828d370c79 0x5640bb883f08c6)) (q (w 0xa6440587db007e 0x1a8c30e88451086 0xa642b3403f90b6 0xfc351885508c7) (w 0x2144423883d10b6 0xfe42288411086 0x1aa442c839f10ad 0x146401f44d78d4e))))) (q (q (q (q (w 0x68c42784f10f4a 0x1a8c26b885a807f 0x208404a88cc89af 0x1aa462388a88a0b) (w 0x353436945e181ba 0x3742f08c0d11b6 0x236c35488d28bc3 0x135e26b884e8c3b)) (q (w 0x1a2649789791055 0x1c8641b81af1279 0x249a3c2c2ed0595 0x319a3d4c92f0d52) (w 0x12dc49847cd8a1a 0x123c2488455109a 0x213c0898be2907f 0x2324119840e9083))) (q (q (w 0x374431882111b2 0x29e40af8dea9153 0x231653c8ad517fa 0xe7c6e586a90e7d) (w 0x21d239fc0dd1186 0x230e0d0815f0a46 0x7cc6a9820f04d5 0x1b8c4fe86e10d7e)) (q (w 0x2e243fd8aba920b 0x243c419842d0392 0x343a4bcc0a10126 0x1b7c55081fb0cba) (w 0x1ad46bd82650342 0x7e40e7822b03e6 0x8cc47e89431892 0xc0c07c80dd0d82)))) (q (q (q (w 0x68436f89e71542 0x1ad43d08d7b03de 0x99411581cf0d76 0x31240fd81f903e6) (w 0x1b0411988fd1286 0x1aa475f40f981ba 0x21d46ee8bb68d77 0x2842ab8e81087a)) (q (w 0xdd427389d7121e 0x58a4e2c6bb1272 0xc4c7518a2f0226 0x226443a8ce102ce) (w 0x85442a894b03f6 0x262c2b089c5125a 0xe7c1ba8dbf0532 0x1aec49c88d90cba))) (q (q (w 0x5c447c49c592a6 0x24e446c81c110ea 0x283c46149f38d76 0x23644bc810f157a) (w 0x2fb2507c6bb1272 0x44c1254a499832 0x2fb42538a4902c6 0xb9435d893913e6)) (q (w 0x283a125c8d90532 0x27ea4f9c8d905ca 0x2b560e38a0f9a46 0x1a7c70289f310aa) (w 0x24e447789c5157e 0x3e257ec9530d76 0x29bc2f180f985ba 0x32c44bc810f147a))))))) (q (q (q (q (q (q (w 0x72442a88751066 0x23640d181c70382 0x255c47788fd1286 0x2bf43058abb0d42) (w 0x23ba47ec6bb1272 0x3e416a4ad795ae 0x1b8435f8ad705b2 0x23644bc810f1186)) (q (w 0x2aec350895711de 0x1aec49c8afd0c16 0x34446d840f990aa 0xbd42738e8b1666) (w 0x23f46318b8901f2 0x182c3508abb12ae 0x3e635d893915fa 0x193e3278a0f1ab5))) (q (q (w 0x2ccc4c58e810a55 0xbd427388f1089a 0x193c7028ce70d42 0x3812327c0f90466) (w 0x8cc39f88e90d46 0x11540b1473f81f2 0x21947498ea3021a 0x262c473889919c2)) (q (w 0x381467386a111e2 0x1cfc32788450d82 0x2192086c0f90466 0x143429187d5034a) (w 0x211463188c39b9e 0x3e4119873f0c9e 0x1fec46148fd821a 0x211408688fd1ab6)))) (q (q (q (w 0x3e4119873f0c9e 0x193e52b8914821b 0x20d2461ce931c29 0x8d247ec8390d42) (w 0x7cc0fc829b0522 0x236a4bcc2d705aa 0x22b2507c8df0d42 0x25e252bc7390d46)) (q (w 0x2aee0cf86e10d7e 0x2b5e4a286a11291 0x2bf646d86a511b9 0x3dc0ad83190301) (w 0xb7436882350e6a 0x8b411981cf0bc6 0x29bc0fc81f30d42 0x43c0cf86df0db2))) (q (q (w 0xb344bc415b8126 0x29bc37086bf02b6 0x2b6c0878093033e 0x72442288651046) (w 0x1cfc6e581c70382 0x8cc36088eb11c2 0x56e08681a301f2 0x2afc04982e51575)) (q (w 0x7241ba88451046 0x23ac470873f038e 0x4340d180f90466 0x1a8c4a8415b82b6) (w 0x1a7c42c4181926e 0x29340e3831990b6 0x1cd62b082148da3 0x25e641c86a31059))))) (q (q (q (q (w 0x43c39f81c71089 0x8cc08688c902b6 0x1aec49c40f981f2 0x26bc4b88dba821b) (w 0x234c35188de82b7 0x1cfe59b815a8d77 0x1aea4b8c11d0d75 0xaf46be81810e7e)) (q (w 0x9bc5268a5705da 0x135a55dc27f050a 0x1a642ff810f087e 0x41c1cf8a530666) (w 0x43455d82bb057a 0x4745294abf81f2 0x2d8c15b8abe961b 0x3e40868abb073e))) (q (q (w 0x335255fc28504fe 0x7c415e86990c42 0xa3438b81fb14da 0xe7c5b18abf14a6) (w 0x43455d828504fe 0x1d9255dc26f01f2 0x314c1c48b770b0a 0x1c5c0f881fb13f6)) (q (w 0x16723b2c5230a3e 0x155c3b28a4918a6 0xaf434c84eb0c42 0xccc10081d90a3e) (w 0xa14137828d01f2 0x76655d827f0512 0x1d9604784011905 0x8546098a97135d)))) (q (q (q (w 0xadc33f8c331412 0x9bc14680f905b6 0x237233fc27f050a 0x43c54bc8df0d3e) (w 0xdd43688cd71856 0x178c41d4abf8346 0x143c5bb8dc51d5e 0x57c0b88cc51392)) (q (w 0x9a438089e7060e 0x2afc66b8ce70126 0x2ddc6154b3781f2 0x167438b8bcb19f2) (w 0x166c33c84d309c6 0x19fc1008b371afa 0x9fc55d8d7303b2 0xa3407c82850512))) (q (q (w 0x34b45e541d984de 0x86c0d38bc116e2 0x1c1c5ad86c302c6 0xa9413480eb01e6) (w 0x9bc47e8dcd0126 0xcbc1998a0f1876 0x1a8442d42a58d26 0x166e5e081a51a32)) (q (w 0x23c0508d2f1409 0x139c2ce859b0332 0x33746728d9909a6 0xccc197844d054a) (w 0xa963498c3b04de 0xb540b1810f0975 0x9a438186bf17b6 0x3e4152467f8126)))))) (q (q (q (q (q (w 0x69c20742a583b2 0x38415e82a2881f 0x37820ecc1d9054a 0x1f54152cd1b1526) (w 0x1d241c58ad30eca 0x18b4153800913f6 0x148c0d181c90aaa 0x181419a850d0a36)) (q (w 0xa8c0f682b7057a 0xaf60ec828d01f2 0x155652787c70545 0x29b2302c3431a8d) (w 0x1b4c71c81f116ae 0x270c0b1471794a6 0x320c38b8107161a 0x36ea21dc43b084e))) (q (q (w 0x29b42c481fb1c32 0x294c21d81ff0c5a 0x23e43b989228877 0x346c26b84c30dc2) (w 0x312c0a98e6d0b86 0x58c08e843b15be 0x16441028cab0346 0x1407983351006)) (q (w 0x36240f582b70576 0x294c2b082a3054e 0xaf40868555073e 0xaee0ec828d01f2) (w 0x24c13c85e310ad 0x178c54b42bd8cfe 0x68c66b86d10126 0xaf447e443b8392)))) (q (q (q (w 0x72421d8375141e 0xa8a15ec1a3038e 0x332c24f42b7856e 0x135c0b184db1446) (w 0x38e4083810f023a 0x3e415b87350302 0x1aec5268c3b051a 0x2fc42e445558576)) (q (w 0xd2c1ce81fb0aea 0xffc2ed85890302 0x39fc6958b670802 0x24c6898979085e) (w 0x1aec2aa808f0142 0x3e461d810d149a 0x155a2aac2bb03b2 0x178e1ba83350ce6))) (q (q (w 0x193c628880107fd 0x349431685e30142 0xbd45b245e3811e 0x34c19a84010442) (w 0x281447e81c9085a 0x23c34980a10126 0x1dc25e8c208443 0x335c6c0857b0392)) (q (w 0x2d9c05080930c9e 0x34942f18c911c16 0x2d7a03bc08f0442 0x88631582a303da) (w 0x37720b9c17319d5 0xa946a48811074a 0x339c5198bcb198a 0x193c21e8437080a))))) (q (q (q (q (w 0x88614682210856 0x8841ba82b70669 0x2b6c0ae895a8443 0x167215bc19904f2) (w 0xadc2bdc10f0976 0x7040e48ead11fa 0x283c34981a3038e 0x2d5c3948a04856f)) (q (w 0x10145e58a4b1b4a 0x33745b8850f13b6 0x32945ed859b0e32 0x3cc0f88b5b02c6) (w 0xa8442f82f51532 0x283c15b833505b6 0x155403b82210d26 0xa3407c81d90576))) (q (q (w 0x339428f804881e7 0x3cc15c82a28093 0x2544350894c81e7 0x68c0e3899083b3) (w 0x39fc12c8a568443 0x344c4bc8289050e 0xa1e52680a10126 0xa3647486a711e5)) (q (w 0xa8647486a311e9 0x1c743628db7060d 0x2a242e342a38e12 0xa8c3d587bf1706) (w 0x3e42ad82a10532 0xae635d81fb021a 0xaee43d86a310dd 0x135c3d2810f14dd)))) (q (q (q (w 0x1e1431f8e628aab 0x103c15d85550202 0x25e452b80930542 0x9bc142828904fe) (w 0x3cc07c81fb0572 0x3ce35d8a4d021a 0x13c41908a8b14ad 0x3cc0fd82870dae)) (q (w 0x3e452687350302 0xae635d84d7021e 0xaec0af8b591a95 0xc2435d831d0542) (w 0x1b5c14487a48aab 0x43c2aa82870572 0x60407981fb09ae 0x3e452686bb0e6a))) (q (q (w 0x58c0af84208573 0xc741508a230576 0xbd418481fb058e 0x1cd40c080f30572) (w 0x368215cca4d0d76 0x1c0c3d3832b17ea 0x3cc15c828704da 0x293439a818103f6)) (q (w 0x3ce07c86bb021a 0x7ec0498ab704d9 0x3e454b8cd719ce 0x164433c42878612) (w 0xa1c2268c430573 0x253a143c0f30652 0xae2210c9510d3e 0x275a15cc2c7057e))))))))) (q (q (q (q (q (q (q (q (w 0x16b460942bf8b22 0x176c20283210c5e 0x1f944478ae510e6 0xae415f890d012e) (w 0xc0439689db0f76 0x252c4c582991256 0x254441888ed11ae 0x3e41ba8561042a)) (q (w 0xae607982870612 0x37140af81a71c2d 0x339c504831d10f2 0x1f942848cc48aab) (w 0xc843158879165e 0x3e4327855504b2 0x3cc7058ce719ae 0x1a7c4aa82870842))) (q (q (w 0x155607982bf0572 0x24c0af810f1ac5 0x15540e086d110f2 0x2a5c18480f90d3e) (w 0x3cc15c8ce719ae 0x69c5ac8b448aab 0x21ec2f1c09302be 0xc84504467399ce)) (q (w 0x382c2aa8673063a 0xa1c15c8cd70842 0x5ca143c30901f2 0xa1c0798173887a) (w 0xae614c8ce6850f 0xb9415e8555952e 0x67c36f89e71b8a 0xdd43688a97021e)))) (q (q (q (w 0x1dc07c81a30382 0xc1a15ec28701e6 0x1a7c43d815f0aaa 0x155667380f91b8a) (w 0x10ac3278ac9181d 0x1cb44ed80f3080a 0x3cc15e85710aaa 0x33b45e581f10842)) (q (w 0x2a622aac0f30842 0x3e42aa86738532 0xa1c19a82db00ee 0x3cc15e8ce7152e) (w 0x15540fd86728aab 0x1dc07c8a9719ce 0xaf419a82db01e6 0x43c4224555850e))) (q (q (w 0x2332339c6ff05ae 0x337c46882bf17de 0x2bac35f867311b2 0x3e413687010e06) (w 0x22645bb87fc8ce7 0x15c415f843d1a82 0x19fe46c88c902e2 0x2544098889910e5)) (q (w 0x19fc0fd88ed10a6 0x158410a8673151e 0xb6c2aa82f51c7a 0xa1c03b82bd066a) (w 0x24c389407781e6 0xa241378abf1132 0x8544a880f900ee 0xffa143c0f30ac2))))) (q (q (q (q (w 0xa1c67c42bd8856 0x1dc1448561042a 0x15540fd82008aab 0x2c9c466455580ee) (w 0x23441ce83a50696 0x337c4c585cb0aee 0x23ba339c8d911ae 0x1134732467f938a)) (q (w 0x1a0c3ec46a785da 0x176c35388ad196a 0x156c0ad85c70b12 0x1a0e133870115d6) (w 0x19fc34182871061 0x1c0c57587a70ce6 0x8542aa82670e02 0x9fc142860b0ac2))) (q (q (w 0xa24079826f157e 0x255210ac0f900ee 0x2dba143c9570d3e 0x2fba2aac42b0b6a) (w 0x156c39846738ab6 0x28cc28588b902c6 0x15543278673198a 0x1c043818aeb0f4e)) (q (w 0x2afc1428421135e 0x2a5c07c80f304de 0x85414380770512 0x331434d86488aab) (w 0x1c0451d8b1f1796 0x3e4137809704d2 0xa1c03b828919ae 0x1554676821519ce)))) (q (q (q (w 0x1a7c5fd428781e6 0x1c1c4f386c317ca 0x34c404782690e02 0x10ac4eb8b1f1796) (w 0x155467682870c9e 0x9bc1448abf042a 0x1de07c80f300ee 0x1f341b2838b100d)) (q (w 0x146c28687fb131a 0x3ce03b851f13f6 0x1b5c1378e8d1a81 0x68c641810f0332) (w 0x23344fd8bed144e 0x28e428f8c531092 0x44c45888e2842b 0x8542538c1902c6))) (q (q (w 0x233448388691092 0x147c07c8c5301e6 0x1dc51c85230a1a 0x2e0c558830081e7) (w 0x85614683090532 0x16e41a2838b07ad 0xc8c18f8b62850f 0x28ac6d78dba86cb)) (q (w 0x38e415180930f56 0xf5e529829903f6 0x1cbc22a87870ee1 0x16043164555978e) (w 0x2b7c31a85a106c6 0x12f40b145818a22 0xa642c08b7d0aaa 0x7da25ec39f14a6)))))) (q (q (q (q (q (w 0x18f42b2837f079a 0x15dc2e385cb0c72 0x1eac3df87e11b76 0xf5c151811d0232) (w 0x12f453681fb0ab6 0x24841cf8a530532 0x43407c8561051a 0x7de0798077073e)) (q (w 0x29b45c681fb0429 0x204c3158c550b12 0xa141cf8a5316c2 0x2df455185c2842b) (w 0x2b7c1468b0d0346 0x58c677834b1896 0x31342bf857d084e 0xe7c52985a31d06))) (q (q (w 0x24c51542a3850a 0x9b46dd85891a56 0x1efc3dc87090f4e 0x29b40fd855b0b8e) (w 0x4342ed80b50546 0x7dc2b0839f14a6 0x3e403b80f31242 0x3cc08681f7042a)) (q (w 0x2e32079c07701f2 0x8520fbc62b18aa 0x856086807701f2 0x390a151cb190b91) (w 0xf5e14283e50a22 0x156c13687b70b8d 0xf5c5be442783f6 0x10141cf82a3074a)))) (q (q (q (w 0x29b42d18e830afa 0x176c2b080a1084e 0x3cc07c8285042a 0x1dc1cf8a53021a) (w 0x15840198a6c842b 0x43407c8a53084e 0xe4403b8215073e 0xa8c1d28b7d15be)) (q (w 0x43407980f9080a 0x29b2151c077073e 0x294c08680f9084e 0xca1ebc077073e) (w 0x1c0457585c70ab2 0x1684316826f04d2 0xa8c10a810d01f2 0x32f41f842a387ae))) (q (q (w 0x30bc3de81f10ebe 0x2df225ec3a50b92 0x3e42b084bd15be 0x1dc1cf810d01e6) (w 0xa32151c3d70546 0x312c324886f02ce 0x17c41cf8adf16fa 0x2bcc56f8b7d074a)) (q (w 0xe7c1448a2b021a 0x29b461b815a87af 0x28ec529810d07ae 0x9a4383875f0e02) (w 0xa8c2ed80f904de 0x1dc1cf80f30142 0x18e414c828c87af 0x16fc34c863f097b))))) (q (q (q (q (w 0x2a841eb840513be 0x3e413782690e02 0xa8c2ed8a53021a 0x3cc10a83650142) (w 0x7da1ebc077073e 0x176c1eb839f06ca 0x1dc10a80a10546 0x92c42a41f781e6)) (q (w 0x182c0b884f9197e 0x8560798077073e 0x24ac42682e50fa1 0x854468892d1262) (w 0x8562ed8077073e 0x23244768dcf084d 0x3a34629821511de 0x143428d8691165e))) (q (q (w 0x176c07983e501f2 0x8560fb80770bfe 0x182c65f89f310a9 0x2bfa125c077073e) (w 0x223c468884d1b4a 0x2bac3618c530496 0x320c13487010e0e 0x7dc07983e501f2)) (q (w 0x13ac03b85ff0bb6 0x92e10a828904de 0x208c1d280971375 0x143412588ef11ce) (w 0x176c10a826f0512 0x7dc079807701f2 0x92e1448d82842b 0x85403b84371719)))) (q (q (q (w 0x2f4c2ab42a383ee 0xa8c31586270666 0x85603b81f7042a 0x2d240878e8b1a75) (w 0x2840af85e31ac6 0xc7c6ca8cb517aa 0x85418483250646 0x7dc079807701f2)) (q (w 0x2cbc2d7862e81e7 0x7dc28d80b513f6 0x85603b80f3050a 0xa14302851b1095) (w 0x1dc0fb80f3042a 0x2b6c14c82a480ef 0x1dc07c8d1b138e 0x23c435488e881e7))) (q (q (w 0x21dc354886e83ef 0x2d1435088f0842b 0x68c0e08bc10efa 0x1a844a942a39876) (w 0x1b0c15142a592ae 0x1dc07c826d0e0e 0x366c354873887af 0x33e413c8d4c884f)) (q (w 0x1dc07c826d04d2 0x59c2868af489d7 0x318c47e4167949e 0x23f227ccc830126) (w 0xc7c3e345558126 0x20b43548c0c8b03 0xa0c21345bf8126 0x18fc39f45c384fa))))))) (q (q (q (q (q (q (w 0x183420487d905b6 0x2bac2e585c70672 0x156c0ad87010aca 0x25320adc65d135e) (w 0x347a19cc9370d52 0x16fc2f086d703e2 0x68c03b80f9037a 0x352c0af8a928acb)) (q (w 0x4a40878565042a 0x7dc14c856101f2 0x2a4c5a2456580ee 0x70c10a85bf02be) (w 0x68c2b284d70372 0x1dc0fb829901f2 0x1ea428c82148acb 0xc1c5e3815f0b93))) (q (q (w 0x16fc134870113ce 0x160407c826f0b86 0x160603b81f70532 0x17222e1c5190f51) (w 0x1b0c4f38d4b178e 0x43c55e871b0e2a 0xcd416d82f509ae 0x7dc14c85650b02)) (q (w 0xe445c4456580ee 0x138c33c86750662 0x68c64180f28b03 0xe441c58b89131a) (w 0x289c291850d0a3e 0x1d5c07945c989c6 0x172445f8cb709f2 0x289c291850d00ee)))) (q (q (q (w 0x138e2b089fb09c6 0x138c08645658aca 0x6ac61544e38aca 0x22445c4456584f2) (w 0x69c45445c98392 0x236c410827902fa 0x148c43145f180ee 0x1dc30e85c90be2)) (q (w 0x3742271c4e30be3 0x13ac13485871c76 0x1cb40f889fd13b6 0x158414c83010bae) (w 0x7a2ebc07701f2 0x320c2eb82690c26 0xc0439689fd00ee 0x318a2ebc0f90532))) (q (q (w 0x17c418485d7065a 0x3ca2ebc54109c6 0x208c04981a70a1a 0x138c2f8832510ca) (w 0x21d42f1883281e7 0xc2407c80f30bae 0x124a079c4e3064a 0xb74009810b0122)) (q (w 0xb64136863904e2 0x7c431f82670dfe 0x3e42d3857f0cee 0x24617982090532) (w 0x171c13882dd0071 0x156c0ad84090b96 0x23fc41a80910672 0x1dc07c88a3128a))))) (q (q (q (q (w 0xe6104810d0cba 0x20b40ad80910671 0x3e401c86a912be 0x13aa01cc10d00ee) (w 0x132048c0770b7e 0x15f40b1834b0a2a 0x169c25384db198e 0x135c048804d977a)) (q (w 0x1ddc35f87db0072 0x1cbc39589fd0f76 0x109c14c83010e5a 0x3e42b080f303ee) (w 0xc8c184868100ee 0xe62f884e3063e 0xce42ad8ca71b75 0x1f6c6a584d7009a))) (q (q (w 0x1cac4cb86c30eee 0xa64180872d0e5e 0x109c10a82f30ac2 0x1dc07c810d03ee) (w 0xc9418f83230612 0xe2026c5f109c6 0x12ea01cc04d0b92 0x68408e81631d16)) (q (w 0x1dc01c8a4f15fa 0x2462168d2e809b 0x13404780a11552 0x352c4b28c730392) (w 0x2ed4183872f0d86 0x356c14c8a4f01f2 0x1dc01c8d1715fa 0x1dc01c8a4f0a46)))) (q (q (q (w 0xc8c18f88188073 0x256c18985e2809b 0x27f4615896b15b6 0xa8c15b86e305a2) (w 0x23f40d18a0f01f2 0x15541eb81c11782 0xe403b8c3b0392 0x2a1c4f4863081e7)) (q (w 0x256c65088f110ae 0x4360d586ee8217 0x23d40af86bd1a95 0x3e452a810b0d42) (w 0x33745e082a5141e 0x1dc61d869301e6 0x11346cc410b8072 0x1a4c08584e705ea))) (q (q (w 0x3cc03b80391876 0x155c2268b308217 0x139c17a8cd11666 0x1ad46bd8ac482b7) (w 0x7e44f38c5904cf 0x228c47f895b0dbe 0x9c456d819f0dae 0x43c0d5827504f2)) (q (w 0x15540ad8a55021a 0x30ec079810b11fa 0xe43498a0f15ae 0x99a01cc0f900ee) (w 0x279c36b8c5903f2 0x23fc451819f0dbe 0x1dc12f8a1a80ef 0x9e41388adb12b6)))))) (q (q (q (q (q (w 0x23f456b8a0f04ea 0x15540cf86e10d7e 0x110c1e4807c80ef 0x1b2c5008d2d0d9a) (w 0xb6c16e8b71089a 0x2dc4b18b5d1782 0x1a8447f801f1892 0x1b7c4f38ad70a82)) (q (w 0x9ac0f981cf0d9e 0x15540cf86e313fa 0x1dc08682310456 0x23f4507810f0356) (w 0x1f616e8d0e803f 0x240c05bcc4916ba 0xe42de822b003e 0x1b7c5508ad70cba))) (q (q (w 0x7ec0f9810d039e 0x1b8c4fe807704d6 0x6ac0878555033e 0x23d200fca0f11fa) (w 0x9aa03bc8f10d42 0x7843868a9f04f6 0x8ac16b82e10d96 0xc1414b828f1892)) (q (w 0xc4c09788a311fe 0x279c0af810f0d42 0x27f437086bf0dbe 0x1ea079cd4b0dc6) (w 0x11343668d991a3a 0xa3c16d81830d96 0x2bc16c82d705f2 0x1ec0fd80b680f7)))) (q (q (q (w 0x57c087865d0b7a 0x1afc36f8aa10db2 0x240c4558d4b0dc2 0xe466e8bc101e6) (w 0x283c56b801f015e 0x1ee03b82310456 0x2de0f982e105ad 0x279c0af807b1589)) (q (w 0x1b8435f80b70dbe 0x7c66e8bc11a96 0x1ee507810f00ee 0x23c05080911409) (w 0x7c66e859b00f6 0x291200fca5500ee 0xb6c63681630b3a 0x160469683870c7e))) (q (q (w 0x1ee28689fb0aa2 0x2d5c22140f39712 0x29bc11481f10cc2 0x34a4411810f021a) (w 0x13e407988c915b6 0x2e242e48c631a22 0x3ce01c801f0a46 0x2ddc079807b1089)) (q (w 0x17246318d110a46 0x1ca00fc01f1712 0x2cbc264852b0bee 0x10c42e9407b873e) (w 0x157c03d84dd179e 0x38f444c8ce11d26 0x7e01c801f073e 0x343a03dc43d18b5))))) (q (q (q (q (w 0x8ac16a8303055e 0x2a8435f815f147a 0x1b7c370884513ce 0x86c35081f303f6) (w 0x24c13c819914de 0x20ec42b81630b3a 0x214425d883d102e 0xe42de8843108e)) (q (w 0x7040e481a30cba 0x1f82079c01f06ea 0xe42de8d0f135a 0x18e46a28d4a81f3) (w 0x42e14c85690ac6 0x3e40f9896f016d 0xdc51b834881f3 0x73c11480f91906))) (q (q (w 0xa64340856b0cba 0xc2c2b280390216 0x1f2086c279061e 0x2d744828aa10456) (w 0x1eb436f85650126 0xe42de885d10e2 0x1f614c859d02c6 0x1b6c3bb8337190d)) (q (w 0x1cbc0e681f303f2 0xa640868a31145e 0x197403e815f0216 0x3cc0e081c90346) (w 0xcc43b186810ad6 0x239a03ec01f0b3a 0x143469c810d9cd6 0x24c11086df1476)))) (q (q (q (w 0x7040e4807d10ca 0x334a03ec01f02c6 0x1d0c14c8aa105ba 0x23c436f8e5f0e22) (w 0x68c4ea88770dda 0x1434568882a8307 0x16740c1807d1046 0x19742a085bd02c6)) (q (w 0xdd40e081c90346 0xe4340856b01e6 0x16944fd407d803e 0x7c03e84d3117e) (w 0xf545d185ce80fb 0x169431f898707c2 0xcc445f80770cf2 0x343a0c1c4d306ea))) (q (q (w 0x28c445582dd061e 0x57c14c81311cbe 0x2dc0c1807702c6 0x1b844f38aa10d7e) (w 0x2f04087819f0dbe 0x15ac03e8ad70aaa 0x68c32e80390b7a 0x7c1ba81c10392)) (q (w 0xa6403b407d81e6 0x67c37086bf05b2 0x15540ec810f03f6 0x2de56d8e3480ef) (w 0x174411489e50d11 0x2b0c34881630b3a 0xe7458a83490cf2 0x26d46a489a518ca)))))))) (q (q (q (q (q (q (w 0x2dc0e08553155a 0xe42af83310ec6 0x7241ba80f300ee 0x60e03e801f0346) (w 0x1de43f08a7b0915 0xa640b18455135a 0x39320cccc83016e 0x31b43a088bf000a)) (q (w 0x245c48341d989a6 0x7644d681990ec2 0x1d8c05b81c11a92 0x3cc03e80770662) (w 0x60c64181a306ea 0x1dc286801f0392 0xdd40e481a300fa 0x186203bc0f3003e))) (q (q (w 0xf9c2b7839d15ce 0x2ab44668b511802 0x8a40af80390abe 0x23244108279081e) (w 0x116c071407d91ae 0x57c084829d01ee 0xc2c1498302816f 0x1f405b88d081c7)) (q (w 0x2354465856b03ea 0x232420782310456 0x2d04410827904d6 0x27ec2d28e9e80fb) (w 0x1f446b83310a3e 0x1f3c4fe89db01c6 0x1b7c37086e313ce 0x2d044648b4502be)))) (q (q (q (w 0x1dc46d8a0f10c6 0xdd40e081c90346 0x2daa00fc0f3003e 0x9ac29d8bb904de) (w 0x1dd438489db132e 0x139203bc1fb0ef2 0x335c03ec10f0356 0x2a5c349826f0512)) (q (w 0x6ac5088afe816f 0x10ac21e864f19ae 0x339c08780b70ae2 0x7c3498319152e) (w 0x1afc15c82d8816f 0x24c087819f0dc2 0x2dc0d181c919ae 0x2de00f8a970632))) (q (q (w 0x298c03e82e51d21 0x2bf45da8c73021e 0x68c0e481c102ca 0x298a079c039066a) (w 0x43c0b88d17034a 0x143457e8af50a46 0x3cc16d82c319ee 0x356a07bc31f0072)) (q (w 0x3de01c80f71cba 0x3974084c6a510ad 0x7c01c80f710b2 0x157c5978af281ef) (w 0x37e42fa851b13f6 0x7c42c86a510ae 0x30fa0c1c03903da 0xe40ccc9fb0666))))) (q (q (q (q (w 0x356a0ecc0b701ee 0x129c0b181131162 0x195468b8a271172 0x146c29189fb15ea) (w 0x60c0f6851f0a1a 0x37340e4801f15fa 0x2de05b80f703b2 0xe418f819902c9)) (q (w 0x2a5c7338ce681ef 0x76643d81b10333 0xb940fac1ab0331 0x92c66b8319152e) (w 0x2afc6974221803e 0x994131864f1486 0x335c110808f012e 0x1a7c305801f0496))) (q (q (w 0x193c5218d2e84cf 0xa2421e857084eb 0x9d404b8cd7052f 0x9d6047860b003e) (w 0x98c13a81c9157d 0x68c0cc426384ca 0x187c310857084eb 0xa8e3e288c0853b)) (q (w 0x76466b42a58aae 0xa9421b843d1796 0x99c1318275053a 0xc640f8869f05ca) (w 0x2dc54b81fb0842 0x335a0ecc0f7003e 0x7d6152843d03ea 0x335c0d8812f19cd)))) (q (q (q (w 0x155c5e5843d10f2 0xb3c16682a313ba 0x108418c81f103ea 0x257405b8a9703f6) (w 0x7d600f80f703b2 0x98e43c813119cd 0xc640fa82678382 0x76407b895d152e)) (q (w 0x1ec70e41f5803e 0x23c01985cd057a 0x7ec210803903ea 0x3dc00f80b7152e) (w 0x99c14e407b83b2 0x257418c8a9700f6 0x1ee00f80f703b2 0x10ec43c82cf025d))) (q (q (w 0x257454b81a30382 0x4c45e5887883eb 0x257418c8a97003e 0x10842d08ce7003e) (w 0x4c600f8a9703f6 0x78435b80df0605 0x18e411582310d0a 0x1b1455082690c7a)) (q (w 0x37e3b087590e12 0x156406f891d07dd 0xcc54b8ce70532 0x7cc0e681f10552) (w 0x251c480895d03f2 0x9bc54b81fb0842 0x387432784050c52 0x3dc09886270856)))))) (q (q (w 0x7c03d824b016e 0xe741e8407b83b2 0x343a06fc5cf0ba2 0xc1c115810b11f2) (w 0x2dcc36f89e71542 0x148c68b8bb5034a 0x7ec6ad810f0532 0x1b1c57e818303e6)) (q (w 0x2dc0e6807b0d26 0xe400f85bd0552 0x2de32c881880f7 0x3de01c801f00f6) (w 0x4c601c8c331bf1 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,10847144907794660253719),(15,1121520012474982447),(18,1585329197751664657),(22,118761685377159),(25,127558852821160),(27,1121523315909451977),(28,15704530991),(29,576519582752784426),(31,8265127751547974066200),(33,65289410570967669760229511),(36,626465669777949941298262933649),(38,9335169525958701285505),(40,8597106073040023912593),(48,74962255901851660701016143),(49,409872648215150614),(54,986403230782185611),(57,129758144512172),(59,849299708530823785774724800526),(60,1558365328307208220),(61,8301850077071030624303),(62,2029358046731238055953),(72,1013423726350442638),(84,13825605775),(85,1540281106246066246),(88,131956025983003),(89,12684599417),(90,15906717885),(91,76473708756678970503921793),(94,576490992228941846),(96,579421829454921940609269997594),(103,7674638247921580048399),(109,576510785048805395),(110,46),(111,584378731272890501937238499342),(112,9335151511563211866289),(113,1414162722144362522),(114,986406529988272278),(121,42041865961409514075985572056688541721),(123,76473413541182961221640239),(124,53073749594204592658948676924733017169949388233075574435171450894),(125,576493191587774490),(130,534854175943384603354314457224),(132,1080947482110664728),(133,454896001648664601),(134,1558365323676565530),(143,118477903405421912725274630),(151,4611951758295341178902),(152,76473450232011325506068527),(153,94909310618605151255388186),(154,28723617905),(164,3357577669831729266702),(169,534850550051423518200377278598),(173,136904298463385),(174,4611951758295139794958),(177,1753174),(178,1139543212648005808),(179,76473708756620688266338331),(185,132506252083345),(186,1825580289944514897476308764278790),(191,9187564045424532250829),(192,1135033564968001638),(194,534852967607865303783185719431),(204,76171476801777338348150798),(205,157232310468630),(206,157232310468622),(207,157232310435854),(208,157231907782670),(218,1139547609419415733),(219,1116978477884383260),(226,6309002671831451353102),(229,80273610948643),(234,91819019944070),(235,94018043199622),(237,124804368777350),(238,911232676960712175905661231149),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(247,194620672491619),(250,41875712461928237313196109257335234599),(251,131956428775482),(255,127008761258150),(256,1450038),(257,10847144907794660253702),(258,11275657350),(259,70126183868681498328629382),(262,127008761233513),(266,1080987066341269532),(269,1288077325875019790),(272,5111763978554081576841569288708110),(279,7600743172038122463310),(282,2170465435547780508135207559380998),(283,138555176919241),(284,10994736874783114616842),(285,14905446625006609326090),(286,1080987069696835665),(290,1414190210337841178),(292,1427416490872854581979107158318139087715090466),(293,132506990682257),(295,1139543212648317117),(297,1058470170803470504),(299,129206173704365),(302,7564011843719496286365),(305,623996738956612949634831540249),(320,1121528812594897041),(323,614091105900306089425457766568),(326,136354475286586),(330,1013429227599626264),(331,132506251952273),(335,623996742093032377854448730280),(336,138553498542138),(339,1466514),(341,1044962121573064870),(346,127243722429311588778786836),(349,1135030261869715484),(350,1085491219147604110),(351,1085491219147391136),(352,7969808679346279465096),(354,12684796050),(371,247605237042488134778759692312),(375,75263159357832243644145800),(381,1058470171944542347),(394,1139547061341741286),(395,316946806196318514975489785870),(396,1135043455740813336),(412,1080990369439555686),(415,14564286664),(416,14794739153262386675778),(422,2028466291749552967052931537059858),(423,247615513981987629636415406086),(424,1040450825364299978),(427,4722776342875020197913),(429,12027664488512367419398),(430,1085496717980852429),(431,12027736550504451858438),(434,9335169517162608263297),(441,119310837670039),(443,1035947225669755014),(445,65289410557456870878118033),(448,9298240006267967348906),(449,123709487816849),(450,11275657359),(463,16980582641),(464,1062978720112394410),(465,138555177099433),(468,70376529608786),(469,12175256455500821782538),(470,12175328513094859710474),(471,12175328519691929477130),(472,8523382166934332252302),(475,1058470171944525994),(482,119860593516682),(485,118210990121095),(487,1085496716772876433),(492,900812294585450633),(494,1121528813870227632),(495,435806883542358030672054009992),(500,856757880895007686586643202067),(501,139104597401773),(502,1504246261309063182),(503,1504246261309030414),(504,1504245711217672206),(505,515044717463179285298995609736),(518,136903694917816),(526,65289410679057909309145233),(528,1135043460975304806),(529,114912722862095),(531,8855446060664706367617),(537,1013428127685329041),(543,7527100332376132337812),(546,1080987069898670224),(547,1585329197751590944),(548,8855446075510126411918),(550,136904298897592),(552,188572351741978),(553,132506252411037),(555,16617317561419301641822431885672923142),(558,12470404365078758055954),(560,65288783476248604570755208),(561,2596457946619690480110059970224162),(562,74961296707196870690463759),(563,1013430327044628626),(569,977399330801049742),(571,132505379938447),(582,1932092624492707862),(583,1540279456911376406),(584,1540278906820018198),(585,29922832695026112912244742),(598,9335174025161289031864),(602,122408203798455938494070850),(605,123709487775768),(606,111834788908291001414336567),(608,9187559536327413866703),(609,1117015867252736089),(610,8523364152535823220878),(611,1504245711217672239),(612,1121528812595183789),(619,123155503915032),(623,123709622419609),(630,9187577550176100221080),(631,74961702814824861019668632),(632,123155772538913),(635,190221619183690),(637,190221619118106),(638,1558295504352788506),(640,1728667),(641,15705137307),(642,113259361779727),(662,139102918197276),(663,563013731606028348),(664,1585333595798102089),(665,4722803376016112959510),(666,3615971714397513334806),(667,856684733688636761329962795014),(668,981903480452710471),(669,12322888959833724805134),(670,1121514518004048022),(671,1288072926284922897),(674,1585337444088873040),(675,2007229),(676,1585337444088872992),(677,1585337444088807456),(678,34155733468823776454246414),(679,190221619118139),(686,7674638252319962136712),(687,1884387),(688,1917155),(691,21270183498708504413061611276277768226),(694,132505379938449),(696,1085491219214500000),(701,123705259122711),(712,16175014064),(713,1040449725315334286),(714,103915124400275),(715,11693407034073954409168349163387526339981811531782),(716,7627077366491404415415201427030088),(718,14362542103),(729,9150666052579047956630),(730,74961998034796980729086112),(731,8855486620552029077654),(735,8855446040870610395151),(737,9335133488363441496154),(738,3367548648892260790728930442054176270729756678),(740,139104932864145),(752,4868347824999926533880703590154262),(754,1058459725644046478),(755,1139537714016346311),(757,36572920876629999223046169),(759,120410281820243),(761,1085485721589457035),(768,972895730703859847),(771,123155772473377),(775,8892344073855115559072),(782,131956428775478),(786,98967925956662),(794,132505379938511),(807,1135043459364692046),(812,139104865837229),(813,4722848401019082522671),(815,11585037196439035723823),(816,129206643695786),(817,544985588529848375),(823,9335174027362258354361),(829,1121523865061097589),(835,127008761233542),(841,138555110064257),(845,76171477202652687275352091),(846,3473536),(853,4280040989702083723286),(854,14351864145614343323654),(855,1035945575932190859),(856,14499438098204019736582),(857,14647012050793696149510),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,138553498542134),(863,3449143),(864,128646484713515),(865,3514655),(866,3547451),(868,1711436585998180381),(873,16624574905800796888285198),(874,1035951069798907937),(875,1734183115005916004366),(878,5030617005654120920731282910216344),(882,208915598876732),(883,1540279456911474743),(884,12618036867212570648598),(885,3539072),(888,72845418363038630533013646),(889,70376529477682),(892,2150183023526277184971203076702218),(894,8892299034010014261387),(895,1396148323836420134),(898,4722830383870988599310),(900,3547439),(903,65894057876144377401966614),(910,3547447),(912,1117015862554853409),(915,4612230986971608399898),(924,1008905284121591904),(925,576491542320398358),(926,2596396046595079620666413895909405),(930,14942313105852063088706),(931,15052993570294320398402),(935,1121516168144158866),(937,1085494517279621265),(939,76473413563732295976878113),(942,53199119357155448965939336),(943,3514703),(946,936857583808274447),(947,259997331267128355574866067462),(948,1504313881341321230),(949,80273610948709),(951,3383639),(953,3449175),(955,3514711),(957,1932103070121582618),(959,3383643),(960,409872648215150606),(961,10552551008594010005558),(963,3514715),(964,114363102503110),(965,1035908187906162790),(967,1540281106246066198),(968,3088737),(969,113253321924623),(970,1139543212648259801),(971,1080944184179867760),(973,702641815480746012),(974,1116991675178483832),(977,409872650027139094),(978,123155504037921),(979,3449191),(980,1080987070502019162),(983,1053922586415644778),(984,136904298946777),(986,1040455773166665935),(992,827030392408698227366784401425),(993,9335092956520645329111),(994,1044962121707233446),(996,1288077325875019802),(1001,129758144544970),(1003,576527279736946744),(1005,3449203),(1007,1139531116677652630),(1009,129757607059595),(1011,10551947481162623344672),(1012,563003285842886688),(1014,596749969572003696644126048312),(1015,16712081577),(1016,576509136654090295),(1018,55916176856443621334007830),(1019,65894057876142730685055054),(1021,1139543211977072800),(1025,16174915760),(1026,62128917250127),(1028,8389599292),(1029,3440768),(1030,576493741612023834),(1031,1288115261442097174),(1032,3357667752821003599886),(1033,132506990731433),(1034,136355616964813),(1038,4612231004014038671389),(1039,1612413468148555814),(1044,8523382168583667310797),(1055,103372308143979641864503318),(1056,6937138747480824195413878281789495),(1072,2535600817311215543840439949131810),(1086,190221619183645),(1087,14161633480),(1089,80273610948662),(1091,80273610948666),(1092,38690090862199362336251929),(1094,927840490828922958),(1098,981864992377716826),(1100,1121528813467205789),(1101,8486515704233438339277),(1102,38689205305894383684870173),(1104,72544182955744959367077942),(1106,576510784042172430),(1110,1135006073687965820),(1112,3357703786015062466582),(1113,75264487721594174396022928),(1114,116009685147786),(1115,537328847096122237376208683148),(1116,1013428127618662560),(1118,9150666051479267893455),(1120,132506722181320),(1121,623997044324446741421132202184),(1122,5756032739715620012054),(1123,1013428126947156118),(1127,76171514199765411257778348),(1138,1008923972396064826),(1164,1134992876125462556),(1165,203424282624101),(1166,127558852329543),(1168,1085490669324083278),(1170,511845831598309714870363812961930837426223),(1199,1008885488952279089),(1200,14351864157160289263626),(1201,1414199006430904349),(1203,1777873),(1204,113813011112078),(1205,1360149213027319825),(1206,3383583),(1208,1135030260057432087),(1209,118207567044679),(1210,127008694263965),(1211,94017909022854),(1212,1135030261064409104),(1213,3449209),(1214,123151745507355),(1215,119311441690777),(1216,1288072926284955665),(1217,126458467762203),(1218,119861197545673),(1220,3383424),(1221,1121528813467689120),(1222,8634058125577939419334),(1223,576527280542253112),(1225,1288079525166710798),(1226,576514084523606048),(1227,3481959),(1228,576519583088295974),(1229,544999334170386520),(1230,9298276037806114144312),(1231,972895730972352647),(1232,119311240405195),(1233,977397681265098894),(1234,129207784521866),(1235,4722875446807444709393),(1236,116562259992721),(1237,3547423),(1240,3506304),(1241,3209985700644520198170),(1243,12322933991431280402446),(1244,75263934260694927893184566),(1246,11142315338119512449038),(1247,8043712770668483002454),(1248,1013423728900579470),(1249,118211527385238),(1252,1085491219952566425),(1253,9335137998015416565948),(1254,1040450824424702118),(1255,1121523864993988761),(1256,1139543212648317130),(1257,1121520012542247048),(1259,1085491219751624864),(1260,3514721),(1261,3481935),(1262,1085491219751575712),(1264,9298240005718076661856),(1265,707150362641645626),(1267,3416379),(1269,1134987379708313724),(1270,1008886590141939808),(1271,4868332945538872244789372994633742),(1272,123709756678351),(1274,1040449725382910154),(1275,139103322185881),(1276,279805581928444819058503049233),(1277,16980385992),(1278,3481903),(1279,1396217593001721878),(1280,123709286916303),(1281,190221619224605),(1283,23878351220449002249256985),(1284,9298276004824792498305),(1285,3247018808625516986390),(1286,8855419053355559501905),(1289,1080977166776803382),(1290,1121523315976560841),(1291,4722830383871055749134),(1292,9335038907827156017351),(1293,1396148323769171990),(1294,1117015867252219958),(1295,3416445),(1296,9187451414198067822728),(1297,1121530462063755417),(1298,297135834677144667480610062360),(1299,123709555286161),(1300,14315123807345938333762),(1301,1117015862554927120),(1302,657601420891447347),(1304,1414163272303042586),(1305,132506252435665),(1306,3383631),(1307,1139539912234213546),(1311,36572035410388215885144078),(1312,968388282987126926),(1315,1292577078822649870),(1316,1139543211977138336),(1317,1121520016166224029),(1318,138555109933185),(1319,136355549806721),(1320,1139543210634641553),(1321,136354475286582),(1323,9298167918433735606401),(1324,262473514573395310948597170186),(1325,16980336853),(1326,1013428677374058641),(1327,123709756219537),(1328,13208413754460270542886),(1330,1067469673812541582),(1331,1040455773166624934),(1332,986402131404865678),(1333,1040449725651321031),(1335,1771099121151471960078),(1336,118211795427475),(1337,65289927079803932852248712),(1338,9150670557827942449320),(1339,126454307012635),(1340,70370891841550),(1342,936862535436583047),(1343,1085491217066885277),(1344,129206173802669),(1345,1135039063399211180),(1346,981903480452702406),(1350,68727597629496),(1351,1035947767102824487),(1352,1012721393541574235948188811274),(1354,113812742193233),(1355,138555109154870),(1357,12987084355170791514144),(1358,6308998163284021657614),(1359,14942159963120948363279),(1360,3416435),(1362,4280086008654115258390),(1363,1040455773166624902),(1364,1117024662808698958),(1365,11142315338119445266446),(1366,129207784661199),(1367,455612715245090992391564951686),(1369,114363102060679),(1370,1666400589724663858),(1372,1040451375187288265),(1374,1396148323836420118),(1376,11544125583),(1379,542281210535329704456755609614),(1381,1058466322848465038),(1382,72846488503903778604712080),(1383,129207784038539),(1385,1085484072322023622),(1386,139104395993241),(1388,1008926727349207068),(1389,1080943079298834479),(1390,1666385743700254775),(1391,16980336840),(1392,1040450275608019079),(1393,1121524407836917814),(1394,12322906976431257542670),(1396,128102769434758),(1397,3416427),(1398,123154966257689),(1399,1711436585998622827),(1400,136904298930333),(1401,1085497268072218825),(1402,1117024663614005338),(1403,1139543212648243401),(1404,1135043459364593742),(1405,1058466323049865370),(1406,136355549028406),(1407,10551893424772149936153),(1408,940939013525417482114432458781),(1409,1040449725315760270),(1410,114363102093451),(1411,238046012424206),(1412,14564294856),(1413,968388282987135177),(1415,103365435662481),(1416,123709622509772),(1417,968387729405624455),(1418,136904298930380),(1419,1585329197751205905),(1421,27505239328232134907527185),(1422,1135044010866049236),(1423,15101288648),(1424,13872514559909296537625),(1425,14631461010),(1426,9187577558973267247304),(1428,576504186167099414),(1429,6383294111765882896523),(1430,1117015867252219962),(1431,132506252378321),(1433,123709555318944),(1434,4564077006535383658608659358941318),(1436,14020102025498287628317),(1437,1855545175393804320),(1438,1058466322915647686),(1439,136905573990569),(1440,9664118799),(1441,544997684231667760),(1442,1288061931168702478),(1443,12322934001327489499150),(1444,810742502202146832),(1445,576519582283128911),(1446,70375254458400),(1447,70374851756058),(1450,1558357078010716186),(1451,127007620407462),(1456,132506990739625),(1460,1135030261869674529),(1463,1135039612953886928),(1465,1288061931168702486),(1467,85772108693537),(1468,8523382168583599734931),(1469,126458267345102),(1470,1117015867520983130),(1471,900821639964467334),(1472,262466865186225991416331452422),(1473,1612347497450889254),(1474,11437526291493953937430),(1475,136347831410742),(1476,1139547610023592096),(1477,12987052816778052313120),(1479,13060772240176380764199),(1480,576493741612089370),(1481,3408000),(1482,70377133736044),(1483,55616491349509745386070151),(1484,139103322103961),(1485,15089733922307694616582),(1486,576493191252230170),(1487,118761685926023),(1488,13893214343),(1490,10469425179),(1491,65894427130827613953769618),(1492,8892389113150192607367),(1493,68725987016736),(1494,8486475169637500305608),(1495,1117024664419311718),(1496,71032878391039350506381512),(1497,1058466322848104590),(1500,108202698242195238399959087),(1501,8080642289268698595479),(1503,1585335794821365792),(1505,136904701575337),(1506,129758143275051),(1507,11585037213481465954351),(1508,14942272563556993163270),(1509,15101132957),(1510,9150666051479267508390),(1512,544997684231733304),(1514,98967590600758),(1515,129208052957354),(1516,8671005666816961405067),(1518,103915124400182),(1519,9335174029561080512725),(1520,8707921672962785812686),(1523,262474119626695491017844785186),(1524,14020102025496609914931),(1525,1040450275608510671),(1526,1139543211977146528),(1529,1558298803491651610),(1531,1612416766616059942),(1532,101716369547318),(1534,70370891874326),(1535,8389599340),(1537,8486479672687237652682),(1538,118211593576471),(1539,623996741022914030708003848340),(1541,132506923614413),(1542,1080943082922696719),(1543,1504246261309030447),(1544,12987084341975443939360),(1545,1035926881885814886),(1546,2951834874649145163793),(1547,127008760782983),(1548,139103322185943),(1549,62128917241881),(1550,12766687180113255784481),(1551,101716369547399),(1553,968390482009923719),(1554,128658363768967),(1555,534854176828936409132123234440),(1556,2068998919981883390543564107759622),(1557,1771099123350495215633),(1558,11142090152090762821673),(1560,927827295346475041),(1561,124806650757288),(1562,98967590600871),(1564,14462706768234112671750),(1565,138554573062273),(1566,986405979695562898),(1568,1288072927291637782),(1569,138554908508349),(1570,138554908500148),(1571,1035951066040360999),(1572,247607957310063223079140941863),(1573,16980181149),(1575,1914088672484712518),(1577,123709018439833),(1578,132506990485680),(1579,70427898814747242860322966),(1581,132506722107537),(1582,123709085573277),(1583,1013428677307007133),(1584,1040450824827379878),(1588,13577366650333038387277),(1589,1288072925815160849),(1590,981903480452710598),(1591,136903694917813),(1592,136903762043084),(1593,1117024658647949328),(1594,1288079525166628878),(1595,65288783422205408773849233),(1597,222108463186019),(1598,1085496717980950733),(1599,103915124400267),(1600,129207784546474),(1601,113259361722383),(1602,111225898279992691517685777),(1604,1085470876638642321),(1605,8043753311868605309129),(1606,9187564045425672847533),(1607,138555110105305),(1609,62871706577752443885592712),(1611,118761684885527),(1612,203426094538802),(1613,113260167282715),(1614,9335137998015014060238),(1615,14698479773),(1617,1085496717980573866),(1620,70375254392864),(1621,118211594518678),(1622,10552519480646496944142),(1623,1121523315238314134),(1625,136905572950073),(1626,98967590600762),(1628,9298244509318241452204),(1629,8080646800015084404883),(1632,9298280541962477666508),(1633,1008921229322158224),(1634,1135043460169998426),(1635,136903761952921),(1639,65288967957200140548382856),(1640,136904768684185),(1643,1135043455203942416),(1645,76170628652458287555674268),(1646,1121520013012082833),(1647,128658296299574),(1648,138553096478876),(1650,123709286916241),(1651,138555109154874),(1652,7969898747490334834833),(1655,103365435777184),(1656,1121528814205984944),(1658,136905372663977),(1659,1139544862318485692),(1660,1035907082286850064),(1661,1117010365533331514),(1662,576510784042172438),(1663,66526963753040),(1664,1117024664621359272),(1665,13355929156955920621615),(1666,10469728283),(1667,1121524415823773900),(1668,1058466322915647630),(1669,1116976276444995642),(1670,1117024664621293736),(1672,1080981022584717456),(1673,1135030265225158734),(1674,8634085150470546735193),(1675,1117024659453255708),(1676,1080949682677350433),(1677,14631010331),(1680,65289927187896921448718471),(1681,1085491218744606873),(1682,1085491219280551951),(1683,12618117932005862875158),(1685,132506722099345),(1687,1013424279260496014),(1689,9298240006267967250602),(1690,123709622034585),(1692,119857236647963),(1693,810742502202212376),(1694,1053941280395296874),(1695,1693423836756484184),(1696,1035941169227751463),(1697,132506990739641),(1698,3039519),(1701,1288061932712206361),(1702,1080990361922691111),(1703,157787704016946),(1704,563012083009732650),(1705,1396163716999208998),(1706,103365905481785),(1707,1121528813870317752),(1708,21270183481367067735327128900281384994),(1709,136355549028410),(1710,1819518574713471015),(1711,1008919572671488015),(1712,119856968712215),(1714,74962440806199844895621327),(1715,79170139275279),(1716,91282533493029285021474830),(1717,1288082823701569558),(1718,4722803382066446860314),(1719,86446239810682816666394656),(1722,1914089222441812010),(1723,1040450275608486038),(1724,1085487920612253835),(1725,14351864159359312551942),(1726,1121530463808970936),(1727,14631002247),(1730,14630174747),(1731,1013428677307007121),(1733,1013428674152865937),(1734,123705595469969),(1735,9150593950447943024690),(1737,959354691829022856),(1738,810742502202245148),(1739,4722911482202137485337),(1741,1080962878159519856),(1742,37782510941179011878092822),(1743,13651032017342168522807),(1744,9298244509318241558704),(1746,981868291314892833),(1747,576493741612130330),(1748,13872496542763753201720),(1749,1292566082364039194),(1750,98967926169768),(1751,132505043869801),(1753,11437526291494759424041),(1754,67133518578305132504567109716080394274),(1755,767614100285683728870908674075),(1756,85768417001505),(1757,13208350699117684908079),(1758,16980517037),(1760,86446830160536372779540512),(1761,1080987065535692849),(1762,94909975115782900746747951),(1763,79171347234849),(1764,119860592492571),(1766,131953543487632),(1767,113253590360079),(1769,91282754871981364071415822),(1770,8043483048051938164750),(1771,927820694585720865),(1772,9150566894760553275417),(1773,85771570864144),(1774,1053928084376207393),(1775,8670956114573656211590),(1776,1288149350664634382),(1777,981883686357368922),(1778,85772108308513),(1779,1139543212648358057),(1780,136354072559643),(1782,98967925956720),(1783,10552519480646496944150),(1784,101166680875153),(1786,981888633891168346),(1787,7600761190282103619606),(1789,7563930766829495091339),(1790,138553095847963),(1791,100949475365906288218857486),(1792,10552519474048621871126),(1793,10552519508133482332182),(1795,2176963519569899757590),(1796,8523373161384681005198),(1798,6789194545029046280331),(1799,76169115848285464615452828),(1800,8264825962540426330138),(1801,7600707147089259528218),(1802,8486515702584237998280),(1805,963853889651286074),(1807,1134992876326101017),(1808,70375254384657),(1809,8264992619920727711840),(1810,576509136654090262),(1811,100949475365900790123339790),(1812,4722848401019082498074),(1813,15052930516600733884422),(1814,64986551913254707258335368),(1815,56825306493165181198278796),(1816,24830951459),(1817,8670956116774760267930),(1820,31131869222130632009891854),(1821,1504311682318065711),(1823,7711567773113227837576),(1824,435803256506617749804300730504),(1827,70370489188366),(1831,1058466323519627468),(1832,11585483105583132950578),(1833,8302021239699354034383),(1834,4722848400468722704410),(1835,981903480452202642),(1836,235847391854606),(1837,70374851797018),(1839,3209999211993493667869),(1840,1558295504688332826),(1844,1288055334098911249),(1846,1288149350664634390),(1849,65289853400915678338375816),(1850,576522881690370096),(1851,8043708241232077111328),(1852,1932092074401251350),(1853,1288072927291588630),(1854,1080977167783157775),(1855,1085497266461343889),(1856,132506251927705),(1857,1085494517749383337),(1858,72845344589573134576918664),(1859,1612398074985766950),(1860,1396146123604934675),(1861,139103321661585),(1863,2744448),(1866,123314123386405015691821122),(1867,4722830402015615115286),(1868,136347830943798),(1869,1139534412125569177),(1870,1058465222866903213),(1872,1080917242319331386),(1875,8302016736099256836256),(1876,8523409191831168712905),(1877,132506252288153),(1880,8006841799972263157775),(1881,128658296299578),(1882,4722911471756710117408),(1883,91277847448039477437923375),(1884,1932087675817869326),(1885,108203325476540737525309487),(1886,68727597391901),(1888,132506722082992),(1889,136355549880457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209567 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c413f832302c9 0x3de03d803901ee 0xa6411081f504d9 0xfb41ce85d50452) (w 0x2bfc37189fd13b6 0xc6454b83350346 0x25c20282f719ce 0x9fc315842b0c9e)) (q (w 0x28242fc824b19ae 0x3dc349803900f6 0x291c57f4131803e 0x2a5c5408b77073a) (w 0x9fc31584050632 0x25c34980390bf2 0x193c098832119ae 0x17e4125862b0856))) (q (q (w 0x3dc3498a0904fe 0x1ee00f803900f6 0x9c402f82990df1 0xb6416e8947114e) (w 0x281c2f5807d0dae 0x1b8435f80390b7a 0x16140f8810f033e 0xcb453f832680bf)) (q (w 0x1ec14281e903d6 0x66207bc01f0d26 0x335c0d5833505b6 0x17a098c69302e6) (w 0x193c60a83ed0696 0x3a0c2d184050856 0x67c37189db0412 0x24c0d58a97021e)))) (q (q (q (w 0x1a4c142817319ae 0x17e00f831900f6 0xb5c172826312b9 0x70402f842103f6) (w 0x67c37086bf0262 0x6ac0498a97021e 0x5cc66b831901ee 0x7c349807b050a)) (q (w 0x16142d489fa80bf 0x7c410b80f281ef 0x3ce00f807b00be 0xdac55480611829) (w 0x150407b80af0696 0x7c03d805f1bce 0x11543c040618072 0x58c2868af502e2))) (q (q (w 0x43c0d580f300c2 0x17c0498de71ab6 0x18601c801f00f6 0x122057c10910b1) (w 0x72429180498a36 0x2bc0f4806118e6 0x1ec02f8de715fa 0x3e2030c01f0072)) (q (w 0x5240e6822b0616 0x30ac0498a3f0216 0x345c5bb810f00fa 0x15ac340852302e2) (w 0xa64639826f015e 0x143457a8afd1ab6 0x379c00f80610506 0x18601c807b00be))))) (q (q (q (q (w 0x43c0498dab033d 0x356c63981b102ce 0x345c1848afd015e 0x379c00f8061064a) (w 0x1f601c807b00be 0xc9403e81c90091 0x17c03d81e900c2 0x356c0fd8e068093)) (q (w 0x345a030cafd021e 0x2ebc02f80610a46 0xc540578049003e 0xe400f805f0092) (w 0xcd417580b6803f 0x126349804d038e 0x3a2c02486590515 0x3a6c01c8693003e))) (q (q (w 0x12600f81c70d26 0x1360248ad5003d 0x5c46cf8d450341 0x120459a405f823a) (w 0x13545998cdb0c02 0x1564049805f02c6 0xbac0398d231d02 0x92c66b8a971412)) (q (w 0x2724662881319ce 0xe4024801f038e 0x126c0b14061809a 0x173c2ac857900be) (w 0x25c408839d152e 0x2f2c32784750d36 0x1644202842b165e 0x9fc315862918aa)))) (q (q (q (w 0x71c4e48cc500c2 0x339c01c824b19ae 0x17e026801f0092 0x5440ab80231669) (w 0x8e0e38a0905d6 0x8c0f582f11c1d 0xd2421e86230902 0x137c6918e8118a6)) (q (w 0x13402f85f90bee 0x12401c801f038e 0x47458387608047 0x349432781630a76) (w 0x34144eb8e15080a 0x314c54b8421198a 0x3a0440a89fb09be 0x7c0e38d231392))) (q (q (w 0x71c0ad80230092 0x341c2af401f803e 0x36b42ea85d107aa 0x1a4434a8335043e) (w 0xe400f8c3b0ca6 0xd22011c67908fe 0x8c6ab85ab1816 0x8e33c803908fe)) (q (w 0x1260f6855f00e5 0x13652b8c6f0691 0x17e17a802319a1 0x145414c85350f51) (w 0x7dc25380730ab2 0x136c0b1861d023a 0x30ec01c8cc70bf6 0x3a7419a4061803e)))))) (q (q (q (q (q (w 0x7c61d80610646 0x17c27482f50072 0xd4c03b848e80c3 0x6042cf88c080ef) (w 0x5fc68980a100ee 0xe7c35d8cc7023a 0x13a426d816300c2 0xe400f805f094e)) (q (w 0x344c1a9818080bf 0x57c0bf83dd1416 0xa8415d8971198e 0x68c01c801f073e) (w 0x129c02f81b90666 0x1ea2030c4db02c6 0x85408e8adf1162 0x18430e8c3b03ee))) (q (q (w 0x129c27484db02c6 0x18602f81b9003e 0x17f41a485b1084d 0x8a42ac85d11902) (w 0x279c55083070c72 0x57c5a286df0532 0x16fc10a81b50ca2 0x7c30e8c3b03ee)) (q (w 0x6e40e181a30072 0x19e431f8cd100be 0x13203bc2f500c2 0x15641148c811946) (w 0x1e9c4fe857304da 0x2d140fd86e10dc6 0x25e415d81810126 0x355c2d586bb0542)))) (q (q (q (w 0x162403b839f19ea 0x70c0dc806119a2 0x7c17a805f0346 0x31bc660404d8072) (w 0x10bc490405f873e 0x7c04980a112f2 0x265c40f8ca280c3 0xb6471c87190452)) (q (w 0xa6403bc1fb0072 0x18a40c0858900c2 0x9fc2fc8cf10c56 0x33d401c805f14ae) (w 0xe7c35d810f0542 0x17e00f804d09ae 0x1845768a9d0ba9 0x295c264828107a6))) (q (q (w 0x33d42b581fb0092 0x135c1cf86bb021e 0x17dc1a3801f009a 0x2c72024c03900be) (w 0xd1c02481810b3e 0x12600f839f00be 0x18fc16d85591549 0x2f0c33a867d0066)) (q (w 0x1ee194866e80bf 0x173c6f785591a9d 0x312c56f83d50346 0x1ec33c863f0046) (w 0xa6402f83430bf6 0x43c61d803903ee 0x12430e804d09ae 0xfac2134023803e))))) (q (q (q (q (w 0x16941a4865118de 0x2f0c14c805f0046 0x43c0fb8c3b0072 0x13426b80490c3a) (w 0xbb42134023803e 0xe41f58679167e 0x170a02fc01f1876 0x112c24d816308aa)) (q (w 0x352c1a582150c76 0x265c3618aa10aea 0xb6438c871b0e2a 0x13426b810f03ee) (w 0x1874011833903f6 0x12461d805f0c7e 0x1ea203dc589003e 0x8541ce85190a9e))) (q (q (w 0x1e1c1798d4b04a6 0x1ec38d867d0d86 0x194c2af829905b2 0x8c19c81fb00be) (w 0x187461d81f7021e 0x13426b80390092 0x33c2f04023803e 0x36b412883971c72)) (q (w 0x94c2e8833f0452 0x1874087856b0abe 0x109c01c85fd09ae 0x3802024c01f1876) (w 0x8546f8851915da 0x18e43f089ab1a96 0x12419c80330ab2 0x18fc338866d0532)))) (q (q (q (w 0xe421383eb12ce 0x43c0fb8c3b0046 0x7c02684d70c3a 0xe542fd8b088067) (w 0xc7c32986770d32 0x17ec3e9404985da 0xe542d38c71067e 0x312a02fc67709da)) (q (w 0xb6410a81f10f8a 0x1f844d5871d1a96 0xa642ac855f0c72 0x18fc336869100e6) (w 0x187408781f700be 0xbcc0f4804d09ae 0x7c61d80490066 0x2102019c0390046))) (q (q (w 0x24845d889330d46 0x265c3bb8bb90f1e 0x7ec16c87190e36 0x6042c483950c3e) (w 0x295c1768d7d0cee 0xa8425387ef0532 0x135c1cf86bb021e 0x58c2fc801f009a)) (q (w 0xcc01185f718e2 0x32243d240498072 0xa2473f405f8346 0x1f66a1867680f7) (w 0x93403b80610c55 0x157c2e880730532 0x1f42c4859f0302 0x43c15080390092))))))) (q (q (q (q (q (q (w 0x135c019839f0d76 0x1752024c01f009a 0x2684030805f038a 0x18a4313826f0656) (w 0x135c35d810f0072 0x16140c04061803e 0x1d9453781f103f6 0xa24311838900be)) (q (w 0x233c1a4826f0656 0x19b403085f90bee 0x43c024867108fa 0x8c019839f0d76) (w 0x7c01c804d09ae 0xce0508c748047 0x181c1148b1b0519 0x312c19f8b7d0baa))) (q (q (w 0x28ac1378af70f2a 0xd942fa81650512 0x293401c8a4f1bce 0x58a024c01f0046) (w 0x30ac083811d0946 0x28ac1378a530c0e 0x312c02481650512 0x8a44e589d10af2)) (q (w 0x11fc1a483d50baa 0x17d46f3836519ee 0x7c0118a4d149e 0x2f141f640498072) (w 0x1f7438489db04d2 0x2bcc202826f0fc2 0x16846b289210142 0x17d40b2847f0092)))) (q (q (q (w 0xe46f3836519ee 0x7c0118a4f149a 0x18fc25e8a52809b 0x29346f3836519ee) (w 0x7c0118a4f0072 0x156406f404d809a 0x101449080a1009a 0x1242d08af31aca)) (q (w 0x59467b826f08fe 0x29342fa8de706ca 0x7c0118a4f0072 0x59413f80728093) (w 0x2934527804d8bea 0x93c01c801f0046 0x8c5268a4f0072 0x7e024855f003e))) (q (q (w 0x372011c0951c4d 0x10544fc401f803e 0x12672c89b08073 0x2fa2030cc8f0595) (w 0x26245c88b4f0ff2 0x88c0ab4077803e 0x12203ecec30b76 0x2ca2024c01f0142)) (q (w 0x7c73a40af803e 0xe4c1ec8150816f 0x33e0f584610202 0x37e00f8e8f0a75) (w 0x73c0e881cd0da5 0x115432083a881e7 0x17a45ca40f7803e 0xe9c27e40f9803e))))) (q (q (q (q (w 0x5ac1f4410982de 0x4c61a683ec8217 0x3ec14c82650179 0x136c0a840bd803e) (w 0x43c0b188490202 0xc020a4c107023a 0x9943d986b503ba 0x2e6c6bd820b03f6)) (q (w 0x52405e8abd05b2 0x23dc485888b1222 0x197415480a1013a 0x1f2c3c9829905da) (w 0x202c35f8dcf1312 0x52600f86eb0d8a 0x4743298a2302c5 0x352c05e89151092))) (q (q (w 0xa644348c9b1ca2 0x52405087931b9e 0x26c437586c30d8a 0x37da0a4c01f05da) (w 0x70c0508849021e 0x1e4c0a481a3037a 0x19f20a4c01f0512 0x524641415b97ee)) (q (w 0x59e00f85488293 0x19aa0b9c01f0cd1 0x7c332417f803e 0x60e00f86668303) (w 0x18520ccc01f0c35 0x7c34741b1803e 0x71600f8616836b 0x152a0ecc01f0d15)))) (q (q (q (w 0x7c2a241dd803e 0x7de00f868c83eb 0x2d3210ac01f14f1 0x7c39d4217803e) (w 0x88e00f87f08443 0x263a125c01f1311 0x7c2cc4251803e 0x98e00f86ea84a7)) (q (w 0x2e4a133c01f1015 0x7c4d84271803e 0xa0600f869c84eb 0x2e72146c01f1111) (w 0x7c5fe429d803e 0xa8e00f8b008543 0x2662152c01f1329 0x7c1d442b7803e))) (q (q (w 0xaee00f8c848573 0x14ca161c01f1951 0x7c5c842cd803e 0xb7600f865a85a3) (w 0x227217bc01f1ab1 0x7c69f42f9803e 0xc1e00f8a16860b 0x203218ac01f1ad9)) (q (w 0x7c6d34319803e 0xcb600f89a68657 0x1f5a198c01f1ba9 0x7c59c4333803e) (w 0xce600f8df6866f 0x1c121a6c01f19f9 0x7c5a74365803e 0xe9e00f870e86eb)))))) (q (q (q (q (q (w 0x396a1d4c01f1821 0x7c6b443c9803e 0x3ee00f80fa87a3 0x3a5a1abc01f06ad) (w 0x7c18b43d3803e 0xf5e00f8b4a862f 0x1cf201dc01f0075 0x7c54d43d9803e)) (q (w 0xf9e00f8e4687bb 0x1bca1f4c01f1c49 0x7c70943eb803e 0x103e00f87ec8813) (w 0x365a210c01f1ca9 0x7c6c74427803e 0x10de00f88a48863 0x384221dc01f1ced))) (q (q (w 0x7c714445b803e 0x123e00f8e208917 0x2b1a25ec01f0b2d 0x7c06d44c9803e) (w 0x135e00f8eb481b7 0x159a124c01f0491 0x7c23144dd803e 0x7e00f88c488c7)) (q (w 0xcaa271c77b04e9 0x56407d44e58626 0xa042ad8d7489d3 0x249c258893089d7) (w 0x26fc627828089db 0x23b227cc34b125a 0x15ea27ec8ef056e 0x162c5c14533838e)))) (q (q (q (w 0x14ee0478a948a6b 0x23bc4768dbb1191 0x152614c82208a8b 0x10822a5c1a910e9) (w 0x14c429b45538532 0x14c613a878713b2 0x234c29bc1a9042d 0x237475e88df1832)) (q (w 0x15564648863094e 0x210c46981b3042d 0x129c2aa84db09a6 0x129c10b41b390c6) (w 0x15965a08b448aab 0x14de43184a70a6d 0x16722b3ce8b1041 0x9d43bb878f13ee))) (q (q (w 0x6cc0b184a711a2 0x16722b7c53711a6 0x14342b744e789ce 0x234229bc53711a6) (w 0x9d43bb878f0f62 0x15be0d98163094e 0x15ce46981a91755 0x237c43184a70ade)) (q (w 0x129c2b9456f8a6e 0x15bc27388df10c6 0x23220d9c1b30a6e 0x237c43184e79d7a) (w 0x6ce0d988dd0a6e 0x1b9229bc2010669 0x1fe40e085370612 0x129c546824b05b6))))) (q (q (q (q (w 0x2bc446e456f8366 0x237a2b7c1b30ade 0x15be0d9856f0a46 0x1e3c2b9c77304cd) (w 0x16602c8e608b03 0x6b442182f50a6d 0x15bc2aa88d28b2f 0x1894022855c8aab)) (q (w 0x20840c6831d17ba 0x6b40d785971086 0x15bc46981b30aaa 0xc34173455592ce) (w 0x20240c082130622 0x220446a8b87151a 0x58a109c8dd094e 0x312c46884d9183a))) (q (q (w 0x210c10988df0a32 0x1fac3bb8787035a 0x15541258275042e 0x15bc46981b3094e) (w 0x37c46b41b39192 0x108c46681630746 0x21c2ae84051352 0xc9466384db09c2)) (q (w 0xbd419a8bdd008a 0x327c29788d081bf 0x19f459f85b10c7e 0xc945ee88df01be) (w 0xcd418481a910c6 0x208206fc1a305ea 0x322c62542138356 0x6a443185190a4a)))) (q (q (q (w 0x1d5a173c96711a6 0x27ec5248e8b1572 0x259c0d182e70a1a 0x148c0d2886285cf) (w 0x108e42181ad11a6 0x6a40d3856711a5 0x6bc46944e18846 0x138443185230a5f)) (q (w 0x28745e888d68aab 0xe1417388db16ae 0x2143ae855d08ee 0xb6c1758bf90c4a) (w 0x165c587853711ba 0x15544108047064a 0x1494625852311a6 0x68c21184e110c6))) (q (q (w 0x218c0d488d285cf 0x11341848e988847 0xb9c46f81a30a6e 0xbd427388dc889b) (w 0x13542ab8ce5089a 0x113617388df0346 0x297c46881610791 0x69c410844d02c6)) (q (w 0x58a0b0c1a51086 0x584211444d8792 0x404312416190c6 0x68c10080d28847) (w 0x68c0c483348403 0x68c71f818982c2 0x68c71f4477818e 0x80423b80cb0846)))))))) (q (q (q (q (q (q (q (w 0xcd2100c1610346 0x58410080c30316 0xa444140c38346 0x38fa100c06901d2) (w 0x6ca061c1a30186 0x11de0d181570346 0x30c0d1818901a9 0x108c0b040c388ee)) (q (w 0x3902061c4770186 0x5040d182eb0c4a 0x5845fc8085028e 0x2145fc41898186) (w 0x63a211c0c302c2 0x18945ee80cb0402 0x5840d182eb05e2 0x80621180c30272))) (q (q (w 0xbd40168a1d1009 0x339446980cb0186 0x26a4466856d11b6 0x108c160862501aa) (w 0x68c100814f0206 0x58a016c1610312 0x9741a489c319fe 0x234c016888300d6)) (q (w 0x354065840519ca 0x2fe431288dd17ba 0x40c07e82f505e2 0x108c100814f0582) (w 0x5840d180c30312 0xb9c05988de805b 0x220c035825c8187 0x63c08180fd0692)))) (q (q (q (w 0x237406181610346 0x4040618e2e8313 0x23740b0818917aa 0x1dbc3bf8c1c8187) (w 0x58c50e81730fd6 0xb6c0a5849f0c82 0x5dc5ee833511a2 0x1a444180e901e2)) (q (w 0x237c0d188dd0186 0xf4023816105ce 0xb405c80bf008a 0xb405f88d301be) (w 0x58205cc1611b1a 0x2f740b040c39b1a 0x14da06fc02d008a 0xb406f81a3027a))) (q (q (w 0x7d43c881728313 0x34424f8405143a 0x54416d8bf904fa 0x237c0d98501170e) (w 0x165c46e80b905ce 0x63c0c480c311a6 0x2e60d180df02c2 0x21c0428bf9087d)) (q (w 0x6240b081a30172 0x50c31283348173 0x2e40b081a30202 0xc5a016c02d01be) (w 0x31ea05cc5dd074a 0x58c07b80f9096a 0x235c7548b87151a 0x25c13c8b430172))))) (q (q (q (q (w 0x274c16d88dd115e 0x143c1c988d102ae 0x235446d84450886 0xb9c46f81a31196) (w 0x1014016882102c2 0x25e46683db12ce 0x58404b8e810a5d 0x208204bc02d1042)) (q (w 0x58404b8c5d0a5e 0x14846294097805a 0x20840b080970a5e 0x162405b4097805a) (w 0x231c0b8844c816f 0x14dc1c388d10272 0x155c0c58bcb0a1e 0x25c0d188c90ade))) (q (q (w 0xb441081af11a6 0x10e4109402d82c2 0x5840d185571796 0x25e2b7802d1086) (w 0x210c04b81ad11a5 0x6fc6c5402d805a 0xb42ce834c812f 0x30e04782148173)) (q (w 0x232206fc56f012d 0x143c46840b98172 0x109445c40b98172 0x5860e08bcb0a42) (w 0x35dc2ce40b98172 0x14e40b14189820e 0x1414011841507de 0x143c28e8a4b1372)))) (q (q (q (w 0x236c2b780df1042 0x236c19688ae8367 0x6fc62f88cc837f 0x20820dfc8db0b16) (w 0x6cc46e81bf01be 0x236c09a875f0ade 0x148c46f81c111ae 0x167209ac56f08a6)) (q (w 0x208429f8e8112ea 0x233409a802d01be 0x20d9c2750d86 0x7bc31b863d055a) (w 0x6c27a8bc90f3e 0x2b941f680d702de 0x14fc4c089b7086e 0x232c44088210a0a))) (q (q (w 0x1d7c36188cd005a 0x105413387db04ea 0x236c06f88cd1042 0x4d42b588d10366) (w 0x35e62e80018a1e 0x15bc2ab81bb0171 0x292a000c00101ae 0xa641f540b98382)) (q (w 0x37e049830681af 0x239c47488e505f1 0x364a09ac16310ca 0x6ce240815116fe) (w 0xb4a0dfc5ed0369 0x234200cc2d50032 0x34a100c8c9086e 0x16bc1cc8287015a)))))) (q (q (q (q (q (w 0x312c2b6875318b6 0x24002828902ca 0x32069c325073e 0x84e21f82eb05e2) (w 0x22c07e818f01d2 0xc946de80d30f4a 0x68c29285190a4e 0x11c2ae40d38012)) (q (w 0x976144856d0692 0x484435866310c9 0x84a143c39f10f2 0x1444436828701fe) (w 0xa1e004808d04ba 0x4d2156c28914a1 0x84c09081630cc6 0x3fc2888927127a))) (q (q (w 0x13c4143825d0352 0x68c30382ad011a 0xb9c1cf8dbd0012 0xf40ab40d381a6) (w 0xbc400540ff983e 0x8940ab413585d6 0x1644314800b0427 0xcd434b82c5063e)) (q (w 0x6a43cd4287826a 0xa41ef42d393da 0xb4c01e825d1b26 0x36f42788287011a) (w 0x68c3038289055a 0x5c42a9408d81a6 0x307c44388950f5e 0xa240b2833501ba)))) (q (q (q (w 0x27b40d7800e84bb 0x1c1428334855b 0x63c08082ad183e 0x68c0bd825d0116) (w 0xc94293851901a6 0x22e1738dbd011a 0x25fc0ab838d18d9 0x2c080843f024e)) (q (w 0x4d41438349050a 0x34c0d1808b0006 0x23429385190a4a 0x354c0b1408b9b7a) (w 0x98c0fd8c6d0e3a 0x1d4c62d86d50716 0x14941a4856d0b22 0x17c06e82db0a4e))) (q (q (w 0xc943d285190512 0x22e04582e7011a 0x1a1a046ccef0409 0x29f2069c00314d6) (w 0x1a1c10c83851a1a 0x28541b181ff0afa 0x5ee4d283c50692 0xc1a4808d03fd)) (q (w 0x4920bdc1a302f6 0x8666558ab909b2 0x2a12ec3891399 0x3b0c2d486590582) (w 0x4d40aa42878b4a 0x1614668838d0cb2 0x2112143c25d050e 0xa1c160c84d1b3e))))) (q (q (q (q (w 0x11a410c8163024e 0x68c0018009011a 0x156413387db035a 0x1464192817b0692) (w 0x1494293808b05ce 0x20ac16d841c8433 0x2cb2143cd9f157a 0x208c60e80471442)) (q (w 0xb0407e828711ce 0x2ae40d18163023a 0x68c0ed808d04ba 0x2362ac81af035a) (w 0x44611834f1091 0x1e1c3ed808d0a9e 0x8641ba871d0eee 0x5c4131827504ce))) (q (q (w 0xc94625884d06f2 0x13c401f884f0a4a 0x20f442888450f4a 0xf9a008c5610976) (w 0x5c406e808d817a 0x148c28c892711d2 0x219433188788433 0x22c4426425d90da)) (q (w 0x129c12e81a5108a 0x68c21c8a271712 0x13c4173857b16ee 0x13c428689fb02c6) (w 0x97467288b884bb 0x2ddc278851b0a3e 0x6b410c425d8346 0xa1e12e82e7021e)))) (q (q (q (w 0x149c292801102f5 0x1b1414c8bc710aa 0xb9c1318845109a 0xc9406e808b0a32) (w 0x2f5c143825d0a46 0x3ec1ce88550452 0xa640b8854f178e 0x9d43628787108a)) (q (w 0x1464143884d04c6 0x4612e80dd05ce 0x211422a817106e9 0x167410c81ad109a) (w 0x1464173801102c6 0xa64473401184ba 0x98a0bdc2210b02 0x15842c142198e3a))) (q (q (w 0x1c746a9865903e2 0x58c13182db05ea 0xe1c1c98ea9184e 0x137c62987570722) (w 0x68c0f68dbd13f6 0x143428f851b0022 0x32d20f6c2e70c0e 0xbac3ce8de30cc6)) (q (w 0x373419a425d85ea 0x58c12e8c27063e 0x3aac1c987571d52 0x3a6c28f850d0a36) (w 0x7b417380110346 0x27ec62986070aa2 0x7b600886070a3e 0x460f68e8b0021))))))) (q (q (q (q (q (q (w 0x7b622a84510f1d 0x1ad40f9827704d5 0x23412ec19512c2 0x1c24187830b0462) (w 0x22ec131832b01f6 0x23ec49d88e902be 0xb9c0d48897126a 0xc6c123826884ef)) (q (w 0x18e2143c2fd055e 0x8ac160c1ef1aba 0x1cdc143830105ba 0x7ec0fc86b70f3e) (w 0xb640b6819302d2 0x1c2414c808d0442 0x1f6c13186c50e3a 0x2e3c31c428784ce))) (q (q (w 0x1e7c15782b30dfe 0x8ac11886b704ba 0x644210832b01f6 0x1f6c1438119022a) (w 0x98c13387090e3a 0x21dc06e81918532 0x2174438886710ca 0x9de173868104ee)) (q (w 0xa92045c0110116 0xb410b4287880a 0xace2b788d3094e 0x2a32146c6410519) (w 0x1f6c13342d385ca 0xb9e10c82d885ab 0xa32020c0410299 0x1054098428d88aa)))) (q (q (q (w 0x287c13842f9936e 0xc5e2ee84ea8617 0x2dda06fc27901bd 0x10b452e432d98a6) (w 0x28c4d483fc869f 0xe260498214870b 0x20ca1c5ce7904e9 0xe4641088311b76)) (q (w 0xa401884ff0805 0x3b423580ed024e 0xe9663a8ada8733 0xf1624a84991509) (w 0x6b442243df8732 0x1e644d5819e882b 0x146430389ef03ba 0x7c410281e91506))) (q (q (w 0x157c06e85d516ae 0xef417d806b00da 0x2cf42028acb011e 0x75c0ed85d880d7) (w 0xa456989a900d6 0x117c56583bd167a 0x1264076810707be 0x28b431e406b8732)) (q (w 0x1ebc441878b0ab6 0x776076844b0052 0x1e5c3c580df001d 0x774201400f9106) (w 0x22d453382670fb6 0xe6424c806b0ac2 0xae433d883687bf 0xe442ad85350b12))))) (q (q (q (q (w 0x99c3d380df1066 0x6bc0cf439183f6 0x107641a893b181a 0x1c740fd89ff0721) (w 0x6bc1c4439184c6 0x8521c4c831126e 0xe4401684239682 0x9d4361841d0712)) (q (w 0xc1c280dd154e 0x112c0838ad307be 0x158422f8499092a 0x108a1efc06b0732) (w 0x107409183910f4a 0x41c06e800f0712 0x1b0c24a80ed0896 0xefc45a8a6704ea))) (q (q (w 0xe64035856107be 0x100415680c2801f 0x41c00786351566 0xefc22f849901da) (w 0x1002007c39907be 0x26a413387db03ba 0x299c22f8499001e 0x15841ef83bf116a)) (q (w 0xe641e2839900d6 0x20cc2318838801f 0x208c412882f1036 0x30e31a8ab280d7) (w 0x100a0eece530801 0x774200841f078e 0x4941a780a683bb 0x125407681dd0052)))) (q (q (q (w 0x77600783990932 0xe6424c8b3d1645 0x17621a7c0ed03ba 0x75c0ed834f07ea) (w 0x75e0ee80ed0052 0x1004201842510fd 0x3c1cc849903ae 0x155c23a8a0083af)) (q (w 0xc09281dd838e 0x125400780ed03ae 0x9e475b400f8732 0x20b449b88e91276) (w 0xb0c38488d31272 0x106c6a640ed84c6 0x125c26789a283af 0xefc0bc850684f3))) (q (q (w 0xe46007849a869f 0x13e42a2817107cd 0xf44137862d0b12 0x99c13187a70e12) (w 0xfdc047855f159e 0xe665f5834f0906 0xb6414c8dc711d1 0xe24700802d03f6)) (q (w 0x99c35f82750d86 0xe641ff842f0713 0x2fac1a780dd02c2 0x23b40b8808c8733) (w 0x23ca1e2c8d71256 0xa6466888f114c2 0x7ec2ba82d90b12 0x23441a688c8878f)))))) (q (q (q (q (q (w 0x1afc1e283c7005a 0x37408382670f4e 0x3c1a78beb0696 0xf1e0018127024a) (w 0x23444648d9d11bd 0xf1a1efc02d11a6 0xe4400781070732 0x126a1c8c003024e)) (q (w 0xc093800f078e 0x2c1098b608733 0xc7419080b5026a 0x17cc1a48103031e) (w 0x1c41da80670732 0x4940dc83910782 0xe22033c003024e 0x5840dc8e3f13ea))) (q (q (w 0xe141da834f01ba 0x4fc4bf84cf076a 0x19c24b813b0282 0x4940938107001e) (w 0xf6c06640678006 0xf9a038c0690106 0x84e06e80b59906 0x25fc0dc807102b2)) (q (w 0x7d41d2892680e3 0x1b0c4ec870904d2 0x1d413a82630452 0x8f406e80a91906) (w 0x136419f84d5094e 0xd3e4bf80830a2e 0x2c1a782830ab9 0x63c71f831d0642)))) (q (q (q (w 0x4fc4bf808300e2 0x49c083813b0282 0x19c00181250372 0x37243af83ee80e3) (w 0x37464180b504ea 0x8f405ac49b0696 0x2c2348157008a 0xc741908bcb026a)) (q (w 0xd1c0418517031e 0x2d209dc1b90686 0x4ec1a4810708ea 0x1c40338107024e) (w 0x8f464f8003024a 0x19c02580451796 0x301a05ac003024a 0xa2a09dc2a70a32))) (q (q (w 0x31fc0c7808100fe 0x6e409e80b51c1a 0x4d205ac003024a 0x6e405a81571656) (w 0x2d60388003024a 0xf141c483070001 0xa2e641813f9572 0x34c1e8870904c5)) (q (w 0xf0c069c0dd0ac2 0x1d41ea83490516 0x37c406e80a91906 0xcd41378081049a) (w 0x377c06940758372 0xe6a069c0030772 0x143c64f84451776 0x9bc081813701a6))))) (q (q (q (q (w 0x404005821f161e 0x34e0dc8139066a 0xd2209bc0831bf5 0x9a41148137027e) (w 0x4de08382630e12 0x1c241f78d4104d5 0x4fe13a82630ebe 0x2a464180d3026d)) (q (w 0x1d40058b0f01ba 0x49c083833504de 0x4e403880670372 0x49405a81030202) (w 0x97c4b540758006 0x62c03a40d39a9a 0x1141094075816a 0x31fc0c3813502ae))) (q (q (w 0x2d60ac81b90642 0x4de0ac8b0f0425 0x5640c3c10707cd 0x9360ac83e68317) (w 0x374641818b00e9 0x1184005418b80ce 0x6e419a8df10192 0x4f419780ca8193)) (q (w 0x3740a483e68517 0xa9c165847f0cae 0x33408080471896 0xcd46f880c90016) (w 0x5640dc818b0516 0x2d409b806500d2 0x494033807100ea 0x273a032c1070006)))) (q (q (q (w 0x11422040718b5a 0x17dc4bf8ccf0096 0x3a045b08da10c5a 0xbc41428335064a) (w 0x11e40ab404b8372 0x200c4bf8349175a 0x12c2d185af044a 0x12e0dc82f1050a)) (q (w 0x20c34387e3031d 0x136c4bf84d90b72 0x2ba4310846106e6 0x118203ac1010006) (w 0x20e001804f1182 0xe3424d813b08d1 0x20c1a284d902ae 0x2c0808075139e))) (q (q (w 0x6e4706828904fe 0x320c0c3407598fe 0x56403480cb0107 0x4d413f8081031e) (w 0x31fc03a8139027a 0x19c03280dd0096 0xc09381250372 0xb6c2a488868097)) (q (w 0x12c08381231106 0x22412d8acc80cb 0x19c126818e80cf 0xc843ae8c831d02) (w 0x1940938029183e 0x4e40dc810701ba 0xb5a032c32f027a 0x299c60981fb0432))))))))) (q (q (q (q (q (q (q (q (w 0x2fe461a8c33024e 0xbac16d8107000e 0x1d609181e480cf 0x2062c385130711) (w 0xf7c2a48b2d02f5 0x2042b081631596 0x30c20286f113ae 0xbc01880291566)) (q (w 0x19c6de8075024e 0x50417a806501ba 0xb6c02581070372 0x6f41448e84805f) (w 0x29d42fb829e8063 0x2e12032ca750c06 0x57c19540678226 0xb3c0c1408190de))) (q (q (w 0x20604088e88113 0x70c437815f08b5 0xfba05ac1a3037a 0x3c6bb40c38262) (w 0x11ec56940c997d6 0xcec19e8adc819b 0xdac066412585aa 0x2382066c3bd0192)) (q (w 0xd440644125824a 0x32426589a28263 0x494465413586d6 0x26c0b7819c824b) (w 0x160431f8cb2826f 0xa8209cc3eb0442 0xfca09dc84f021e 0x88c0b1413d872e)))) (q (q (q (w 0x20e20a0c34b06d6 0x6b40d5893f0706 0x16c4b0417b9c3e 0x30a20c1c1250092) (w 0x12bc02a816b002e 0x160410a82a10716 0x5fa0c3c12508aa 0x26ac131417f8b16)) (q (w 0x1ac42058c388317 0x1d7c08c83ed07e2 0x8960928275042a 0x69c49d8a5f1069) (w 0x93643b8d190352 0x37212dc3090601 0x34d462f428b8092 0x9d43af80c2853f))) (q (q (w 0x19e0fd80668187 0x1ae42e0801d04d9 0x4941e6874714b2 0x6ee0dd829e803b) (w 0xf9a14fc4a70b01 0x49411a42cf9cfa 0xb5609284b4846b 0x1ada19dc1250d65)) (q (w 0x49435c433d824a 0xd3e0928a908687 0x1d121a0c1250681 0x4945144351824a) (w 0xe16092874686e7 0x1ac21c8c1250d59 0x4944304397824a 0xe6e0928b9a8733))))) (q (q (q (q (w 0xbda1d2c1250b89 0x49454f42f7824a 0xee60928960876b 0x31221e0c1251af5) (w 0x4940ba43c3824a 0xf160928e9482eb 0x12f21e3c12507b1 0x49423143d9824a)) (q (w 0x926092824887bf 0x13721f8c12508ad 0x49412e43f5824a 0x496092819084bb) (w 0x12a0c8c17d1a71 0x10ac260404b8012 0xf1e0d483c687ef 0x29a2205c2fd04d1))) (q (q (w 0x28c6e9441d877e 0x2461e441f811e 0xe3c24d4423877e 0x140456f83610802) (w 0x234c58b8820871f 0x270c1fe442591b6 0x141c23a800f1432 0xddc4b383fc8873)) (q (w 0x21bc19b88e886ef 0x4c219bc9e1127e 0x6bc6234441877e 0x327c37e806b083e) (w 0x157c55682630e12 0x181c28c85130882 0x108c20e80a301ba 0x142c1964423805a)))) (q (q (q (w 0x108c196c50f13e2 0x119a211c41d0146 0x2c2c1df85070012 0x11061df8b1f13e2) (w 0x3c1fd89c300d9 0x1aa036c41d077e 0x3b420f833703ae 0x108c20e80a3084a)) (q (w 0x1c2413a89d90882 0xbec12587f904c6 0x200a076c0dd0abe 0x98c38483d104de) (w 0xd8464f834901da 0x157c17d806d1432 0x107404780dd0262 0x33e2036c45f077e))) (q (q (w 0x28e051841f01a6 0x30f41df806d0a0d 0xbea004c3bf0012 0xadc418406d8abe) (w 0x1b0c734883319f2 0xaf4303834b04ea 0x5641df8d790806 0x1b4004806902f2)) (q (w 0x154c41140d381ba 0x6747348b411066 0x3b606e82750d86 0x75e036800902b2) (w 0xec3aa85df0755 0x1b0446483431a06 0x220466f88d911b6 0x9c4575811d022e)))))) (q (q (q (q (q (w 0x4cc1c788de857b 0x1b14034817902b2 0x374036800904c6 0x163471582b68267) (w 0x22142a281fb0686 0xade2a988f111da 0x36cc2db89cf12a9 0xb6c18483a5161e)) (q (w 0xa6419580e304c2 0x21540fd80fb0dfe 0x250c4a588ef10ea 0x45408782b7113e) (w 0x4c15e81630266 0x1b143d38107033a 0xa8436187090e3a 0x75c13a826304ce))) (q (q (w 0x56402984f307ca 0x1b406980dd02f2 0x1abc00440138012 0x7ec74482b68267) (w 0xf9c47688ef013a 0x1e9c131871d011a 0x38c12e41d784ce 0x250c477887504e6)) (q (w 0x65415b83d1113e 0x120c0eb81150232 0x1c2436287a70266 0xb4126826304ce) (w 0xf9403680d30026 0x5e40ac80dd00a6 0x10b447440138012 0x24c43288230352)))) (q (q (q (w 0xffc0ac83e7017a 0xb408e80dd02f2 0xefc0098b0302c6 0x2b7a029c00900d2) (w 0x2403483bf12d2 0x237c189831880db 0x37436088631192 0x34c08e82a081a7)) (q (w 0x14c0bc815900da 0xefc0098b0302c6 0x4ba036c00900d2 0x21bc474893f0532) (w 0x47456f8509059a 0x10144b4817902b2 0x2c0c0b1805307fe 0x1b403785d514ca))) (q (q (w 0x4c0048069077e 0x2d040c5819c8267 0x19d446e41d7885a 0x4cc0eb88d309ae) (w 0x15e45328e4f08fe 0x1b417d85d50cc2 0xffc0b1840500a6 0x1a40098b030806)) (q (w 0xefc004815900de 0x4e09288f48013 0x14e0d488ab1292 0x256a036c435079d) (w 0x6bc41c806d00a6 0x13545994053927e 0x14c036c17b10b6 0x68c03640538346))))) (q (q (q (q (w 0x14e02980dc80db 0x21c0d183db01a1 0x2da449f81af1072 0x254475d895a80df) (w 0x2b40108c250062 0x20e45b4806f01ba 0x99c3d38957035e 0x1b449f88df00a6)) (q (w 0x1704134402192ba 0x104405083ed0332 0x9bc144895b01ba 0x1c243e589db0042) (w 0x255c131824b0502 0x6bc41c891500a6 0x86036893f11be 0xa244ad801301b9))) (q (q (w 0x4e46f88ab1292 0x63c0a58501093d 0x27ac07e8595066a 0x1bc06a80a5008a) (w 0xd1c0d189a90026 0x216c5b480870352 0x24fc0d78839035a 0xb24622401380da)) (q (w 0xbd424f867902a2 0x216c009802109b6 0x68c036893f035a 0xd241b489ea8027) (w 0x27aa010c10301ce 0x53c1a4802714e2 0x128c24f802106f6 0x4c4bf81a316d2)))) (q (q (q (w 0x842198c528043 0x860bd885b0026 0xe4c1c38a73174d 0x314c2878bcb0a3a) (w 0x69c0d7887b127e 0x216c4bf80211072 0x4e0d1801302f6 0x865e8897314c1)) (q (w 0x1232018c9f10aad 0x109c11082750c66 0x85a029c2e50226 0xd34498406d835a) (w 0xc0402d830280df 0xc4412281b4815b 0x244c17288488227 0x6660d788348267))) (q (q (w 0x13aa0ebc4110991 0x64c1e442498492 0xd4c75c8274849b 0xa0620382c284e7) (w 0x85a08fc397023d 0xee415bc3730972 0xaf613a86c3026e 0xb62166c10f015d)) (q (w 0x1c7414c86ff0256 0xbee16d85488257 0x1c24186823104b9 0x234131832b01f6) (w 0x18aa12ec02d024a 0x17e42af8e7f17c2 0x215412e8857191a 0x37442281710aa6))))))) (q (q (q (q (q (q (w 0x2144016823f04fa 0xc0e0be884d107a 0x34ec176831d00bd 0xc4419542ed8fde) (w 0x976016812504ba 0xbce14182f30669 0x211418cc17104b9 0xc0c176885701ba)) (q (w 0x1e94426883d10a2 0x37942a0803f02fa 0xa6439342ed835a 0xc94422885b02e2) (w 0x4642a443038612 0x216441e88510a62 0x97406e433782e2 0x37418c8414868f))) (q (q (w 0x20f4428805f10ae 0x3794181817d0a82 0x21441a3405f805a 0x5c46f2817d107a) (w 0x6b42a0803f109a 0x103c21788488633 0x59442d8641066e 0xa2406e855310aa)) (q (w 0x1e940b8831910ae 0xb6c0168de50606 0x2134176885900be 0x10540d68541007e) (w 0x17e25d884e807f 0x18e41c885690d69 0x73c14c822b0462 0x23cc16988f482cb)))) (q (q (q (w 0xbb6249816485a7 0xcfc14289f50b69 0x15c426884d31182 0x2f42181c42b13ae) (w 0x230c459431985ca 0x37c47114237846e 0x23a417d8337866a 0xfc02f810f0346)) (q (w 0xa6421842fb805a 0xdee62382e686d3 0x3741b482990746 0xb401f805f021e) (w 0x23a40d18335064a 0x23a217dc2fb007e 0x43c17d82db0a92 0xe0c01f805f005a))) (q (q (w 0xf0411586b485f7 0x49414c825d05ee 0x7e40954369805a 0xb4170836904c6) (w 0x24ec49a889700be 0xfc47482a901ba 0x1ce408788e90a92 0xa24141827d0706)) (q (w 0x17c016817d05f6 0x6dc0bd412b807e 0x17c27881a513f6 0x289a0bdc12b007e) (w 0x346c1f342e189a2 0x134c6c388690142 0x3740bd82e1163e 0x68c0d2802d021e))))) (q (q (q (q (w 0x17c09584f105c2 0x144760403f807e 0x3464144843d1172 0x68c09584f1007e) (w 0x14842878ea6807f 0x1e945bb81a31796 0xe5c3a5403f807e 0x4ae4c28bca80a3)) (q (w 0x1354287817b8aae 0x21ec0db887685c3 0x20e440e8822836f 0x6dc0d388371056) (w 0x2ccc670844307ee 0xb8426a80110aae 0xbee0d1802d007e 0x20dc41c8ebd1045))) (q (q (w 0xcb411b81b7034e 0x1354008855705f6 0x460d1803f05c2 0x346c655808301b9) (w 0xc0c5198b2f08ea 0x13542ab8b330022 0x460d1803f05c2 0x20e0468dcf07cd)) (q (w 0x10cc08380dd1a36 0x297c26a85571b0e 0x68c01f8011046f 0xfc0088d8d005a) (w 0x48c02581e28023 0xcb61dc83e685f7 0x38b417d82c50299 0xfc587804505e2)))) (q (q (q (w 0xc8445642c58346 0x11fc621438f863a 0x1e721d1c2f51446 0xc841c783a31012) (w 0xfc1848325063a 0x129c64b43a3858a 0x1904128822107d6 0x22b21d2ccb50532)) (q (w 0xb43ce83a50a32 0xbac17a82db058a 0xfc0d183a3066a 0x7941e58c9e874b) (w 0x50c4e180d4877f 0x12c0bc818f193e 0xfc1d28085077e 0x5e60d183a3066a))) (q (q (w 0x3f464f84d919d1 0x5e601f81790242 0x3904078814b093d 0x3f400680851c5e) (w 0x259c64940f18242 0x3c472b897f0296 0xd1a1d1c33505d6 0x1dac0e58d9b02e2)) (q (w 0xbc44a81e5110e 0x3c41d181230096 0xfc0be833505d6 0xbe0bc82c50346) (w 0xe3c65a817100ed 0xc9418e83211bea 0xb140bc802f0612 0x3c60918b96805f)))))) (q (q (q (q (q (w 0x63c29380ef00c1 0x54406284db12fe 0x3be08081211c5a 0x136462582a700c1) (w 0x79c025815109b6 0xbac08080f101de 0x1a0469987ae80c3 0x5f4016812507be)) (q (w 0x1dac6198dad196a 0x1c006800b0396 0xfc030800d9bda 0x9f414482c50346) (w 0x32077c02f01ba 0x9f406e80ef063a 0x36162802f0512 0xbe6ca81a90e71))) (q (q (w 0x2da2077cdbd04ed 0x57c07780f189ca 0xbc01681a911d2 0xfc008800d161e) (w 0x2a346028abc82f3 0x9f419a82db005a 0x72e131871d0346 0x72c225891901ad)) (q (w 0xbd443c802d0d02 0x68c432827d066a 0x4401f8b0f005e 0x21ea06bc179001a) (w 0x2c3c01780d701de 0x5e40068011007e 0x8408382d6805f 0x16cc103402183f6)))) (q (q (q (w 0x3be2a5893881af 0xbc006808b064d 0xa641fa80dc8117 0x6a46dc885d10e2) (w 0xb40778081005a 0x1d7c3b48a8081df 0x21a419582750326 0x101404081a91b72)) (q (w 0xc2473f80ef0c56 0x2da412c827d005a 0x22c191800d0022 0x151c51140ef805e) (w 0xfc0d481b705ea 0xbc0458323001a 0x44016808101de 0xbe0178309001a))) (q (q (w 0x202449e81a910f1 0xc7c1638b691446 0x68c14483350612 0xbc1758011001a) (w 0x6a40db4081807e 0x24ec0d488768117 0x20451181b681df 0xfc01782eb0352)) (q (w 0x17bc1a44179801a 0x11c1f581591a36 0x31bc0ab829904ba 0x18fc164808b09b6) (w 0x204077802d02f2 0x21746dc80dd0022 0xbac00681a910e2 0x9dc0d1803f005e))))) (q (q (q (q (w 0xbe008800d0102 0x23a40af827701e1 0x204016802f10de 0xcb2006c011001a) (w 0x7cc0fc86b50782 0x9a413582310456 0x24c017c2630e12 0x225c49a88e9105a)) (q (w 0x37413782a9005a 0x68c175831d066a 0xfc008800d0c0e 0x206c0178822808f) (w 0xaa401681af105e 0x48402581e68103 0xbac0678151133e 0x2c4c557408b8202))) (q (q (w 0x23c641808b04f2 0xbac0f580dd0202 0x9bc06e80470102 0x34303831d066a) (w 0x68c01f82eb0022 0x307c0208006808f 0x12c15640418246 0x34303803f0242)) (q (w 0x87419a40818022 0x10a045c2f1029a 0x128a021c4d90246 0x2040a780cf871a) (w 0x68c64f84d90086 0x440068607007e 0x33e26c80ce81df 0x8f437281f5127d)))) (q (q (q (w 0xe8405183d081e3 0x4c40478977014e 0x1fe438480f10892 0x1c8412582630f1a) (w 0xcfc06e83e11d82 0x10fc18484a709b6 0xbc4045821d02a2 0x2ba4067804f1896)) (q (w 0x34303803f0346 0x29a027c0810022 0xcfc4b38449160a 0x25fc1f1818f09b2) (w 0x5341948607029e 0x440068081009e 0x24fa045c1a3007e 0x2a344ce8af9100a))) (q (q (w 0xb6c317808b04a2 0x13646258967094e 0x25fc17a872107c2 0x13c0a68607029e) (w 0x4400681a30102 0x18ac680408b807e 0x53417a82f10116 0x53c4bf83e112ce)) (q (w 0xfc04081a3009e 0x204027814d065e 0x63a027c03f0346 0xc8407782551afe) (w 0x181c0d180470082 0xfc0278011001a 0x2b846d489368117 0x2a3412584a70fd6)))))))) (q (q (q (q (q (w 0x1272051c93b0c82 0x2e844bf852908ea 0x10c625812306da 0x3c60d78830819f) (w 0x129c3f58ae11b52 0x6643fb88050496 0x190416d823d0146 0x312c00980ef019e)) (q (w 0x1c8409180030086 0xc84045833505ea 0x181c023804f0082 0x44006803f0346) (w 0x28c661840e8147 0xbd439080cf0c82 0x4c045833505b6 0x10402183211896))) (q (q (w 0x3bc02780030246 0x34303803f0346 0xd22001c0470022 0x51c57083cb00ca) (w 0x4e091833505e2 0x34844bd84a702e5 0xca40fb80070ffe 0x68c00983090642)) (q (w 0xfc0018103008e 0x1974008800d0c0e 0x270c66140138d02 0x103c31a80130102) (w 0x181c01f80030206 0x1ce2009c011001a 0xa1413f8b49035e 0x1c00582ac8083)))) (q (q (q (w 0x11c0208012800f 0x2e3208011001a 0x2c16d80b30669 0x4400680470082) (w 0xbc4003400b8346 0x68c1928dbd066a 0x20e2009c0410c0e 0x1a021c93f035e)) (q (w 0xbd403883350642 0x4c021800b0e42 0x3f402381a30082 0x34303803f0006) (w 0xbec62b400b8022 0x4e26d8cd105ea 0x554251802715d1 0x10402580748083))) (q (q (w 0xbd46688013000e 0x3f402381a309b6 0x34303803f0006 0x48c04040138022) (w 0x327c2344041807e 0x127c251838d0087 0x68c02081550206 0x181c01f800301fa)) (q (w 0xad2027c011001a 0xa3c032c64d061a 0x23a4017826705be 0x95a038c897126a) (w 0x161405483d10766 0x1c2413581f1006a 0x3741378eb104c6 0x8f4641813e806b))))) (q (q (q (q (w 0xd41a5837106da 0x5144bf80410206 0x2c02784d90b76 0xcd406e826f0026) (w 0x3f400383210346 0x3430380470006 0x95a01ac03f0022 0x24c03840758776)) (q (w 0x1d403581af00e3 0x3741378681005a 0xc8419a8035055a 0x3d402381a3000e) (w 0x1c84303800301fa 0xfc027897f0026 0x20b2003c011001a 0x2f4411403580e2))) (q (q (w 0x11e0d781950326 0xbc1e182df00c9 0x73c13582671046 0xbe131870904d2) (w 0xc1401a8047035e 0x1c84137824b0fd6 0x2dc1134047894e 0x9ac01781f10836)) (q (w 0x98c3f58709060a 0xb401a81990496 0x1963208180805f 0x1fe403286110369) (w 0xc240cc824b0fd6 0xb4023802f066a 0x1c8402784a7028a 0x3400180f50026)))) (q (q (w 0xfc00380dd0022 0xbc6e1800b0346 0x11c0a284a70e42 0xfc027800701ba) (w 0xc07a800b0026 0xbe0168011001a 0x320c5898e0901ad 0x374023802f011e)) (w 0x10400580f5005a 0x3430381030026 0xfc02781450022 0x3c0070006))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15100780598),(1,14429618209),(3,118209849040929),(4,14698537099),(5,16174997537),(6,14429593633),(7,14161666199),(8,15101255713),(9,16711868449),(12,767611684168065468537604784168),(14,27587058931361017744600553770188536797335793025034),(15,702640709861376022),(16,7261870225915882372859095769604143),(17,12322934004626561294353),(18,1585329197751664657),(22,442401),(24,1013430327178813600),(25,10551947481162623344662),(26,4543616315732684771882158675845140),(27,1121523315909451977),(28,34155954825249060334985233),(29,58830449360938),(31,14429650977),(32,14429642785),(33,954879132902334610),(36,43433863675930),(37,10537328779),(38,1139543212648317116),(40,1472695771055865862),(41,544983939262373913),(44,12765556774403601195019),(47,118207701319704),(48,532371043084753985566204436625),(49,409872648215150614),(51,93696215596118192817561625),(53,9298212934630947282960),(54,6510280729),(55,9150566911253361721366),(57,129758144512172),(59,562999985227391002),(60,1558365328307208220),(61,132506990534801),(62,614090803631881119930512515220),(65,927771762962415638),(68,113643491678315715204800535),(70,265742617738952726),(72,1013423726350442638),(75,123709554925713),(85,1540281106246066246),(86,1414163272303001611),(87,43433863675926),(88,131956025983003),(90,1008894836948598843),(92,136904298848413),(94,2176963524517500731407),(96,579421829454921940609269997594),(97,2028466291749552971558727704526862),(100,127008090284239),(102,8892389116448727556303),(105,1135035759427239962),(109,50032745381907),(110,46),(111,508963386433069073),(112,9335151511563211866289),(113,1414162722144362522),(114,986406529988272278),(118,128652524388378),(120,1035907085978312737),(121,247723820377620494),(123,563016480452206679),(124,68727262289997),(125,32439284351002),(127,65288340659811394471993479),(130,534854175943384603354314457224),(132,1558295504352829451),(133,104584702257691367991533587),(134,1558365323676565530),(137,14020939695025690091546),(143,212942008510136900825406062598),(146,2515298595527008082401833766887452),(149,1013429777355907229),(151,4611951758295341178902),(153,9150512885651294593079),(154,1040455223410811022),(155,1288079526508888075),(156,75258989970290332513222678),(157,8264825944945488822298),(158,4401797928711388312316342732701834),(160,1040445326731444279),(164,9187406389748275994639),(169,534850550051423518200377278598),(173,108208048306936699987476518),(174,4611951758295139794958),(176,123709488226461),(177,1753174),(178,61478782627287066269870273448305115142),(179,193520556769312),(186,222846737750257574251306500102),(189,8302016736649750511773),(191,13872496541113814548536),(192,1693419988130267224),(193,963141228878316783730038145047),(194,534852967607865303783185719431),(195,252569087823042508302863040534),(196,1040450275071164439),(197,287),(200,14629969947),(204,1080943082923106337),(205,157232310468630),(206,157232310468622),(207,157232310435854),(208,157231907782670),(216,1657386792527921232),(217,534854479650597047306881728646),(218,208915598770236),(219,1135043461646614556),(221,123708950945945),(223,1711436583045398573),(226,1657386792527921200),(234,91819019944070),(235,66196436765371994835517454),(236,1711436585663037500),(237,124804368777350),(238,1013428677575827609),(240,14905419600110310195234),(241,92918531571846),(246,409875950441021462),(247,194620672491619),(250,193520556769360),(251,208915598835772),(255,127008761258150),(256,119850391568398),(257,10847144907794660253702),(258,11275657350),(262,127008761233513),(265,113259361550358),(266,2147663886),(267,6510280736),(268,311),(269,1288077325875019790),(272,30790016974870),(273,48384350666807),(274,138851324337674628005423502894393509134346),(279,7600743172038122463310),(282,264949393471234821048244518918),(283,68010010173936298739507255),(284,10994736874783114616842),(285,14905446625006609326090),(286,1080987069696835665),(290,1414190210337841178),(292,2515283741154743727621145616498722),(293,413),(294,50033617805327),(295,1139543212648317117),(297,931039717331005828323848421448),(301,1414234190802993194),(305,432),(307,420),(312,416),(313,463918595677175822),(314,428),(320,53331616178208),(323,114905475383328),(325,5301862426),(326,4612231004015917719577),(330,1013429227599626264),(331,132506251952273),(334,32438948806682),(335,119303119233046),(336,2147696662),(337,114860719424487787185266717),(338,53332220182560),(341,1044962121573064870),(345,1777718),(347,117270269065098161809850400),(348,7785431122),(349,13577312602188029493265),(350,164713282907300588285135744695686408699927),(351,1085491219147391136),(352,8195009662498192237714924686901287),(353,6510215200),(358,355814610286411801),(359,8855364958479628582934),(360,32989308665882),(361,9298275954239606284313),(362,14942407690241203429452),(366,481918149437308975),(368,1013428124397052057),(371,30239925518358),(374,503627707215119127851786525068929511014406),(375,75263159357832243644145800),(377,1121499672650973329),(379,309515235143798960622326333474),(380,454636019580280540873326208833956782153742),(385,1085491219684516000),(387,463901001410535438),(389,381),(394,436899196801646618),(395,563012083009773610),(396,4464621029226359218201),(405,32989308706842),(408,981870484633419790),(409,66527433523256),(411,554652754681563242751472050272),(412,927827288299667478),(413,1787947744971800582),(414,1823976541990764550),(416,1805998431794724936),(417,1841990940500246534),(422,50031738748950),(423,123623216985037856403734538),(424,1824012830304206920),(427,409860005374984217),(429,12027664488512367419398),(430,1085496717980852429),(431,12027736550504451858438),(434,463901001343385614),(436,18777373827514944277312637676661473286),(441,1747451636638908488),(442,6107578394),(443,69521241478653300758921350),(445,69521499201562003577888790),(448,9298240006267967348906),(449,123709487816849),(450,1837523629186318408),(452,8486511200079356223510),(453,47834259308566),(456,1751918947952836614),(459,1769933346462318598),(460,309521584144435491191459741730),(461,1842004685469474822),(463,16980582641),(467,8043708236829399711766),(468,1585320400450592800),(469,12175256455500821782538),(470,12175328513094859710474),(471,12175328519691929477130),(472,8523382166934332252302),(474,1823983689890152463),(475,1058470171944525994),(476,1751930493898776586),(480,1751932692922064902),(482,15052993577442018517068),(483,3689785713937504026653),(484,6107619354),(489,463919145969901590),(491,58829979705423),(492,170158133145881779647278034333760393199622),(494,1585333595798167584),(495,37782879916581337575055394),(499,1745010702),(500,48384350666774),(501,7785300018),(503,1504246261309030414),(504,2028481147634191950828891317288966),(505,515044717463179285298995609736),(506,309517352276634317415055220770),(507,1121520016703496399),(516,927820693914255386),(517,91276150149420264703877134),(518,136903694917816),(522,83569393745953),(528,481917599077490714),(539,50031738748942),(540,626463856500058627928409456782),(541,981897978665615392),(547,1585329197751590944),(558,12470404365078758055954),(560,65288783476248604570755208),(562,74961296707196870690463759),(569,977399330801049742),(581,481918149437284378),(583,6510206993),(584,1540278906820018198),(585,29922832695026112912244742),(598,9335174025161289031864),(609,1117015867252736089),(610,8523364152535823220878),(611,1504245711217672239),(623,123709622419609),(625,58829979639834),(628,85216111026218),(629,59380809392170),(630,9150593986729276547159),(631,74961702814824861019668632),(635,190221619183690),(637,190221619118106),(638,1053968761339985958),(641,15705137307),(642,113259361779727),(662,139102918197276),(665,123705863102487),(666,13208413754460539248678),(667,103366442352694),(669,113812741693455),(670,1121514518004048022),(671,1288072926284922897),(674,13208922725539660644399),(676,32439351566358),(677,1053928081825996833),(678,34155733468823776454246414),(681,481917599413035034),(686,7674638252319962136712),(687,1884387),(688,1917155),(690,10552186160947422035997),(694,132505379938449),(695,15101272118),(697,343),(701,123705259122711),(704,50033685356566),(713,1040449725315334286),(718,14362542103),(731,8855486620552029077654),(740,139104932864145),(754,1058459725644046478),(755,1139537714016346311),(771,123155772473377),(775,8892344073855115559072),(815,11585037196439035723823),(816,129206643695786),(853,4280040989702083723286),(858,14315123789751604543522),(863,3449143),(864,128646484713515),(865,3514655),(866,3547451),(868,1711436585998180381),(878,5030617005654120920731282910216344),(882,208915598876732),(883,1540279456911474743),(884,12618036867212570648598),(895,1396148323836420134),(900,3547439),(910,3547447),(912,1117015862554853409),(935,1121516168144158866),(937,1085494517279621265),(943,3514703),(947,259997331267128355574866067462),(955,3514711),(961,10552551008594010005558),(963,3514715),(964,114363102503110),(967,1540281106246066198),(969,113253321924623),(977,409872650027139094),(979,3449191),(983,1053922586415644778),(984,136904298946777),(986,1040455773166665935),(992,827030392408698227366784401425),(993,9335092956520645329111),(996,1288077325875019802),(1005,3449203),(1007,1139531116677652630),(1011,10551947481162623344672),(1012,563003285842886688),(1015,16712081577),(1018,55916176856443621334007830),(1021,1139543211977072800),(1026,62128917250127),(1031,1288115261442097174),(1044,8523382168583667310797),(1055,103372308143979641864503318),(1086,190221619183645),(1094,927840490828922958),(1100,1121528813467205789),(1101,8486515704233438339277),(1104,72544182955744959367077942),(1115,537328847096122237376208683148),(1116,1013428127618662560),(1118,9150666051479267893455),(1123,1013428126947156118),(1165,203424282624101),(1166,127558852329543),(1170,511845831598309714870363812961930837426223),(1199,1008885488952279089),(1201,1414199006430904349),(1203,1777873),(1205,1360149213027319825),(1206,3383583),(1213,3449209),(1214,123151745507355),(1215,119311441690777),(1217,126458467762203),(1221,1121528813467689120),(1222,8634058125577939419334),(1225,1288079525166710798),(1229,544999334170386520),(1234,129207784521866),(1236,116562259992721),(1237,3547423),(1241,3209985700644520198170),(1243,12322933991431280402446),(1246,11142315338119512449038),(1248,1013423728900579470),(1252,1085491219952566425),(1259,1085491219751624864),(1260,3514721),(1262,1085491219751575712),(1265,707150362641645626),(1267,3416379),(1277,16980385992),(1281,190221619224605),(1286,8855419053355559501905),(1289,1080977166776803382),(1290,1121523315976560841),(1293,1396148323769171990),(1294,1117015867252219958),(1295,3416445),(1297,1121530462063755417),(1298,297135834677144667480610062360),(1299,123709555286161),(1304,1414163272303042586),(1306,3383631),(1307,1139539912234213546),(1312,968388282987126926),(1324,262473514573395310948597170186),(1325,16980336853),(1327,123709756219537),(1331,1040455773166624934),(1333,1040449725651321031),(1339,126454307012635),(1342,936862535436583047),(1351,1035947767102824487),(1360,3416435),(1365,11142315338119445266446),(1366,129207784661199),(1370,1666400589724663858),(1374,1396148323836420118),(1376,11544125583),(1381,1058466322848465038),(1388,1008926727349207068),(1389,1080943079298834479),(1391,16980336840),(1392,1040450275608019079),(1393,1121524407836917814),(1397,3416427),(1399,1711436585998622827),(1404,1135043459364593742),(1405,1058466323049865370),(1415,103365435662481),(1416,123709622509772),(1418,136904298930380),(1423,15101288648),(1424,13872514559909296537625),(1426,9187577558973267247304),(1430,1117015867252219962),(1433,123709555318944),(1437,1855545175393804320),(1438,1058466322915647686),(1440,9664118799),(1441,544997684231667760),(1442,1288061931168702478),(1443,12322934001327489499150),(1450,1558357078010716186),(1463,1135039612953886928),(1465,1288061931168702486),(1467,85772108693537),(1468,8523382168583599734931),(1469,126458267345102),(1472,262466865186225991416331452422),(1473,1612347497450889254),(1477,12987052816778052313120),(1484,139103322103961),(1487,118761685926023),(1490,10469425179),(1492,8892389113150192607367),(1493,68725987016736),(1497,1058466322848104590),(1503,1585335794821365792),(1505,136904701575337),(1507,11585037213481465954351),(1509,15101132957),(1510,9150666051479267508390),(1516,8671005666816961405067),(1518,103915124400182),(1519,9335174029561080512725),(1523,262474119626695491017844785186),(1526,1139543211977146528),(1529,1558298803491651610),(1535,8389599340),(1537,8486479672687237652682),(1543,1504246261309030447),(1547,127008760782983),(1549,62128917241881),(1558,11142090152090762821673),(1560,927827295346475041),(1568,1288072927291637782),(1570,138554908500148),(1571,1035951066040360999),(1573,16980181149),(1577,123709018439833),(1581,132506722107537),(1583,1013428677307007133),(1584,1040450824827379878),(1588,13577366650333038387277),(1589,1288072925815160849),(1591,136903694917813),(1592,136903762043084),(1595,65288783422205408773849233),(1598,1085496717980950733),(1601,113259361722383),(1611,118761684885527),(1612,203426094538802),(1613,113260167282715),(1614,9335137998015014060238),(1615,14698479773),(1622,10552519480646496944142),(1623,1121523315238314134),(1626,98967590600762),(1628,9298244509318241452204),(1629,8080646800015084404883),(1632,9298280541962477666508),(1640,136904768684185),(1645,76170628652458287555674268),(1646,1121520013012082833),(1647,128658296299574),(1648,138553096478876),(1661,1117010365533331514),(1663,66526963753040),(1668,1058466322915647630),(1669,1116976276444995642),(1672,1080981022584717456),(1674,8634085150470546735193),(1677,14631010331),(1683,12618117932005862875158),(1685,132506722099345),(1687,1013424279260496014),(1694,1053941280395296874),(1696,1035941169227751463),(1702,1080990361922691111),(1704,563012083009732650),(1706,103365905481785),(1707,1121528813870317752),(1711,1008919572671488015),(1712,119856968712215),(1715,79170139275279),(1717,1288082823701569558),(1719,86446239810682816666394656),(1730,14630174747),(1731,1013428677307007121),(1734,123705595469969),(1737,959354691829022856),(1743,13651032017342168522807),(1746,981868291314892833),(1751,132505043869801),(1753,11437526291494759424041),(1754,67133518578305132504567109716080394274),(1755,767614100285683728870908674075),(1756,85768417001505),(1758,16980517037),(1760,86446830160536372779540512),(1762,94909975115782900746747951),(1764,119860592492571),(1767,113253590360079),(1771,927820694585720865),(1772,9150566894760553275417),(1773,85771570864144),(1774,1053928084376207393),(1776,1288149350664634382),(1780,136354072559643),(1784,101166680875153),(1790,138553095847963),(1791,100949475365906288218857486),(1792,10552519474048621871126),(1793,10552519508133482332182),(1805,963853889651286074),(1815,56825306493165181198278796),(1816,24830951459),(1817,8670956116774760267930),(1821,1504311682318065711),(1823,7711567773113227837576),(1831,1058466323519627468),(1839,3209999211993493667869),(1840,1558295504688332826),(1844,1288055334098911249),(1846,1288149350664634390),(1849,65289853400915678338375816),(1853,1288072927291588630),(1856,132506251927705),(1859,1612398074985766950),(1861,139103321661585),(1872,1080917242319331386),(1881,128658296299578),(1883,91277847448039477437923375),(1886,68727597391901),(1889,136355549880457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209567 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c2017c0430c0d 0x25ec3d387cb124a 0x375c1f7875b146a 0xd841b3823d1906) (w 0x128c1a5802f06f2 0x4c3908103093e 0x6640a382db0082 0x3f400380dd0016)) (q (w 0x34303803f0006 0x257c01a40078022 0x4c39080f501ba 0x2c003893b005a) (w 0xe0018011001a 0x24d444b817d0249 0xb4303800311d2 0x44005893b001a))) (q (q (w 0x494411400781ba 0x3740d7882f1036 0x2c00180070332 0x44006860702fa) (w 0x82c5124003805a 0x2e09588b8800f 0x3625184730949 0x7140f082470369)) (q (w 0x192c634839906a2 0x4420c8cfe8023 0x1fac17182df0302 0x92c1998a1f0f96) (w 0x38fa008c4b104e2 0xa4093401381fa 0xa44b381548053 0xc06580d50026)))) (q (q (q (w 0x34f41788283008a 0x6340d18321063a 0x252c630890e8027 0x11f44cd8349100a) (w 0x3ac10282cb0c7e 0x5341448953000a 0x255423084a70202 0xbac19a80c505de)) (q (w 0x2c3c0428d3d0346 0x243a002c0870026 0x11ec402834914fa 0x118400287af094e) (w 0xa2405d80c512a6 0x34f41758335018e 0x68c03f8087010a 0x22da002c013161e))) (q (q (w 0x50420040298052 0x53401e80bf06ee 0xa628188d90052 0x37c407f812702a1) (w 0xa4402890e805f 0x38bc01784a712ce 0x34f4144810112a6 0xc0d18df1066a)) (q (w 0xa60028013161e 0xbe4b3814b0ab9 0x3440c280690f5d 0x23bc08e8abc806b) (w 0x1e6438e82db11b2 0xbc01a840503ea 0x12c400281a31c5e 0xc0b182f512aa))))) (q (q (q (q (w 0xa41758d3d04fa 0x254a017c013161e 0x26a42b6890f100a 0xbc081814301aa) (w 0x255469e84b104fa 0x68c01482f505d6 0x4c587800302c6 0x1fd446c4029800a)) (q (w 0x542017ce2f02b2 0x24b408e802f053e 0x38bc477817701d2 0x4c002802901fa) (w 0x236400181630346 0x140d68854800b 0x140d78832800b 0xbd46ab40058a96))) (q (q (w 0xa8464b83748027 0x1ebc02588748053 0x2e7c083812116e6 0xa641f5844b093e) (w 0x18fc13a86c311de 0x1426d82f51446 0x12c3d7402f91b2 0xd624f8b9f0242)) (q (w 0x37414485191b81 0x18fc192833501c2 0x112c55a83eb12ae 0x98c4d581b9006a) (w 0x23bc14c82711542 0x36cc11c403d91b2 0xee419e86b50df6 0xcac0718057061e)))) (q (q (q (w 0x57c08c811501f6 0xfe14c8d6b168a 0x3746d9802117cd 0x191411f8dbd12a6) (w 0xfac31e8d3d12ae 0xb6c17882eb156a 0x21d401a803d0896 0x227c4778299007e)) (q (w 0x26ac46c80051286 0x255413186c50e3a 0x1e9c1388aa1005e 0x112c1f5402184ce) (w 0x129c0028216805f 0x1e8c47740218042 0x474002892d08aa 0xd646c8021123e))) (q (q (w 0xb641ee830f000d 0x1afc3c68a3101c6 0x1b7c370896d13ce 0x21d40af8d6b1cbe) (w 0x144a1889f0a32 0x8448f811d0252 0x23644778299006a 0xf741868006806b)) (q (w 0x1e34518811305b2 0x25b44f38a1f0d7e 0x1f244d986df0dc2 0xd02003c299023a) (w 0x28943918311037e 0xac40fb403d85d2 0x12bc01ec03d055e 0xf740b3820b0952)))))) (q (q (q (q (q (w 0x1afc3c68abd05b2 0x1b7c370896d143e 0x12a4355403f8532 0x85a020c44f0c8e) (w 0x8448f8005095e 0xf410582e68087 0x104094830b0086 0x23bc14c803512ae)) (q (w 0x2364010891f023a 0xcf2020c89f1286 0x1c740f082d9002a 0xb7c37287990622) (w 0xc2c02083dd05c6 0x5a40b6803f0436 0xd44ab8129000e 0x247c08e88ef0532))) (q (q (w 0x250c00288d90042 0x23bc14c8221113e 0x8448f88d9023a 0x13342b087b4800f) (w 0xd2c0ad40218192 0x3c16b849b05b6 0x43c16c400f820e 0x98c38e88ef0532)) (q (w 0x2364010894b03f6 0x8606e800710aa 0x8468a806d10a9 0xb32010c541000e) (w 0x1c42a88d9000a 0x1606e8021121e 0x255446c82e50a91 0x23bc0038855000a)))) (q (q (q (w 0x1c42a88d9021e 0x860b582a0800f 0xd602d805d0075 0x1ba01fc20f1859) (w 0x21ba020c4b70222 0x2c8449940438a32 0x1163bc87f30f1e 0x11e2c08217124d)) (q (w 0x216a002c0051271 0xcf437b404b8fd2 0x25f4493404f8406 0x26c0b683e680cb) (w 0xb8c10186f5072e 0x1c7414c8abd05b2 0x14fc411406984c6 0x1be08e8a1a80db))) (q (q (w 0xf1408b811b0685 0x1c610b8187062a 0x218a03ac4190549 0x1fe00088d11406) (w 0x217468d83d91cc1 0x21f43bb86c30216 0x20613a878708aa 0x2160e781cd04d9)) (q (w 0x36140388059086d 0x9d43c388d31192 0x11541388aa11c62 0x1f240c3806480b3) (w 0x246c7188059023a 0x9d413886c31542 0x76202cc16308aa 0xd0c3d040718562))))) (q (q (q (q (w 0x24ac01988ec810f 0x22e1ef892c8067 0x232443183c711a1 0x26e46988d51102) (w 0x23cc4648b8b0579 0x9d44ec83a911d6 0x2a625387c08147 0x58a051c0a311d1)) (q (w 0x75453340b38706 0x2ee3c4898c816f 0x15ec69380b3101d 0x2cb2059ce8b108a) (w 0x2aa05fc4a70192 0x1e7c16a833d06aa 0x3e4085810903de 0x1e1c32083d701ee))) (q (q (w 0x9d447a89ab0eee 0x208c4228e8b04c6 0x23ac44288e311e6 0x1d7c05440ab88aa) (w 0x98c13a82a51356 0xd8c21483fa8153 0x2a620980a8818b 0x2e2c1c284b902cd)) (q (w 0x7c42c340c78752 0x4640cf40cb80de 0x34617f82d8819f 0x67c19c83831905) (w 0xce206ac2750d86 0x15ec55e40d78a1e 0x38e26a816281c3 0xd22021c50d0085)))) (q (q (q (w 0x24f2074c9a91482 0xa2075c95903ae 0x682077c7e9094e 0xd2c2448401011e) (w 0x9cc27a849081e3 0x3a8447140f586a6 0x27e04f80ce81ef 0x31f45bd8c711981)) (q (w 0x93c02640cf8abe 0x3e61e28216809b 0x22aa07fc39d098d 0x73c0e9889f1aa2) (w 0x3841ab8dd88203 0x99c35f84d5052a 0x31ac059882281c3 0xa542bd88f311ce))) (q (q (w 0x1b0c3e184d501c2 0x14aa059c2750eee 0x127c599800b08ea 0x5ea005c1070a66) (w 0x40e0058e6d0382 0x135407082d30529 0x9d43618103094e 0x2cc07088e28213)) (q (w 0x372059c1090f86 0x58c08e80e19c06 0x9d436180b30213 0x237c51389fa8167) (w 0x3784364810b8a0a 0x42b788c910c6 0x1fe436180b311ba 0xe9a059c24b04ea))))))) (q (q (q (q (q (q (w 0xd9c58f41118706 0x44e083857b118e 0x13e10581cd009d 0x35608980d501b9) (w 0x297c09941138166 0x1bd410180af1906 0x73400a820b072e 0x1afc02a816900de)) (q (w 0x88413382150542 0x14a08bc11d0532 0x208c52f88451a16 0x23cc08e8215012a) (w 0x44c0b1811711c6 0x2c7a04ac0b30ad6 0x2d142828113944e 0x9d443186c3022f))) (q (q (w 0x46e000856f1192 0x40a04ac0b3012a 0x1b0c08484d30f86 0x237a059c09504ea) (w 0x1b1428282a30b92 0x98c19887f90f0e 0x218c468824b04ea 0x25405988c90002)) (q (w 0x372059c0d5012b 0x58c08e80d581ae 0x25408d80950166 0x9d436180e0812b) (w 0x3584025884e8167 0x3ba025c4a709b6 0x3584427885b02e2 0x18ec31f867905ea)))) (q (q (q (w 0x1f6c025849f0896 0x372025c10704ce 0x35e13a86c30fce 0x136c2518e3b01b9) (w 0x35c4938d61141a 0xe7c08382750ebe 0x38614c810f0096 0x222c1e38c4b10d1)) (q (w 0x384483890b1212 0x43c0b18caf0096 0xa640598107023a 0x2bc06e40e1812a) (w 0x54c073874e8207 0xbd45e1849f15c2 0x58c42284a7195e 0x41c08e810f042e))) (q (q (w 0x38447488e30206 0x5403440e1812a 0x37a46e481691126 0xa841a68e0305b2) (w 0x1afc13a86c3042a 0x62073c29904ce 0x77c16f8db50aa6 0x24241e380ef0636)) (q (w 0x1bd406b89131216 0xee41cb833d0e66 0xcac0e7824300ae 0x15ac0b8843701f6) (w 0xa6413387db0d7e 0x94a00cc119022a 0xd7c25c86430a9a 0xe6c3a687b3070a))))) (q (q (q (q (w 0x37405080490502 0x24a449389071716 0x58c00c89311126 0x15ac073811d0232) (w 0x92c3f5878d012a 0xe4415b401981c2 0x27c09b80a30042 0x239c4718b8b0752)) (q (w 0x23ac44288f311d2 0x1e3436180e10032 0x6604a824b04ea 0x15e6c2828b1199) (w 0x104c2cf8c5b1041 0x28e46684051426 0x21ba00cc01900ad 0x2ad44b1844b01ca))) (q (q (w 0x2d1402140578532 0x15c49f80dd0142 0x23a4083811d02c6 0x31040b480688087) (w 0x1b1404f80430542 0x99c13186c30fb6 0x24f4474889704ea 0x10e00c80950ad6)) (q (w 0x7cc123844704f5 0xebc16e8aab137a 0x5b43aa870b044a 0x124140839b0782) (w 0x15e06e80a1010a 0x98c054878d0e12 0x13cc2b582990496 0x1a608c8115023a)))) (q (q (q (w 0x316c13685890111 0xd0c20280f700b6 0x23ac0638641177e 0x136456f4089910a) (w 0x22447a85e70946 0x208c06e8dcf0092 0x2a43c687eb0e12 0x46408a824b04c6)) (q (w 0x1a442288f3020e 0x64021811d02c6 0x117c5354043821e 0x40a034c49f0946) (w 0x8c404340438086 0xfd417b863903de 0x222c485891515f2 0x21e13387db0532))) (q (q (w 0x154c11583b51b69 0x9d436180fb033a 0x99c35f8db30fb6 0x146464d40898532) (w 0x46406e80870112 0x244c00c856b022a 0x10c44588e31216 0x80c28c80868113)) (q (w 0xb8c00a83970dea 0xb6402a81691936 0x22410a82a10442 0x222c14c82670d7e) (w 0x15ac021891311c6 0x326424f40438032 0x21e17a84db1446 0x226474884f0532)))))) (q (q (q (q (q (w 0x13cc2b5829900ad 0x98c384824b0f1a 0x2a413a86c3013e 0x3dc71d405782c6) (w 0x136c6ab84a301ba 0x22402b884505ea 0x47408a810f02c6 0x1d7c00c8095020e)) (q (w 0x10c13387db04ea 0x5a402782d880af 0x40a027c299157a 0x21c424405780ae) (w 0x41c08e810f02c6 0x2232043c8e30532 0xc2419a82f30292 0x9946f881bd0602))) (q (q (w 0xb6c00a804f1906 0x2af416c80551936 0xa6404382150542 0x1f6c362805711c6) (w 0x15ac13382630d7e 0x145c43140438086 0x1a406e8793168a 0x41c13a86c30566)) (q (w 0x15c1ee816280af 0x92c3c688c90032 0x10c46e809511a6 0x6602188cd0206) (w 0x234c00c80a30585 0x19200cc043012a 0x6746f08161042e 0x32425382750d86)))) (q (q (q (w 0x4740b18593011e 0x2da021c019020e 0x7a4560405783b6 0x2cf472785bb0cc2) (w 0x15841558c61019a 0x2de402b8c170056 0xdac2c980430012 0x41c08e81630192)) (q (w 0xa1c032402b8032 0xdac09a84a70802 0x13c42240438192 0x20fc253801700a6) (w 0x1ddc0e081bb18be 0x15413386bf04ea 0x11a00bcde91a36 0x58c15080650962))) (q (q (w 0x20fc1a589c0809f 0x13c00b81bb1c02 0x346c6f4804302c6 0xa843618777011e) (w 0x642b58275042a 0x10bc45e40178056 0x4d4200882d0ac2 0xdac04780931596)) (q (w 0x14ec152404f842a 0x3740278057842a 0x64064836b094e 0x1a60a08056809f) (w 0x20b40af8ad90761 0x71c232409591d2 0x27e25381130062 0x5044e0850d00d5))))) (q (q (q (q (w 0x5645d98095013e 0x854150808f0126 0xac00b804f0032 0x1c94174406b81ba) (w 0xb7401f83b5055e 0x2af40b48233114e 0x2cb425884b30532 0x1c034854102c6)) (q (w 0x1c2404781591766 0x98c10a82a10d7e 0x5c027801904ce 0x5e03580dd0056) (w 0x23c6b089931089 0x58c064859309b6 0xae083811d021e 0xe6c4978b3b0789))) (q (q (w 0x1bc16d80151aae 0x239c44984a7157a 0x2e402c804700ca 0x23c02181631236) (w 0xac10a82a11cda 0x92c00c83e50ad6 0x1f6c35f82750d86 0x20a200ac01704ce)) (q (w 0x134c6388089050e 0x43c0b180c9094e 0x1f6c00c8107023a 0xae00a801704ce) (w 0xfe06484cd0989 0x20b449f8a5b0761 0x37414c809307ea 0x144748897126a)))) (q (q (q (w 0x285458f4043811e 0xa840ac8bb30ac2 0xac10a808f002a 0xba2023c019002e) (w 0x82c15783910e3e 0x5a403782dd039a 0xec2027c299157a 0x386c41182f5081a)) (q (w 0x37404e8093009e 0x10c03484a70966 0xfc0b18047000a 0x5645d98561142a) (w 0x854150808f00aa 0x99c35f80150056 0x5600c80170cba 0x1e1c468807f00b1))) (q (q (w 0xc200bc16304ea 0xf74469402b838e 0x15ac0c480170056 0x58c125878d07ca) (w 0x237400c82b30192 0xd2c02b403f802a 0x234c50e804387d2 0xfc5b988630002)) (q (w 0x58c13a86c31192 0x5400c82b30192 0x2f740dc8536807f 0x15e32883b0808f) (w 0x945d5882111be 0x2d0402b80d2804b 0x23c464886302be 0x121c15c8559155a)))))))) (q (q (q (q (q (q (q (w 0x218c5a2808f004a 0x2b8c469863f008e 0x334400b802b0cf2 0xf942b5818905ea) (w 0x1b0c464824b0f1a 0x64064816304ea 0x54159803f1786 0x9617a8046802f)) (q (w 0x9442184b30085 0x2dcc431800111a6 0x1b0c01f8bc3002e 0xacc064816304ea) (w 0x5600c80151192 0x244a00bc1c71391 0x70436e4019845e 0x112012c42b1d02))) (q (q (w 0x12dc1728abd0e3a 0x4bc43681bb109a 0x1fec08e82991266 0x2c26a857a807f) (w 0x10e26d8cd08017 0x130c19380fd00f9 0x50419a81e3094e 0x7ac0f4821f06de)) (q (w 0x7fc2bf8bcd0b0e 0x5401680030346 0x1bc55e81f105b6 0x99c35f8561023a) (w 0x54016800302c6 0x5041068010808b 0x2fc47888f511d2 0x114475888511e6)))) (q (q (q (w 0x54016800302c6 0x39cc26140118ac2 0xd2476181e3094e 0x15fc5e6836f0282) (w 0x7c416d858703fe 0x4740d1806f157a 0x58c13386bf0ac2 0x36e2022c02d0006)) (q (w 0x145402288e90a32 0x4600480150022 0x161c01884a70281 0x15840d1806f03e2) (w 0xc0b182670d7e 0x1160088015005a 0x23c44778aef11e9 0x44286804511e6))) (q (q (w 0x13b2008c24b0ff2 0xd2c0a0838b08aa 0x15840654045823a 0x239c05f8580808f) (w 0x474022804700af 0xc0b182670d7e 0x24ca02cc015005a 0x346c0db892f0182)) (q (w 0xe2c5cc81bb08aa 0x1ddc08e834b107e 0xb4001816304ea 0x346c2538c5e80d3) (w 0x1ae47383c90b02 0x4402c8069008e 0x4740d182670d7e 0x540018163005a))))) (q (q (q (q (w 0x594274401181ba 0x112c22c82b115f6 0x18f431c81f903e6 0x88435f87db00de) (w 0x11e08e829904ce 0x2b2c71980a513c5 0x6bc4118141018a 0xb405f88e91b72)) (q (w 0xc202cc3bd09e6 0x1a60d1850b1c9e 0xc0b1804700b1 0x2ab42ac8069005a) (w 0x4600880dd002a 0x58c13386bf0195 0x16600a802d0006 0x249c15881a906d1))) (q (q (w 0x15646cf8639125e 0x7340fc81f300b2 0x47414c806f157a 0x99c3ed891b0d7e) (w 0x54016800302c6 0x474022805700fb 0x540018163005a 0x6dc75e8930808b)) (q (w 0x2e640dd84551266 0x1ddc1a5883f0716 0x6441b4405784ea 0x18e449782b1011a) (w 0x15c02c85591b3e 0x2af40e681f903e6 0x1afc08e829900de 0x58c13387db1236)))) (q (q (q (w 0x11400a802d0006 0x4740d1804500d6 0x540018163005a 0x13a008c0dd0022) (w 0x154c0a0816d025a 0x19742b080050b0e 0x7e40f8811d157a 0x58c13386bf00de)) (q (w 0x11a002c02d0006 0x58c0028aad0ab2 0x37400a802d0006 0x11650a8c9e800b) (w 0x15841de80c5193d 0x36e40d78823008a 0x4400a800511d2 0x1401b8b1e800b))) (q (q (w 0xf409240058022 0x24bc49381a9095e 0xe2c237812d08aa 0xd2c0a081cd03e6) (w 0x47403e806f157a 0x92c3fc865d01ba 0x99c3ed891b0d7e 0xc0b180050022)) (q (w 0x6c201bc015005a 0xa6c0b7801d0b12 0xbd41f384f70cfa 0x129c254838b0272) (w 0x10541268543095e 0x23c4474858108aa 0x246c01b888511ce 0x1f2c3c387db0e12)))))) (q (q (q (q (q (w 0x92c13a826704c6 0xc0b1802d023a 0x4406e83e5002a 0x2f4086401d800a) (w 0x47413a83e70f0e 0x1400e80b91a36 0xc0b180dd0022 0x2192002c015005a)) (q (w 0x6ac0d388450376 0x2e468d40119046 0x26f40f78164803b 0x1c2413387db04d2) (w 0x96c19a403784c6 0x18e201ec26f04be 0x26f401b81ef0562 0x7cc1cd87a1007a))) (q (q (w 0xb6c079806f03f2 0x1afc3ed87090d8a 0x98c110819302d2 0x15ac14c808304ce) (w 0x58c016811d0346 0xde00280150006 0x19e414d863f07d5 0x12141aa82f502ea)) (q (w 0x201460784a7165a 0x9d43af8b4700ba 0x10440d484150106 0x238c4788dcf11d2) (w 0xb408e8037110a 0x1400a800302c6 0x5ac25480c2808b 0x373c47480f70b02)))) (q (q (q (w 0x20c475888511c6 0xb408e8037008a 0x1400a800302c6 0x14c422404581ba) (w 0x58c0898a5f094e 0x2472023c02d0006 0xaec4db81f10b12 0x13e56d882304d6)) (q (w 0x23c44718045008e 0x92c3e580371b9e 0x98c38482750ebe 0x2aa023c005002a) (w 0x349c0b584ab05f2 0x1ddc02388e70b02 0x15ac04182750ebe 0xc0b1802d023a))) (q (q (w 0x22144758045002a 0x146e788f111c6 0x44a023c03711e6 0x13c47840538f62) (w 0x33740298d1a809f 0x1f2c3af8709009e 0x20c125827504c6 0xdc4718dcf008e)) (q (w 0x58c016811d0346 0x11400280150006 0x1e84160400581ba 0x5a41cd822b067a) (w 0xcac32f80ad0602 0x1b1413387db0532 0xde0fc81cd04c6 0xdc04681930815))))) (q (q (q (q (w 0x1bc06e8037807a 0x1afc38486c505b6 0x68c13382630442 0xa640018163023a) (w 0xf62b58015005a 0x208c1448753193d 0x23a46dc8005035e 0x2cb2022c015007a)) (q (w 0x239a009c4a70026 0xb408e80450b02 0x23a420a801302c6 0x540018005007a) (w 0x1c240d180368027 0x88416d82630d8a 0x1afc0378299023a 0xb4001816304ce))) (q (q (w 0x1160b881ec806f 0x36940ae81bb10d9 0x34bc04780451266 0x1fec15f84a70512) (w 0x4740d1842b13ae 0xb414c800302c6 0x6942878864808b 0x202023c017108a)) (q (w 0x238c5e588f506aa 0xdf44eb89dd17da 0x15ac2c0838b094e 0x23ac016811d0346) (w 0x4c02388e708aa 0xc0b1803d000a 0xa2415f4005802a 0x22a009c1a30022)))) (q (q (q (w 0x5c46fe80f31252 0xc0b1811d0326 0x242c1ef8914802b 0x541678e7b0202) (w 0x58c13a86c3023a 0x129c6c3403d8006 0xf473d890e809f 0x9d4361811d002a)) (q (w 0x30c200ac00302c6 0x237a01ecd1b1cf6 0x236446d86c11aa2 0x1c49c405399be) (w 0x25041fa8950800f 0x154c6db81cd03f6 0x1afc11980530532 0x14e131870904ce))) (q (q (w 0x26a41f9838d07f9 0x144456f8515011e 0x208428c8863168a 0x236c2e5896b073a) (w 0x9d4361823319be 0x9c457582630e12 0x15e004800500a6 0x57c0fd851910e5)) (q (w 0x15c14c85531b6e 0x1c2413386bf0466 0x15e002805304c6 0x167404787df0871) (w 0x35ac5a28adf020e 0x208428c81c310c6 0x236c2e5896b073a 0x1b0c1198cdf11a6))))))) (q (q (q (q (q (q (w 0x2bac131870904ea 0x15c002805304e2 0x6f44184059800e 0x35340fd887312d6) (w 0xa642a98db702be 0x1c119805700b2 0x98c38482670d7e 0x2d142964057800a)) (q (w 0x111c6a040598f26 0x154c6db8c471a9a 0x8cc02b80590532 0x9d4361824b0f1a) (w 0x98c38482670d7e 0x15e002800700a6 0xb401b81fb00dd 0x1cda01bc00302c6))) (q (q (w 0x364149831b067a 0x122c122809d0132 0x13ac0be834d178e 0x26c4688d850402) (w 0x1b1411988d71102 0x99c35f803704c6 0x2a3c6db4059800a 0x16414c8553178e)) (q (w 0x14c340803700ae 0x98c35f87090d8a 0x1c119800504ce 0x25041ef895080a7) (w 0x8cc1b280f300af 0x9bc6aa82d680b3 0xc2402b8eb703f6 0x64c210848b03a2)))) (q (q (q (w 0x1c2413386bf00b2 0x15e01681a304c6 0x1172029c05301b9 0x16631e863908e2) (w 0x17649580ef12a1 0x12e14c810f0095 0x2d1c1a5853d10ad 0xe6c3aa83af098e)) (q (w 0x43c04380850502 0x1d7c08381970232 0x1c2413387db04ea 0xb62035c16d04c6) (w 0x3aa03ec0af1a82 0xb7c1588913005e 0x1bfc115820f0926 0x7bc0fd8365060e))) (q (q (w 0x1ac3d0876d00b2 0x5a40cb80850736 0x1c243ed85bd02da 0x58c08c84f304c6) (w 0x157c556807d023a 0x99c35f829900a6 0x244a017c00501ba 0x9f46d9888d0292)) (q (w 0xb6c15783350d6a 0xee437f81c3161e 0x209c04c83090456 0x222c4858d411092) (w 0x39a40ce832b01f6 0x1f4087802f0092 0x1b0c06e8053155a 0x157c13386bf04ea))))) (q (q (q (q (w 0xe02017c299000a 0xc1c1378335064a 0x358411482db0386 0x36dc37f882b032e) (w 0x346c54780df05b2 0x3740b889830162 0x98c38482670d7e 0x1ae14c80050abe)) (q (w 0x28dc2db84ad0019 0xba402580870412 0x41c00280530cba 0x1ad203fc2db021e) (w 0x20648589131b66 0x24c459d83ad17e5 0x36cc176408392b2 0x1d44157807f0106))) (q (q (w 0xe4419d86ff0e3e 0x73c114822b04ca 0x464047809902c6 0x1f2419580fb022a) (w 0x1ac02482a1033a 0x14c2de8299005e 0x1e1c361824b01ba 0x99c3ed86bf04ea)) (q (w 0x25fc63b8336805f 0x8a418383b704de 0x1ac6db819710de 0x98c384805302be) (w 0x24ec06f882d016a 0x1bfc16d855f126e 0xdec087805f020e 0x311c03781630532)))) (q (q (q (w 0x1413386bf01ba 0x1ad46d9893c80bf 0x2ab41dc872500fe 0xed415782290456) (w 0x3ec484808f0132 0x17c024819d0656 0x1bfc1bd8163022a 0x14c2af829900de)) (q (w 0x1f6c35f82750d86 0x311c44b893504ce 0xbe00280dd005e 0x361455684471199) (w 0x2f7c6228b2480bf 0x1be1a28c6f093e 0xd0a03ac4bf00e9 0x1d41c28a5901b6))) (q (q (w 0x3a4236806f11ba 0x234418a83c902c6 0x27404c85e5155a 0x23344108107011e) (w 0x12473482a1033a 0x9d43c686c300be 0x16f42af824b0566 0x220446a800501ba)) (q (w 0x14c01788d311b6 0x37410c8036805f 0x7ec068836480a7 0xbe029802e80bf) (w 0x254203fc03701b9 0x250453b83f50a32 0x36dc0e68a8f03f6 0x8cc2a9829902e2)))))) (q (q (q (q (q (w 0x98c38482670d7e 0x2d02041c0dd000a 0x2aac5c187931b5e 0xfc408f408981ba) (w 0xeac057816701f2 0x5b40b4839b0eaa 0x1e3444088d502e2 0x235c27583cd0496)) (q (w 0x2332045c0050466 0x22c02480ed00f6 0x1e9c384808903fa 0x99c131803b0bb6) (w 0x3741198cdf09d6 0x1c002808311ae 0x11bc10b403b805e 0x78415883eb08ba))) (q (q (w 0xc1c37f822b041e 0x158c0f781fb06ca 0xcf43d0876d00b2 0x4640cb80850736) (w 0x5a40b681710532 0x1c2413387db0d7e 0x2ab4547405984c6 0x1ee06e807d05b2)) (q (w 0x1afc03d811d00b1 0x3742de817104ce 0x21a02cc2990abe 0x99c02587db155a) (w 0x16408e81630092 0xec06e855f009a 0x15da025c005005e 0x1741a585750ece)))) (q (q (q (w 0xabc0408aad001a 0xee404782650dfe 0x73c118822b033a 0xcac36186bf0f4e) (w 0x157c13a826701f6 0x41c06e80490532 0x4740b18119022a 0xbc2af804d0096)) (q (w 0xa84002803b00b2 0x36002803b00b2 0x176c00d80ff0b9d 0x6e0638bff0736) (w 0x33c0b1834f01f1 0x2bc140801b11ba 0x361455688cd0f26 0x1e3444088d502da))) (q (q (w 0x157c02688df0496 0x37413a875f0d86 0x23445aa83fe8037 0x20840478aad085e) (w 0x124734819d119a 0x9d436187870036 0xec00680dd0abe 0x1a006c02f000a)) (q (w 0x1c2003c8d30106 0x83c2e886b50bb6 0x8a417e822b0dfe 0xbdc3fc86bf060e) (w 0x92c1338d5f0772 0x2ab41bd8c47127e 0x5b403280dd009a 0x157c49b8897126a))))) (q (q (q (q (w 0x1c4698299000a 0xcda00dc02f001a 0xb6c0dc8289161e 0x39a437f886f105a) (w 0x1b0c35f83090626 0x9d413382d10276 0x3740268c47127e 0x157c14c80070036)) (q (w 0x1400688d3005e 0x1441ad400780a6 0x3608e8119022a 0x8d200dc3170491) (w 0xb6404e829b0522 0xbe13386bf042a 0x43c0b180431089 0x23cc00d802f023a))) (q (q (w 0x13f429a85890b1e 0x23bc44288eb0a8a 0x23240fd82670f4e 0x23c406e800511da) (w 0xd6411a402f800e 0x163c14d82910036 0x7ec2a282d909fa 0x2324476888511d6)) (q (w 0x99c3d386bf11de 0xc0b1811d01ba 0x1c46488f1005e 0xd4076401b800a) (w 0x22141f28d2b001a 0xdfc2c48eb311de 0x23b446481fb09fa 0x1413387a70a8a)))) (q (q (q (w 0x1c2c247827a801b 0xc1c11681830422 0x344718dcf06ca 0x23a447688850a8a) (w 0x182c13387a711de 0x1c46480050036 0x34ac411400d81ba 0x15146e780930b12)) (q (w 0x3410a80dd000a 0x6c00382670f4e 0x32e42c48544801b 0xb6c6f88335064a) (w 0x37414481fb05ae 0x6bc6dc811d1046 0x340d1800302c6 0x99c35f87a70036))) (q (q (w 0x23a4464800511da 0xcf411d400d800e 0xd94183805b0482 0x6e08a8119032e) (w 0xc54479807506e5 0x3a4473846d00de 0x17941dc8aad12fe 0x67404780991b9e)) (q (w 0x23ac06f88230036 0x16f447488ed110a 0x1b0c478855f001a 0x58c083800504ea) (w 0x23240878845023a 0x1ba017c0dd000e 0xf140b1400f801e 0xb0c65a841700c2))))))))) (q (q (q (q (q (q (q (w 0xc945878335042e 0x23c447580730c12 0x3a01acdf1037a 0x58c47980e918e2) (w 0xd44228c1b05ca 0xb5c2f2834305b6 0x3740fd8389013a 0x2ecc4738e6d0042)) (q (w 0x23a446488ed110a 0x1b0c478855f001a 0x99c3d386bf04ea 0x85402a808f02b2) (w 0x14003802f0542 0x866e780dc801f 0x1c0178215001e 0xe7422a84f6801f))) (q (q (w 0x2f6455689a511ce 0x9d43c3855f001a 0x3c0018163000a 0x846ff402f800e) (w 0xc0b1802f11c6 0x23c413a875f001e 0x1c474800511da 0x2fcc04c8b80801f)) (q (w 0x6c473819d062a 0x22141f280dd155a 0x342de88e911da 0x9d43c386c30abe) (w 0x232408a8119000a 0x6c0244021800e 0x84471801b81ba 0x232400288ed110a)))) (q (q (q (w 0x8600685bd000e 0x10bc2c48e870801 0x373c04988231a56 0x85404780dd03f6) (w 0x23b413387a70042 0x3c00388c9000a 0x19043f788f28043 0xc742ed81d9196a)) (q (w 0x37c419a80730612 0x1fe435f82d705b6 0x7ec47a824b04ce 0x208c06e804d0512) (w 0x58c0d78db9023a 0x3c01081a30006 0x14476800d0abe 0x1e00388e91192))) (q (q (w 0x1284670836d0365 0x13540188cdb03ba 0x58c5cc81bb046e 0x41c08e857b0a66) (w 0x2112006c8c9000e 0x6ec4798cfb0632 0x2ecc73680b902c2 0xa8410a8159011e)) (q (w 0x23244768007001a 0x3e00282750d86 0x23b444285bd0035 0x238c08188c9000a) (w 0x3e478800f0037 0x8600381611a35 0x20d441b8b431061 0x674130840507ee))))) (q (q (q (q (w 0x13542ab8d871cd2 0x14cc035829d02c6 0x1c14c811d0af6 0x157c55680dd001e) (w 0xbe00282750d86 0xcc45a081c91b0d 0xa8201ac56f0002 0x2ab401a806b005e)) (q (w 0x3c00380050abe 0x21340208318805f 0xd3405889831bd2 0x135401540358542) (w 0x1c08e857b02c6 0xe1c65d81048057 0x2ccc68884430726 0x297c26a82e10aae))) (q (q (w 0x4742bd853302c6 0x218a01dc107000e 0xec2b78001022e 0x8da020c00f000e) (w 0x1ac0248d6f1b1a 0x15ec299816301ba 0x1040078007023a 0x10e01782750d86)) (q (w 0x218c19882a30215 0x10c2b7800111a2 0x1b0c3c386c50082 0x92c13a82630ff2) (w 0x106017800f000e 0x3612021c0d5000d 0x10402182a100d6 0x5fa007c00f005e)))) (q (q (q (w 0x243448981330032 0x289c05340199222 0x34242858b1f1c9e 0xbe21580091752) (w 0x211447182cd01b9 0x1c01780171192 0x62c3c14041801e 0x16742bd860f119a)) (q (w 0x31f40208043002e 0x3c01780050abe 0x346c150402f800e 0x3400381610083) (w 0x23cc1468dfc8087 0x346c0e080b90ff6 0x18c47388c9000e 0x2114021816308aa))) (q (q (w 0x1c215835d18a6 0x34002855f001e 0xa2021c02f11ce 0x16746b080211622) (w 0x3c2158c53005e 0xfc0b14029800e 0x7401089310382 0x1c0b88d1b1b0a)) (q (w 0x7401482a0803b 0xd74007802f0086 0x7600780050abe 0x444020401b8036) (w 0x157c64e80070016 0x3c00e802f000a 0x474059400b8036 0x74017800b02c6)))))) (q (q (q (q (q (w 0x237c18980768017 0x44688d8510c6 0x3274003801b0016 0x7401780050abe) (w 0x13c2c0400b801e 0x58c0d188e70022 0x14c005400f8006 0x58c08e8069001e)) (q (w 0x1c005802d0006 0x129c0898822801f 0x23c447183d30046 0x58c08e800711da) (w 0xc13a875f005a 0x1c7403f801b800a 0x76005800f04c6 0x23b447386e911c5))) (q (q (w 0x1c7400e807f0043 0x3c13a82630eee 0xc0b1811d000a 0x4a007c00b005a) (w 0x2c0038069008a 0x1c02980468027 0x8200ec00f0016 0x4c00e80530ae6)) (q (w 0x58c08e8005001e 0x2e005802d0006 0x6425383d30065 0x1b0c08e8d8d012e) (w 0x337412587eb04ea 0x238c01c8822801f 0x143c003401391da 0x7c04780908033)))) (q (q (q (w 0x15ba00ec007042a 0x1c018801d0056 0x25ac410401d8032 0x7c01588db0d82) (w 0x1c2400c801d0392 0x374005800704c6 0x1c7401b8010803b 0x2112010c00704c6)) (q (w 0x371453b805f00ce 0x143428780f1011e 0xd2c010842d1382 0x137c58a82230dce) (w 0xc444d811d094e 0x68c0018163005a 0x9d43bb86c3003a 0x1c13186c50e3a))) (q (q (w 0x7606e80050016 0x85403e82991b9d 0x14131871d0076 0x122010c01d01ba) (w 0x4466886302be 0x37400380211192 0xdc00d4021803a 0x1c7406e801d0042)) (q (w 0x4f458f401b84c6 0x7242168d870a16 0x1c10a801f011e 0x2dba004c0190012) (w 0x262c28684ef072a 0x10ac00b83030062 0xac2b28862803b 0x7242878009001a))))) (q (q (q (q (w 0x9d436180dd003a 0x2ddc003800b0036 0x2c287801d0392 0x26003801b002e) (w 0x320c2bd8ba50339 0x5c14b80dd0672 0x2413a86c30036 0x376a00ec019000e)) (q (w 0x1b0c1508c9b0a7e 0x1e0c466401f84ea 0x72400f85331192 0x2413a86c3003a) (w 0x2dda004c019000e 0x6400481a3052e 0x26003801b002e 0x23c4422831911e5))) (q (q (w 0x1fc01a401791da 0x58c131871d002e 0x317c0b0857b094e 0x40e080b90376) (w 0x660028009000e 0x6e2bd811d01c5 0x34656808f1a5d 0x10b413a82a10d86)) (q (w 0x3b2006cd1b000e 0x3400ecd1b0016 0x72006c0190012 0x3400fc0070392) (w 0x2132006c0090032 0x13ec03c84df034a 0xd2c1fe839d07aa 0x10b46c384a70446)))) (q (q (q (w 0x346c1f3808f0346 0x58c016811d0012 0x1c00182750f0e 0x2e6402b80dc8043) (w 0x845bb8ddd0022 0xc0b1802d023a 0x140038019001a 0xd400b400d8016)) (q (w 0x25c0b1859d094e 0x241c18d8d19ba 0x1400380010382 0x47417081628023) (w 0x1c0e080010af6 0xe9c0368dc8802f 0x2400880170336 0x4613a86c3001a))) (q (q (w 0x34004800f01b9 0xc0b180050382 0x3e00380010022 0x14478801301b9) (w 0x260a009c00302c6 0x3741098c8300be 0x3c00982630e3a 0x440018163023a)) (q (w 0x1400480070002 0x8dc0b1400f801a 0x1c150857b023a 0x46004800f1a36) (w 0x236446884e31199 0x346c006800b0022 0x72008c009001e 0x460088009001e))))))) (q (q (q (q (w 0x4e46888a11199 0x4c00385330541 0x2c00380110392 0x240078d1b001a) (w 0x37400a8dce8023 0x346c0b1811d07ce 0x4e005802d0006 0x4c745803d01b9)) (q (w 0x47413a86c3001a 0xc004800f02c6 0x84c0038011005a 0xc0b1802d023a) (w 0x340078d1b0022 0x70414b400d8012 0x22640b08024801f 0xe9c6b340118382))) (q (q (w 0x3722009c43b042a 0x58c0c9898301ea 0x320c06e40158006 0x369400a8212802f) (w 0x4413a87770026 0x4740857b001e 0x24003800b000a 0xa5c0034001801a)) (q (w 0xfe4601400f801a 0xc0c4eb80bb1a5e 0x9c24e40118856 0x336c23a8d930366) (w 0x15ec0b189dd17da 0xa8420481070036 0x3400880011a36 0x1400580070012)))) (q (q (w 0x141421b4013801e 0x3c00988c911a2 0x1c004800d0022 0x5a007c0050016) (w 0xb408e83e7052e 0x44007800302c6 0x34003800b000a 0xe00480011a36)) (q (w 0x68c0048001003d 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h55 h57 h59 h61 h95 h96 h97 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2209567 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3878,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z938,(R (R Z2009 u111 111) u119 119),Z2794⟩,⟨⟨Z281,(R Z3983 u91 91),Z281,Z281⟩,Z1224,(R u110 (R u98 Z2161 98) 110),Z3177⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,(R (R Z1469 u31 31) u61 61),(R u110 Z2309 110),Z3538⟩,⟨(R Z694 u46 46),(R u34 Z1810 34),(R Z2643 u119 119),Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3901 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1010 82),Z2040,Z2898⟩,⟨⟨(R u15 Z320 15),Z4008,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1282 u91 91) u93 93),(R Z2220 u123 123),(R u63 Z3266 63)⟩,⟨⟨Z542,Z4120,Z542,Z542⟩,(R u96 Z1540 96),(R u110 Z2370 110),Z3582⟩,⟨(R (R u15 Z750 15) u31 31),Z1855,Z2679,Z3774⟩⟩,⟨⟨⟨Z175,(R Z3922 u87 87),Z175,Z175⟩,(R u18 Z1077 18),Z2059,(R u57 Z2966 57)⟩,⟨⟨Z387,(R Z4029 u87 87),Z387,Z387⟩,(R u82 Z1328 82),Z2241,Z3335⟩,⟨⟨Z601,Z4141,Z601,Z601⟩,(R u34 (R Z1729 u2 2) 34),Z2435,Z3635⟩,⟨(R u96 Z819 96),Z1894,Z2710,Z3810⟩⟩,⟨⟨⟨Z218,(R Z3943 u87 87),Z218,Z218⟩,Z1132,Z2094,Z3085⟩,⟨⟨(R u1 Z426 1),(R Z4051 u93 93),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1402,Z2265,Z3463⟩,⟨(R u15 Z622 15),Z1777,(R (R (R Z2539 u97 97) u114 114) u121 121),Z3688⟩,⟨(R u18 (R Z900 u2 2) 18),(R u110 (R u98 Z1948 98) 110),Z2757,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,Z2014,(R Z2805 u114 114)⟩,⟨⟨Z293,Z3991,Z293,Z293⟩,(R u96 Z1228 96),Z2185,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨(R u15 Z513 15),Z4105,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1500,(R u110 Z2356 110),Z3543⟩,⟨Z714,(R u98 Z1827 98),Z2647,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3907,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z2044,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4014,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,Z1288,Z2224,(R u63 Z3272 63)⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,(R u96 (R u95 Z1633 95) 96),(R u110 Z2376 110),Z3591⟩,⟨(R u15 Z781 15),Z1868,Z2683,Z3789⟩⟩,⟨⟨⟨Z186,Z3928,Z186,Z186⟩,(R u18 Z1089 18),Z2063,(R u57 Z2972 57)⟩,⟨⟨Z398,(R (R Z4034 u91 91) u93 93),Z398,Z398⟩,(R u82 Z1334 82),Z2247,Z3343⟩,⟨⟨Z608,Z4151,Z608,Z608⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2458 u46 46),Z3642⟩,⟨(R u96 Z823 96),Z1905,(R (R Z2724 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3949,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2115 u97 97) u121 121),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z443 65),(R Z4056 u93 93),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1420 u32 32),Z2269,Z3488⟩,⟨(R u15 Z630 15),Z1781,(R u34 (R u18 Z2561 18) 34),Z3697⟩,⟨(R u82 Z906 82),Z1971,Z2767,Z3854⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,(R u18 Z983 18),Z2019,Z2872⟩,⟨⟨Z303,Z3996,Z303,Z303⟩,(R u57 Z1239 57),(R Z2196 u59 59),(R u110 Z3220 110)⟩,⟨⟨(R u15 Z519 15),Z4110,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1509,(R u110 Z2361 110),Z3566⟩,⟨(R u15 Z725 15),(R u98 Z1837 98),Z2655,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3912,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,Z2051,(R u57 Z2920 57)⟩,⟨⟨Z366,(R (R Z4018 u87 87) u93 93),Z366,Z366⟩,(R u18 Z1303 18),Z2229,Z3319⟩,⟨⟨Z587,Z4131,Z587,Z587⟩,(R u96 (R u95 Z1638 95) 96),(R u63 Z2390 63),Z3596⟩,⟨Z788,Z1880,Z2693,Z3799⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3932,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),(R u57 Z2070 57),Z3003⟩,⟨⟨Z403,(R Z4040 u91 91),Z403,Z403⟩,Z1355,Z2254,Z3405⟩,⟨⟨Z614,Z4157,Z614,Z614⟩,Z1754,(R u110 Z2472 110),Z3665⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1918 34),(R (R Z2748 u119 119) u125 125),Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3953,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1185,(R u34 Z2125 34),Z3113⟩,⟨⟨(R u65 Z450 65),(R Z4061 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1437 96),Z2275,Z3495⟩,⟨(R u15 Z634 15),Z1792,(R (R Z2615 u55 55) u59 59),Z3718⟩,⟨Z917,(R Z1984 u55 55),Z2778,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3896,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),Z2028,(R Z2882 u55 55)⟩,⟨⟨(R u15 Z314 15),Z4000,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u57 Z1248 57),Z2211,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z529 15),Z4115,(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1522 u32 32),(R u110 Z2365 110),Z3577⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1841 98),Z2670,Z3764⟩⟩,⟨⟨⟨Z158,Z3917,Z158,Z158⟩,Z1046,Z2055,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z380,(R Z4024 u87 87),Z380,Z380⟩,(R u82 Z1319 82),Z2235,Z3327⟩,⟨⟨Z594,Z4136,Z594,Z594⟩,(R u34 (R u1 Z1666 1) 34),(R u63 (R u15 Z2398 15) 63),Z3613⟩,⟨(R u96 Z815 96),Z1887,(R Z2697 u114 114),Z3805⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3938,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),(R u57 Z2080 57),(R (R Z3015 u114 114) u121 121)⟩,⟨⟨(R u1 Z420 1),(R Z4045 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1367 u31 31) u59 59),Z2258,Z3452⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1766,Z2488,Z3682⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),(R (R Z2752 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨Z261,Z3959,Z261,Z261⟩,Z1192,(R u98 Z2152 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z471,Z4081,Z471,Z471⟩,Z1452,(R (R Z2299 u46 46) u61 61),Z3517⟩,⟨Z653,Z1799,Z2623,Z3724⟩,⟨Z934,Z1997,Z2783,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,Z940,(R (R Z2010 u111 111) u119 119),Z2795⟩,⟨⟨Z282,(R Z3984 u91 91),Z282,Z282⟩,(R u96 Z1225 96),Z2170,Z3188⟩,⟨⟨Z498,Z4101,Z498,Z498⟩,(R (R Z1470 u31 31) u61 61),(R u110 Z2311 110),Z3539⟩,⟨(R Z695 u46 46),(R u34 Z1811 34),(R Z2644 u123 123),Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3902 u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),Z2041,Z2901⟩,⟨⟨Z330,Z4009,Z330,Z330⟩,(R (R (R Z1283 u91 91) u93 93) u121 121),(R (R Z2221 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,(R u96 Z1541 96),(R u110 Z2371 110),Z3585⟩,⟨Z777,Z1860,Z2680,Z3784⟩⟩,⟨⟨⟨Z176,(R Z3923 u91 91),Z176,Z176⟩,(R u18 Z1081 18),Z2060,(R u57 Z2968 57)⟩,⟨⟨Z389,(R Z4030 u87 87),Z389,Z389⟩,(R u82 Z1329 82),Z2242,Z3337⟩,⟨⟨Z605,Z4143,Z605,Z605⟩,(R u98 Z1735 98),Z2453,Z3637⟩,⟨(R u96 Z820 96),Z1898,Z2719,Z3813⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3944 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1135,Z2103,Z3087⟩,⟨⟨Z429,(R Z4053 u93 93),Z429,Z429⟩,Z1403,Z2266,Z3464⟩,⟨Z624,Z1778,(R u34 (R u18 Z2551 18) 34),Z3689⟩,⟨(R u82 Z901 82),(R u110 (R u98 Z1949 98) 110),Z2761,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),Z2016,Z2859⟩,⟨⟨(R Z296 u66 66),Z3993,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1231 u87 87),(R Z2191 u59 59),(R Z3199 u61 61)⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,Z1506,(R u110 Z2357 110),Z3545⟩,⟨(R u110 Z716 110),(R u98 Z1828 98),Z2652,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3908,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,Z2045,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4015,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u18 Z1293 18),Z2226,(R Z3290 u32 32)⟩,⟨⟨Z571,Z4127,Z571,Z571⟩,(R u96 (R u95 Z1634 95) 96),(R u110 Z2380 110),Z3593⟩,⟨(R u15 Z782 15),Z1874,Z2690,Z3792⟩⟩,⟨⟨⟨Z187,Z3929,Z187,Z187⟩,(R u18 Z1094 18),Z2064,Z2977⟩,⟨⟨Z400,(R Z4036 u91 91),Z400,Z400⟩,Z1337,Z2250,Z3366⟩,⟨⟨Z611,Z4153,Z611,Z611⟩,Z1746,(R Z2459 u46 46),Z3644⟩,⟨Z830,(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3950,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2116 u97 97) u121 121),(R Z3096 u59 59)⟩,⟨⟨(R u65 Z446 65),(R Z4057 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1432 96),Z2270,Z3489⟩,⟨(R u15 Z631 15),Z1789,Z2594,Z3704⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),Z2768,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3889,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z2020,Z2879⟩,⟨⟨(R u15 Z308 15),Z3997,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u57 Z1242 57),Z2198,Z3221⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1510,(R u110 Z2362 110),Z3572⟩,⟨(R u15 Z726 15),(R u98 Z1838 98),Z2656,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3913,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z2052,(R u57 Z2922 57)⟩,⟨⟨Z372,(R Z4020 u87 87),Z372,Z372⟩,(R u18 Z1306 18),Z2230,Z3321⟩,⟨⟨Z588,Z4132,Z588,Z588⟩,(R u96 (R u95 Z1640 95) 96),(R u63 (R u15 Z2392 15) 63),Z3598⟩,⟨Z790,Z1881,(R Z2694 u114 114),Z3800⟩⟩,⟨⟨⟨Z194,Z3934,Z194,Z194⟩,(R u82 Z1109 82),(R u57 Z2074 57),Z3004⟩,⟨⟨Z404,(R Z4041 u91 91),Z404,Z404⟩,(R (R Z1363 u31 31) u59 59),Z2255,Z3424⟩,⟨⟨Z615,Z4158,Z615,Z615⟩,Z1763,(R u110 Z2474 110),Z3668⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R Z2749 u119 119),Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1186,(R u98 Z2145 98),Z3117⟩,⟨⟨(R u65 Z452 65),(R Z4063 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1438 96),Z2276,Z3496⟩,⟨Z638,(R Z1794 u97 97),(R (R Z2616 u55 55) u59 59),Z3719⟩,⟨Z922,Z1985,Z2779,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),Z2031,(R Z2883 u55 55)⟩,⟨⟨(R u15 Z315 15),Z4003,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u57 Z1251 57),(R (R Z2217 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨⟨(R u15 Z530 15),Z4116,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1526 u32 32),(R u110 Z2367 110),Z3578⟩,⟨(R (R u15 Z747 15) u31 31),Z1850,Z2671,Z3765⟩⟩,⟨⟨⟨Z159,Z3918,Z159,Z159⟩,Z1048,Z2056,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z382,(R Z4025 u87 87),Z382,Z382⟩,(R u82 Z1322 82),Z2236,Z3328⟩,⟨⟨Z595,Z4137,Z595,Z595⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2399 63),Z3620⟩,⟨Z816,Z1888,(R Z2699 u114 114),Z3806⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3939,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1121 82),(R u57 Z2083 57),(R (R Z3016 u114 114) u121 121)⟩,⟨⟨(R u1 Z421 1),(R Z4046 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,Z2259,Z3456⟩,⟨⟨(R u15 Z619 15),Z4164,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1768,(R u57 Z2499 57),Z3683⟩,⟨(R u82 (R u65 Z866 65) 82),(R u110 (R u98 Z1942 98) 110),Z2753,Z3837⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3960,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1208 u32 32),(R u110 (R u98 Z2154 98) 110),(R Z3121 u123 123)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,Z1453,(R (R Z2300 u46 46) u61 61),Z3524⟩,⟨(R (R Z670 u79 79) u93 93),(R u34 Z1800 34),Z2630,Z3725⟩,⟨Z935,(R (R Z2005 u111 111) u119 119),Z2787,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z964 u87 87) u91 91),Z2011,(R Z2802 u114 114)⟩,⟨⟨Z287,(R Z3985 u93 93),Z287,Z287⟩,(R u96 Z1226 96),Z2172,Z3190⟩,⟨⟨(R Z510 u66 66),Z4103,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1471 u31 31) u61 61),Z2320,Z3540⟩,⟨Z702,(R u34 Z1813 34),(R (R Z2645 u119 119) u123 123),Z3738⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3904,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),Z2042,Z2904⟩,⟨⟨Z333,Z4010,Z333,Z333⟩,(R (R Z1286 u93 93) u121 121),(R (R Z2222 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4123,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u96 Z1542 96),(R u110 Z2374 110),Z3586⟩,⟨(R u15 Z778 15),Z1866,Z2681,Z3786⟩⟩,⟨⟨⟨Z184,(R Z3924 u93 93),Z184,Z184⟩,(R u18 Z1083 18),Z2061,(R u57 Z2969 57)⟩,⟨⟨Z391,(R Z4032 u87 87),Z391,Z391⟩,(R u82 Z1331 82),Z2243,Z3339⟩,⟨⟨Z606,Z4145,Z606,Z606⟩,(R u98 Z1736 98),(R Z2456 u46 46),Z3639⟩,⟨Z821,(R Z1900 u97 97),(R (R Z2721 u55 55) u61 61),Z3816⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3945 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,(R Z2112 u97 97),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z434 65),(R Z4054 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1404,Z2267,Z3465⟩,⟨Z626,Z1779,(R u34 (R u18 Z2557 18) 34),Z3690⟩,⟨(R u82 Z902 82),Z1958,Z2762,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z974 18),Z2017,Z2870⟩,⟨⟨(R Z298 u66 66),Z3994,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1235,(R Z2193 u59 59),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨(R u15 Z517 15),Z4108,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1507,(R u110 Z2358 110),Z3547⟩,⟨(R u110 Z717 110),(R u98 Z1829 98),Z2653,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,Z2046,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4016,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u18 Z1297 18),Z2227,Z3317⟩,⟨⟨Z584,Z4128,Z584,Z584⟩,(R u96 (R u95 Z1635 95) 96),(R u110 Z2381 110),Z3594⟩,⟨(R u15 Z784 15),Z1875,Z2691,Z3794⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3930,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1103 82),Z2065,Z2978⟩,⟨⟨Z401,(R Z4038 u91 91),Z401,Z401⟩,Z1343,Z2252,Z3375⟩,⟨⟨Z612,Z4154,Z612,Z612⟩,Z1751,Z2460,Z3651⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),Z2732,Z3827⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3951,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),Z2117,Z3111⟩,⟨⟨(R u65 Z447 65),(R Z4059 u93 93),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1433 96),Z2271,Z3491⟩,⟨(R u15 Z632 15),Z1790,Z2598,Z3706⟩,⟨(R u82 Z910 82),(R Z1982 u55 55),Z2773,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3891,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),Z2021,(R Z2880 u55 55)⟩,⟨⟨(R u15 Z309 15),Z3998,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u57 Z1245 57),Z2200,(R u110 Z3222 110)⟩,⟨⟨(R u15 Z524 15),Z4113,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1519,(R u110 Z2363 110),Z3574⟩,⟨(R u15 Z729 15),(R u98 Z1839 98),Z2664,Z3762⟩⟩,⟨⟨⟨Z139,Z3914,Z139,Z139⟩,Z1039,Z2053,(R u57 Z2932 57)⟩,⟨⟨Z374,(R Z4022 u87 87),Z374,Z374⟩,Z1311,Z2231,Z3323⟩,⟨⟨Z590,Z4133,Z590,Z590⟩,(R (R u96 Z1658 96) u128 128),(R u63 Z2394 63),Z3602⟩,⟨Z795,Z1882,(R Z2695 u114 114),Z3801⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3935,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),(R u57 Z2076 57),Z3007⟩,⟨⟨Z405,(R Z4042 u91 91),Z405,Z405⟩,(R (R Z1364 u31 31) u59 59),Z2256,Z3434⟩,⟨⟨Z616,Z4160,Z616,Z616⟩,Z1764,(R u110 Z2476 110),Z3670⟩,⟨(R u82 (R u65 Z859 65) 82),(R u110 (R u98 Z1936 98) 110),(R (R Z2750 u119 119) u125 125),Z3832⟩⟩,⟨⟨⟨Z244,Z3956,Z244,Z244⟩,Z1188,(R u110 (R u98 Z2148 98) 110),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z459,(R Z4064 u93 93),Z459,Z459⟩,(R u96 Z1439 96),Z2294,Z3500⟩,⟨Z643,(R Z1795 u97 97),(R (R Z2619 u55 55) u59 59),Z3721⟩,⟨Z924,Z1988,Z2781,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3899,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),Z2032,(R Z2884 u55 55)⟩,⟨⟨(R u15 Z317 15),Z4006,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u57 Z1254 57),(R Z2218 u111 111),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z531 15),Z4118,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u96 Z1538 96),(R u110 Z2368 110),Z3579⟩,⟨(R (R u15 Z748 15) u31 31),Z1852,Z2673,Z3769⟩⟩,⟨⟨⟨Z172,Z3920,Z172,Z172⟩,(R (R Z1070 u87 87) u93 93),Z2057,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z384,(R Z4026 u87 87),Z384,Z384⟩,(R u82 Z1323 82),Z2239,Z3331⟩,⟨⟨Z599,Z4139,Z599,Z599⟩,(R u34 (R u1 Z1669 1) 34),(R u63 (R u15 Z2401 15) 63),Z3632⟩,⟨(R u96 Z817 96),Z1892,Z2700,Z3808⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3941,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1126,Z2086,Z3071⟩,⟨⟨(R u1 Z423 1),(R Z4048 u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1397,Z2261,Z3460⟩,⟨⟨(R u15 Z620 15),Z4167,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1769,Z2511,Z3684⟩,⟨(R u18 Z890 18),(R u98 Z1943 98),Z2755,Z3839⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3981 u87 87),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1222 96),(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z486,Z4093,Z486,Z486⟩,Z1455,(R Z2302 u61 61),Z3525⟩,⟨Z671,(R u34 Z1801 34),(R (R Z2641 u119 119) u123 123),Z3729⟩,⟨Z936,(R Z2006 u111 111),Z2788,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z969 u87 87) u91 91),Z2013,(R Z2804 u114 114)⟩,⟨⟨Z288,(R Z3986 u93 93),Z288,Z288⟩,Z1227,Z2174,Z3195⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨Z703,(R u98 Z1826 98),(R (R Z2646 u119 119) u123 123),Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3906,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,Z2043,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4013,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R (R (R Z1287 u91 91) u93 93) u121 121),Z2223,(R u63 Z3270 63)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4124,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R Z1551 u93 93),(R u110 Z2375 110),Z3589⟩,⟨(R u15 Z779 15),Z1867,Z2682,Z3787⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,(R u18 Z1087 18),Z2062,(R u57 Z2971 57)⟩,⟨⟨Z395,(R Z4033 u87 87),Z395,Z395⟩,(R u82 Z1332 82),Z2244,Z3341⟩,⟨⟨Z607,Z4149,Z607,Z607⟩,(R u98 Z1739 98),(R Z2457 u46 46),Z3641⟩,⟨(R u96 Z822 96),(R Z1903 u97 97),(R (R Z2722 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3947,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2114 u97 97) u121 121),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z441 65),(R Z4055 u93 93),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1415 u32 32),Z2268,Z3467⟩,⟨Z628,Z1780,(R u34 (R u18 Z2560 18) 34),Z3691⟩,⟨(R u82 Z903 82),Z1959,Z2763,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3885,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z981 18),Z2018,Z2871⟩,⟨⟨Z300,Z3995,Z300,Z300⟩,Z1236,(R Z2195 u59 59),(R (R Z3201 u46 46) u61 61)⟩,⟨⟨(R u15 Z518 15),Z4109,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1508,(R u110 Z2359 110),Z3559⟩,⟨Z718,(R u98 Z1836 98),Z2654,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,Z2047,(R Z2911 u128 128)⟩,⟨⟨Z353,(R (R Z4017 u87 87) u91 91),Z353,Z353⟩,(R u18 Z1299 18),Z2228,Z3318⟩,⟨⟨Z586,Z4129,Z586,Z586⟩,(R u96 (R u95 Z1637 95) 96),(R u63 Z2385 63),Z3595⟩,⟨(R u15 Z786 15),Z1877,Z2692,Z3795⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3931,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),(R u57 Z2067 57),Z2991⟩,⟨⟨Z402,(R Z4039 u91 91),Z402,Z402⟩,Z1349,Z2253,Z3395⟩,⟨⟨Z613,Z4156,Z613,Z613⟩,Z1752,(R Z2461 u46 46),Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1917 34),(R (R Z2747 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3952,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R u34 Z2119 34),Z3112⟩,⟨⟨(R u65 Z449 65),(R Z4060 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1436,Z2273,Z3493⟩,⟨(R u15 Z633 15),Z1791,Z2604,Z3716⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1983 u55 55),Z2776,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3895,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),Z2025,(R Z2881 u55 55)⟩,⟨⟨Z310,Z3999,Z310,Z310⟩,Z1247,Z2205,(R u110 Z3223 110)⟩,⟨⟨(R u15 Z525 15),Z4114,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1520,(R u110 Z2364 110),Z3575⟩,⟨(R u15 Z735 15),(R u98 Z1840 98),Z2665,Z3763⟩⟩,⟨⟨⟨Z146,Z3916,Z146,Z146⟩,Z1044,Z2054,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z377,(R Z4023 u87 87),Z377,Z377⟩,(R u82 Z1316 82),Z2233,Z3325⟩,⟨⟨Z593,Z4135,Z593,Z593⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2396 63),Z3603⟩,⟨Z814,Z1886,(R Z2696 u114 114),Z3803⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3936,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z2077,(R (R Z3012 u114 114) u121 121)⟩,⟨⟨(R u1 Z417 1),(R Z4044 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u31 31) u59 59),Z2257,Z3445⟩,⟨⟨Z617,Z4161,Z617,Z617⟩,Z1765,(R (R Z2486 u111 111) u128 128),Z3680⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),(R Z2751 u125 125),Z3833⟩⟩,⟨⟨⟨Z249,Z3957,Z249,Z249⟩,Z1189,(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,(R Z1444 u91 91),(R (R Z2297 u46 46) u61 61),Z3505⟩,⟨Z651,(R Z1796 u97 97),(R (R Z2620 u55 55) u59 59),Z3722⟩,⟨Z926,Z1991,Z2782,Z3868⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z3900 u87 87),Z113,Z113⟩,(R u82 Z1009 82),Z2039,Z2897⟩,⟨⟨(R u15 Z318 15),Z4007,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1256,(R (R Z2219 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨⟨Z536,Z4119,Z536,Z536⟩,(R u96 Z1539 96),(R u110 Z2369 110),Z3581⟩,⟨(R (R u15 Z749 15) u31 31),Z1854,Z2678,Z3773⟩⟩,⟨⟨⟨Z174,Z3921,Z174,Z174⟩,Z1076,Z2058,Z2965⟩,⟨⟨Z385,(R Z4028 u87 87),Z385,Z385⟩,(R u82 Z1325 82),Z2240,Z3333⟩,⟨⟨Z600,Z4140,Z600,Z600⟩,(R u34 Z1719 34),(R u63 (R u15 Z2402 15) 63),Z3633⟩,⟨Z818,Z1893,Z2706,Z3809⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3942,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,Z2091,Z3084⟩,⟨⟨(R u1 Z424 1),(R Z4049 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1398,Z2262,Z3462⟩,⟨(R u15 Z621 15),Z1770,(R (R (R Z2538 u97 97) u114 114) u121 121),Z3686⟩,⟨(R u18 Z891 18),(R u98 Z1944 98),Z2756,Z3840⟩⟩,⟨⟨⟨Z275,(R Z3982 u87 87),Z275,Z275⟩,(R u96 Z1223 96),(R u110 (R u98 Z2160 98) 110),(R Z3123 u128 128)⟩,⟨⟨Z489,Z4095,Z489,Z489⟩,Z1464,(R u110 Z2307 110),Z3536⟩,⟨(R Z693 u46 46),(R u34 Z1802 34),(R (R Z2642 u119 119) u123 123),Z3733⟩,⟨Z937,(R (R Z2008 u111 111) u119 119),Z2793,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
