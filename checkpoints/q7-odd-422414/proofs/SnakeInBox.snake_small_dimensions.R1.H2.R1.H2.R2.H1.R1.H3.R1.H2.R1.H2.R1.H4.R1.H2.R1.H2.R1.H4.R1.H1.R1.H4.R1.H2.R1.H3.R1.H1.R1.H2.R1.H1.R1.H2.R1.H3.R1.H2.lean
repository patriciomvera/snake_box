import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1425443) (lf 155655) (lf 155655)) (lf 1368103) (lf 15638077641) (lf 1099011914909499570)) (node (node (lf 9731956875) (lf 133053390143546) (lf 9731956875) (lf 9731956875)) (lf 11745419407) (lf 6241820755) (lf 3547567)) (node (node (lf 47830836371463) (lf 138554572243056) (lf 47830836371463) (lf 47830836371463)) (lf 31339772698647) (lf 68725987057741) (lf 3342663)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 14027415751) (lf 136905641320629)) (node (node (lf 44533509398537) (lf 15033172035) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849681) (lf 188022327492678) (lf 3359007)) (node (lf 10330428900450345598996) (lf 35737953558569) (lf 1135028616763703452) (lf 3539291)) (node (lf 53328528793629) (lf 1499311) (lf 129207851638955) (lf 85772107743256))) (node (node (node (lf 900812294115631238) (lf 14362722390) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994736873683535806474) (lf 14027399313) (lf 16712114409)) (node (node (lf 1812111379) (lf 123159932829786) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 15101239449) (lf 3309867)) (node (lf 50031738740763) (lf 7084382990303170461848) (lf 827491) (lf 3178861)) (node (lf 123705863954589) (lf 614467) (lf 925799) (lf 86871887822876))) (node (node (node (lf 11476787339) (lf 12214640694) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 102158438002440724053245970) (lf 139104597409980)) (node (node (lf 10182981059645284720658) (lf 15704342629) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3557187605) (lf 120410684874907) (lf 3522875)) (node (lf 120409073868939) (lf 35738222026805) (lf 127558852821158) (lf 3252619)) (node (lf 319523) (lf 14430036103) (lf 132506990543024) (lf 10940039198)))) (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 58829979607051) (lf 68727597867123)) (node (node (lf 10671497359) (lf 117660629778496) (lf 10671497359) (lf 10671497359)) (lf 62126769446957) (lf 6241820693) (lf 3244303)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 105181121531399715324264476) (lf 3162451)) (node (lf 1288047087694594062) (lf 139101174472861) (lf 1117020816129196200) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 89464347826477860678582280) (lf 13960298694) (lf 139104933028053)) (node (node (lf 97317584773263) (lf 16241279043) (lf 97317584773263) (lf 97317584773263)) (lf 106114751733905) (lf 14430134471) (lf 3522847)) (node (lf 12416393353) (lf 66524279136281) (lf 193520556802080) (lf 3375457)) (node (lf 35736342749201) (lf 1581121) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 2885787659) (lf 15436464230) (lf 2885787659) (lf 2885787659)) (lf 129204361715851) (lf 132506252353737) (lf 2072701)) (node (node (lf 5570224147) (lf 131956025983066) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 16711950489) (lf 3277107)) (node (lf 87421711769747) (lf 33539064487979) (lf 1892455) (lf 3162479)) (node (lf 106113677893785) (lf 630857) (lf 7584194665) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 133053121708086) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 118211795902611) (lf 1139544861982818492)) (node (node (lf 117108525670547) (lf 16912449637) (lf 117108525670547) (lf 117108525670547)) (lf 12416622771) (lf 120960977551514) (lf 3440961)) (node (lf 51131384569877) (lf 68723570860085) (lf 1908841) (lf 3449251)) (node (lf 1368227) (lf 1646665) (lf 64329148424243) (lf 105563719991326)))) (node (node (node (node (lf 89070240874630) (lf 548899) (lf 89070240874630) (lf 89070240874630)) (lf 127005875298439) (lf 15772246155) (lf 68727329415221)) (node (node (lf 10671480967) (lf 126456722931776) (lf 10671480967) (lf 10671480967)) (lf 11216124826914660876304) (lf 16443416787) (lf 3375385)) (node (lf 118208171532435) (lf 12416639143) (lf 139103053766869) (lf 3408215)) (node (lf 10805829775) (lf 9298023808194401697964) (lf 7315742795) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 1712209) (lf 1117027414004367540)) (node (node (lf 114910844690577) (lf 123159664394326) (lf 114910844690577) (lf 114910844690577)) (lf 7084346957107568115856) (lf 16711868629) (lf 3260709)) (node (lf 50029859676187) (lf 66524816023577) (lf 15101206689) (lf 3514795)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 139104396091627) (lf 119856968712216))) (node (node (node (lf 2885902347) (lf 16644423800) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 1080987069898621072) (lf 1711436585663037500)) (node (node (lf 12013707411) (lf 15033213024) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 1117010369560772760) (lf 3408183)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 6913024071) (lf 3359091)) (node (lf 123708011454621) (lf 1736904) (lf 7584161841) (lf 123155772080156))) (node (node (node (lf 86321394720907) (lf 12482797626) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 133605361377491) (lf 3227907)) (node (node (lf 17044108140563) (lf 136354877866086) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 53332555817037) (lf 3178821)) (node (lf 103914386186381) (lf 68723839311925) (lf 66528037642313) (lf 3219847)) (node (lf 368681) (lf 5436416009) (lf 1666395090623021106) (lf 123155906297886)))) (node (node (node (node (lf 4764803079) (lf 14630469667) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 6241755211) (lf 112434676543674628493180980)) (node (node (lf 1187857) (lf 136352327729216) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 16443482325) (lf 3244315)) (node (lf 118209782145159) (lf 828762948696850582) (lf 139103322218653) (lf 3359067)) (node (lf 1318945) (lf 1581215) (lf 7181262891) (lf 128652524994576))) (node (node (node (lf 9740205152083657170950) (lf 12215238710) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8560118009301034123400) (lf 53331750363153) (lf 206716307144808)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878454323) (lf 16711868617) (lf 3211559)) (node (lf 32437673615379) (lf 136902151184565) (lf 133606435250403) (lf 3309923)) (node (lf 35736342700049) (lf 12953559201) (lf 131957302050988) (lf 131951596797976))) (node (node (node (lf 10403029131) (lf 12214362166) (lf 10403029131) (lf 10403029131)) (lf 3288702989) (lf 63228026216531) (lf 139104664527037)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 8929061901273685835922) (lf 1558296054712647754) (lf 3359035)) (node (lf 120407194820755) (lf 12550824107) (lf 128108608643239) (lf 3539315)) (node (lf 123708011454609) (lf 15503794375) (lf 132507057660081) (lf 133051376877596))) (node (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 97318524477583) (lf 981902380739747986) (lf 3326211)) (node (node (lf 47832447000599) (lf 136355146301546) (lf 47832447000599) (lf 47832447000599)) (lf 16443154581) (lf 68725718605901) (lf 3293509)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 136905372803303) (lf 3441021)) (node (lf 1417385) (lf 1646791) (lf 133605898215603) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1425571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540153895) (lf 1908937) (lf 1099011914909499570)) (node (node (lf 87420906365063) (lf 136351925076026) (lf 87420906365063) (lf 87420906365063)) (lf 792729753094504590) (lf 7852433491) (lf 3383707)) (node (node (lf 47832447049751) (lf 136355683172466) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 53332555702301) (lf 3424585)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 3288670217) (lf 14027415695) (lf 139104664576213)) (node (node (lf 82209907429036952849072136) (lf 15435874371) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 188022327492630) (lf 3408159)) (node (lf 10330428900450345598984) (lf 35737953558553) (lf 1135030266232471708) (lf 3244381)) (node (lf 18144022437905) (lf 1499295) (lf 129758144512202) (lf 86871619387416))) (node (node (node (lf 900812294652502150) (lf 14631157850) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 16175079633) (lf 136905641238713)) (node (node (lf 3422724115) (lf 14630559834) (lf 3422724115) (lf 3422724115)) (lf 92487031301390908245950482) (lf 16711852185) (lf 3326251)) (node (lf 50031738707987) (lf 9150449853405433594008) (lf 860261) (lf 3244397)) (node (lf 123705863954585) (lf 680003) (lf 876647) (lf 11678220316))) (node (node (node (lf 13624270987) (lf 126456051843126) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 102158438020455122562727954) (lf 139104597278908)) (node (node (lf 10182981059645553156114) (lf 16107044965) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852171315) (lf 120960977617098) (lf 3350935)) (node (lf 6862900449933387776138) (lf 35738222026797) (lf 1044962122311188646) (lf 3375481)) (node (lf 352291) (lf 15503777927) (lf 132506722107568) (lf 11678236702)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 12175328511995280900106) (lf 66528306159701)) (node (node (lf 11745239183) (lf 119859653066816) (lf 11745239183) (lf 11745239183)) (lf 35737416572945) (lf 7852433429) (lf 3522833)) (node (lf 87421443301511) (lf 1396146674501730326) (lf 123709890978005) (lf 3293523)) (node (lf 1288047087694561294) (lf 139100905971869) (lf 1117024664621220008) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 13960298638) (lf 139104933028021)) (node (node (lf 114909770817679) (lf 16643981379) (lf 114909770817679) (lf 114909770817679)) (lf 132504104607913) (lf 14430036119) (lf 3178789)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 1585320401323032608) (lf 3408225)) (node (lf 53328528793617) (lf 35738222010417) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 1812062219) (lf 15704899690) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 123709085524113) (lf 68727329366109)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 16711753881) (lf 3309875)) (node (lf 120407194837147) (lf 33539064487963) (lf 7047274595) (lf 3211631)) (node (lf 123705863938201) (lf 696393) (lf 7584194641) (lf 10469531676))) (node (node (node (lf 7453250302387237781643) (lf 136351656640566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 133605361361107) (lf 3162371)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 120410617757850) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 33539064438813) (lf 66528037642343) (lf 3506553)) (node (lf 1400995) (lf 5436416071) (lf 1666395641519816786) (lf 10603749406)))) (node (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 129207314768011) (lf 68727597867093)) (node (node (lf 11745222791) (lf 128655746220096) (lf 11745222791) (lf 11745222791)) (lf 106114751783085) (lf 1810645) (lf 3424537)) (node (lf 118209782145171) (lf 12282388647) (lf 121510733455517) (lf 3424599)) (node (lf 10671579279) (lf 1581243) (lf 7315742763) (lf 119856431841296))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 62128917192781) (lf 1135041812513849524)) (node (node (lf 6493974569610265067656) (lf 14362124374) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827363070096) (lf 14430150809) (lf 3309861)) (node (lf 32437539397651) (lf 136901614297269) (lf 123709823778976) (lf 3539297)) (node (lf 35736342732817) (lf 1441187618913386528) (lf 132507057873069) (lf 123155503644696))) (node (node (node (lf 5033385995) (lf 16912859260) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 1728595) (lf 1711436585662906428)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 1117015867118911640) (lf 3424567)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 6913024039) (lf 3391859)) (node (lf 106113677861009) (lf 1630279) (lf 7583965233) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 120410953375891) (lf 3260675)) (node (node (lf 17044108140551) (lf 138553901154406) (lf 17044108140551) (lf 17044108140551)) (lf 12416622741) (lf 68725987057755) (lf 3195205)) (node (lf 103914654638221) (lf 68723839311917) (lf 66527500509225) (lf 3375485)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 134706483716307) (lf 10604027934)))) (node (node (node (node (lf 1543626759) (lf 14631067738) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 7315497035) (lf 112434676557187076642734132)) (node (node (lf 9346855575561) (lf 138551351017536) (lf 9346855575561) (lf 9346855575561)) (lf 132503030849705) (lf 16443416725) (lf 3391773)) (node (lf 6715326495144419672198) (lf 1515577) (lf 139103053717661) (lf 3391835)) (node (lf 18144022470681) (lf 1532087) (lf 130307900334283) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 12483674170) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 62128917192721) (lf 1693419988130267192)) (node (node (lf 7674638256168252850312) (lf 133055269191766) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284424723) (lf 14430052505) (lf 3309863)) (node (lf 50029859659795) (lf 136901614280857) (lf 128658297348258) (lf 3342691)) (node (lf 53328528744465) (lf 12953526449) (lf 138554371817644) (lf 133051108442136))) (node (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 63227757748243) (lf 139104664395965)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 1558296054712647706) (lf 3391803)) (node (lf 102815008776331) (lf 12550824091) (lf 128108608413863) (lf 3277173)) (node (lf 7084274890716363292816) (lf 13490512007) (lf 132506789224625) (lf 136349911810076))) (node (node (node (lf 17043571204103) (lf 126456320278586) (lf 17043571204103) (lf 17043571204103)) (lf 11879702671) (lf 1089988771796639890) (lf 3350935)) (node (node (lf 30238650327059) (lf 138554169589866) (lf 30238650327059) (lf 30238650327059)) (lf 9002857885867424759956) (lf 68725718605853) (lf 3342661)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 132506789404873) (lf 3506557)) (node (lf 1482921) (lf 15638012103) (lf 134156727894226) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 1646729) (lf 133605831098546)) (node (node (lf 96216999387271) (lf 138550948364346) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 5704933397) (lf 3326217)) (node (node (lf 47832446984199) (lf 138554706460786) (lf 47832446984199) (lf 47832446984199)) (lf 11437233557518980268054) (lf 68725987057693) (lf 3260747)) (node (lf 1302559) (lf 106115557073053) (lf 136905372803241) (lf 86871082516496))) (node (node (node (lf 4765048839) (lf 15704342563) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 14027382927) (lf 139104664576181)) (node (node (lf 79724190736521) (lf 15704342595) (lf 79724190736521) (lf 79724190736521)) (lf 132504104607917) (lf 188022327394326) (lf 3440927)) (node (lf 10805780629) (lf 66524816023607) (lf 1843297) (lf 3277149)) (node (lf 35736342749209) (lf 1433759) (lf 129758144512170) (lf 11678187544))) (node (node (node (lf 1138699) (lf 15033811040) (lf 1138699) (lf 1138699)) (lf 129204227498123) (lf 15101206673) (lf 16712114361)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 92487031319405306755432466) (lf 16711950537) (lf 3211569)) (node (lf 50031738707979) (lf 9150449853405433495704) (lf 893029) (lf 3309933)) (node (lf 123708011454623) (lf 811075) (lf 201218144944230) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 128655075131446) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 120410953392339) (lf 139104060407996)) (node (node (lf 86321931657363) (lf 16241279077) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 990912328639266970) (lf 3375425)) (node (lf 8043618172539877081226) (lf 35738222026781) (lf 127558852591782) (lf 3408249)) (node (lf 417827) (lf 127008023044231) (lf 1085497268139327664) (lf 100066161770526)))) (node (node (node (node (lf 1335435) (lf 12885426211) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 15772377291) (lf 66528306159669)) (node (node (lf 10671480971) (lf 123158187999296) (lf 10671480971) (lf 10671480971)) (lf 62126769446953) (lf 1745107) (lf 3178773)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 139103322218715) (lf 3342675)) (node (lf 1288046537603203086) (lf 139100905906333) (lf 1925227) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 16241279011) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 13960265870) (lf 139104664330421)) (node (node (lf 97317584773261) (lf 16912449603) (lf 97317584773261) (lf 97317584773261)) (lf 132503030800529) (lf 118211594469526) (lf 3195173)) (node (lf 1269787) (lf 66524816023605) (lf 193520556703776) (lf 3440993)) (node (lf 53330676293663) (lf 11806208974138999439392) (lf 68726792233005) (lf 10201096216))) (node (node (node (lf 2885804043) (lf 16107552880) (lf 2885804043) (lf 2885804043)) (lf 8633913990596238000266) (lf 132505178546321) (lf 68727329235005)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 133603213631667) (lf 1117015867253227720) (lf 3326259)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 7047274567) (lf 3244399)) (node (lf 106113677893777) (lf 11953940565911115726914) (lf 7584194609) (lf 117658213859356))) (node (node (node (lf 1155085) (lf 138550679928886) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 120410819158163) (lf 3187075)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 1810525) (lf 3522881)) (node (lf 85837127663781805736280076) (lf 68723570860077) (lf 66527500755017) (lf 3539321)) (node (lf 1466531) (lf 7047028807) (lf 1666395641519816754) (lf 117658348077086)))) (node (node (node (node (lf 1006706695) (lf 14362001443) (lf 1006706695) (lf 1006706695)) (lf 8486285992611741450374) (lf 128657491845258) (lf 68727597867061)) (node (node (lf 11745353871) (lf 131954281152576) (lf 11745353871) (lf 11745353871)) (lf 97318524526737) (lf 2007253) (lf 3490073)) (node (lf 118208171532423) (lf 12282388631) (lf 139103053766813) (lf 3490135)) (node (lf 10671546511) (lf 1581239) (lf 7181459531) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 16912449571) (lf 40133852274697) (lf 40133852274697)) (lf 15637815465) (lf 53331750395921) (lf 1135043461982617780)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 15101255881) (lf 3326245)) (node (lf 32437539397643) (lf 136901614297257) (lf 1859683) (lf 3162467)) (node (lf 53328528777233) (lf 1441187618644951072) (lf 139104127639725) (lf 126454038577176))) (node (node (node (lf 5033517067) (lf 102266795671606) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 63227757764691) (lf 1711436585126035516)) (node (node (lf 12013723795) (lf 128657893703776) (lf 12013723795) (lf 12013723795)) (lf 8929061901273753084066) (lf 1794139) (lf 3506487)) (node (lf 120409073885339) (lf 12685107379) (lf 6912794663) (lf 3424627)) (node (lf 123705863905425) (lf 12027736542807803314182) (lf 132507057856721) (lf 128653330300956))) (node (node (node (lf 94567664820362) (lf 119859250413626) (lf 94567664820362) (lf 94567664820362)) (lf 97318524510351) (lf 133605092909203) (lf 3285391)) (node (node (lf 30238650343447) (lf 131957099724906) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 53332555816989) (lf 3227973)) (node (lf 103914386137229) (lf 68723839311901) (lf 108807751488355205487820872) (lf 3391869)) (node (lf 1417379) (lf 12101532530700077023240) (lf 134706483716275) (lf 126454441230366)))) (node (node (node (node (lf 2617368583) (lf 15033172003) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 6241787981) (lf 139104933028083)) (node (node (lf 44531361898505) (lf 14362001475) (lf 44531361898505) (lf 44531361898505)) (lf 106114751783057) (lf 1761367) (lf 3490077)) (node (lf 7896026205551422750854) (lf 35737953558581) (lf 1135030266232520916) (lf 3440987)) (node (lf 18144022470673) (lf 1532079) (lf 130307900334251) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 12886327360) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 15101206729) (lf 206716307144760)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 16711868569) (lf 3424553)) (node (lf 32437673615371) (lf 106115288604825) (lf 133056343859362) (lf 3178857)) (node (lf 53330676293657) (lf 869298094524989600) (lf 138554573168812) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 119858981978166) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 63228026183699) (lf 139104127525053)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 1558296054712582170) (lf 3440955)) (node (lf 120407194820747) (lf 12550758555) (lf 127008828350631) (lf 3309941)) (node (lf 8265006124671624773776) (lf 127008023060679) (lf 132506990739664) (lf 138548935098396))) (node (node (node (lf 1215980696489771014) (lf 128655343566906) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 11745452199) (lf 1089990970819895442) (lf 3449251)) (node (node (lf 47830836371475) (lf 133057014022256) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 68725987057749) (lf 3162439)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 132506789404841) (lf 3539325)) (node (lf 1482925) (lf 13490512009) (lf 134156727894194) (lf 136350046027806))))) (node (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 10847144904496058220550) (lf 1663051) (lf 2007157)) (node (node (lf 9731956871) (lf 12885450816) (lf 9731956871) (lf 9731956871)) (lf 35737416605713) (lf 7852499029) (lf 3211535)) (node (node (lf 87421443301523) (lf 138555109113976) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501828646) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 1288047087694594070) (lf 139101174472877) (lf 132506789159081) (lf 11678122000))) (node (node (node (lf 10134610055) (lf 15704809578) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 13624729743) (lf 134706483601589)) (node (node (lf 114908697059469) (lf 16107044931) (lf 114908697059469) (lf 114908697059469)) (lf 132503030833297) (lf 1540278906820018198) (lf 3490079)) (node (lf 101715094446217) (lf 66524279136297) (lf 193520556802128) (lf 3318163)) (node (lf 53328528793625) (lf 864793395251757214) (lf 129758144315562) (lf 100065759117336))) (node (node (node (lf 1006739467) (lf 1425509) (lf 1006739467) (lf 1006739467)) (lf 129205167055019) (lf 16174948497) (lf 136905574121656)) (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 15101141145) (lf 3162419)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 958565) (lf 3342701)) (node (lf 88521223381137) (lf 598083) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 131953610063926) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 133605092925651) (lf 1139544861982818492)) (node (node (lf 117108257235091) (lf 16643981413) (lf 117108257235091) (lf 117108257235091)) (lf 4094074901) (lf 120960977617050) (lf 3408193)) (node (lf 1286173) (lf 68723839311931) (lf 127008761233574) (lf 3424633)) (node (lf 811043) (lf 1035945575462789254) (lf 1990771) (lf 102265185058846)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 14698504331) (lf 68727329415253)) (node (node (lf 11745222795) (lf 12885729344) (lf 11745222795) (lf 11745222795)) (lf 62126769446929) (lf 14832804051) (lf 3277077)) (node (lf 118209782161559) (lf 12416639155) (lf 123709890977949) (lf 3359063)) (node (lf 10805829787) (lf 7084401006900703232156) (lf 7315742819) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 16241680498) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 13557612686) (lf 1135043461982863540)) (node (node (lf 114910844559501) (lf 119861129461846) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 15101255893) (lf 3227941)) (node (lf 32437673631771) (lf 66524816023593) (lf 1585320401323032608) (lf 3490145)) (node (lf 18143888220177) (lf 1441187618913452080) (lf 110016382146554406048989228) (lf 117657945423896))) (node (node (node (lf 5033287691) (lf 16241770610) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 132506252353681) (lf 1711436585663037532)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 1008923978503880856) (lf 3359031)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 7047274535) (lf 3285391)) (node (lf 123705863938193) (lf 1745097) (lf 7584161873) (lf 119857237147676))) (node (node (node (lf 42333143965709) (lf 105565599039546) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488486540) (lf 133604958691475) (lf 3195139)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 53332555817045) (lf 3547567)) (node (lf 103914654638235) (lf 68723570860061) (lf 66527500754985) (lf 3187075)) (node (lf 1859747) (lf 7047094345) (lf 1666395641519685682) (lf 119857371365406)))) (node (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 5436448843) (lf 112434528969722038816768052)) (node (node (lf 6420178585566483398790) (lf 133053792796736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849709) (lf 1745045) (lf 3522841)) (node (lf 118209782210711) (lf 12282290327) (lf 139103322218709) (lf 3539287)) (node (lf 720663361889681550) (lf 1581231) (lf 7181459499) (lf 126453501706256))) (node (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (lf 15637881001) (lf 62128917192777) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 128657222615126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284441139) (lf 15101255833) (lf 3162407)) (node (lf 50031738724379) (lf 106115288703129) (lf 106993846205060452603936802) (lf 3195235)) (node (lf 53330676293661) (lf 12953559225) (lf 139104396091565) (lf 128653061865496))) (node (node (node (lf 9597722763) (lf 105565330604086) (lf 9597722763) (lf 9597722763)) (lf 4094042157) (lf 63228026200147) (lf 139104664527069)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 8929061900174174208146) (lf 51133398278171) (lf 3522871)) (node (lf 102815008776339) (lf 12685107355) (lf 128108608643271) (lf 3506547)) (node (lf 123708011454617) (lf 14430052551) (lf 132507057856689) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 133605361344659) (lf 3293443)) (node (node (lf 47830836387863) (lf 133056611369066) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 68725718605909) (lf 3260741)) (node (lf 121508719730829) (lf 106115557187741) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 1482915) (lf 14027399367) (lf 134706483585203) (lf 128653464518686)))) (node (node (node (node (lf 4764852231) (lf 15033720928) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 7315529805) (lf 136905641320661)) (node (node (lf 44533509398543) (lf 14630469699) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607919) (lf 47834326425623) (lf 3522845)) (node (lf 1253401) (lf 66524279136309) (lf 1008927827197329564) (lf 3490139)) (node (lf 35736342749213) (lf 1532063) (lf 130307900137643) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 1425475) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 16174948553) (lf 206716307046456)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 16711950549) (lf 3244331)) (node (lf 50029859659787) (lf 136902151184553) (lf 133056612294818) (lf 3211625)) (node (lf 53330676293649) (lf 581699) (lf 925803) (lf 138548666662936))) (node (node (node (lf 10403045515) (lf 123157516910646) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 102157552558725185994768402) (lf 139104597410012)) (node (node (lf 7748434236364146507923) (lf 15435874405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 1558295504352788506) (lf 3506491)) (node (lf 120409073868947) (lf 1548349) (lf 127558852821190) (lf 3342709)) (node (lf 8265006124671624741008) (lf 15503909063) (lf 132506990739632) (lf 10603487262))) (node (node (node (lf 87420906365067) (lf 131953878499386) (lf 87420906365067) (lf 87420906365067)) (lf 11745452175) (lf 1744981) (lf 3514795)) (node (node (lf 30238650327047) (lf 136355548954736) (lf 30238650327047) (lf 30238650327047)) (lf 31339772796951) (lf 53332555767837) (lf 3211591)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 136904835915977) (lf 3383707)) (node (lf 98967590600866) (lf 1712329) (lf 134156727763122) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c484c28f1079 0x24361ff83d09217 0x243e21783f70855 0x244642485c11099) (w 0x1b94489c77f0d41 0x1b9248bc187122b 0x5040c349198efe 0x1bb634086ec9237)) (q (w 0x19fc375491d876a 0x1d9a48fc6a7076a 0x248e37489218ed2 0x249e1da89258c76) (w 0x134a494c14110ed 0x14e42af492b87fe 0x24be25d83d0925b 0x1cb2498c9130ec5))) (q (q (w 0x1d9e3b389338ed2 0x24de31e89358a5a 0x21ea49cc1ad0a59 0x1ca249dc8c50282) (w 0x1dfc3b1493d9226 0x25063bf8728927f 0x1ca436cc77f0db1 0x1be439386b29287)) (q (w 0x1b3a4a2c3cd03e6 0x1034271493f927e 0x2526117858a928f 0xf424a5c90d0859) (w 0x1a04354494d8882 0x232427a87d68d53 0x25461e9842e929f 0x6b44a9c1031235)))) (q (q (q (w 0x255e1b287d692ab 0x12824acc3d30859 0x91c3f3495b87a6 0x6ec29642478fc6) (w 0x170c476495d8876 0x5040c4495f8b7e 0x1e524b1c1ad12c3 0x1e5a4b2c1ad0352)) (q (w 0x424b3c79107be 0x10b24b4c1ed05a2 0x1dbc363496b888a 0x7cc16186ab0d8f) (w 0x25be192830692db 0x25c61fd855b0b11 0x19424b9c367075d 0x62a4bac61506d2))) (q (q (w 0xb4a4bbc1a701ea 0x1b64372497985d2 0xec44bec34d12f7 0x226a4bfc1ad06ce) (w 0x2606445888d0a1a 0x17fa4c1c5b10bb9 0x16c42d149858c3a 0xecc48a818a930f)) (q (w 0x1dd43bb872a9313 0xe641cb87e29317 0x263e0e587f0931b 0x20e24c8c8170021) (w 0x1a0c3b94993812a 0x265e398872e932b 0x266e29589998dd6 0x14aa33ec67d0da5))))) (q (q (q (q (w 0x1ddc37346d3927a 0x267e1d9899d8eea 0x26860a781530021 0x1ca44d1c77f0e31) (w 0x269e33f86de934b 0x1a8c36dc7770db5 0x269e4d3871e9353 0x26ae40589a110e9)) (q (w 0x54440dc81b0021 0x26ae4d58155029a 0x23724d6c9a30ee5 0x20dc00849af8a2a) (w 0x203e4078010906f 0x4240fc81f0021 0x10f41e8480b9016 0x26ce1ef84289363))) (q (q (w 0x26d626384c107a1 0x24ba4dbc51707a1 0x1dfc367492f8966 0x26ee491863c9373) (w 0xd3a4dec9b90dc9 0x19fc36a49bf856a 0x270e353830b1383 0x1a944e2c7690e25)) (q (w 0x1c3a4e4c4a5138f 0x27363b189cb8efe 0x4724e7c67d0d49 0x201c00849d181a6) (w 0x216c19288bc900f 0x272c39449d39112 0x1dd63bb877493ab 0x1c3a33fc67f0d4d)))) (q (q (q (w 0xc9446d46a79232 0x1b2248cc85f111a 0x19d635882c50cea 0xf32358c81703fd) (w 0x19ec35a48178de2 0x1c3c252467b83e6 0x1c3e06b84e68d6b 0x20f24ebc9990765)) (q (w 0x1b6c36849d9812a 0x17f24edc30d069e 0x14e42d249dd8c3a 0x278622489b693bf) (w 0x1c444f1c7770e35 0x10b24f3c4db13cb 0x110c48049e987ae 0x22e42bc88b493d7))) (q (q (w 0x27be2be856493db 0x18c04b49f18412 0x62a04bc42d0852 0x27ce3f188411392) (w 0x1fda4fac40f09c5 0x23124fbc7f90b7e 0xd943ee49f988b2 0xd943e949fb86ce)) (q (w 0xd9444049fd90f6 0xdd442949ff8fb2 0x247c0c54a018f86 0x281640180109407) (w 0x178a10ac1e90429 0x1622503c22b045e 0x28262f085df0802 0x282e2e185c111e9)))))) (q (q (q (q (q (w 0x21ec3fa812f0fa5 0xffc20185e2941b 0x10b41ff8450941f 0x21342df884a9423) (w 0x237427d88c09427 0x9ac2d34a158fa2 0xf3c228425f84be 0x28661f1842c942f)) (q (w 0xd0e1a281fb0685 0x1b741a2c7690ea9 0x286e3bf87508eab 0x16ac2ef4a1d8dca) (w 0x28864ce83b0943f 0x1d42511c46507a1 0xf842174995932a 0x14be3b3852e944b))) (q (q (w 0x10b2513c7630c7d 0x1dd43b24a298862 0x28b64bd834e9457 0x1aac517c76f0cd5) (w 0x18ea518c1f30006 0x182c31e4a338ad2 0x28de30487fc946b 0x18f23a9c7770ea5)) (q (w 0xa142f04a398ec6 0x1a0c3a885ec9477 0x28fe2028040947b 0xa51bca370ffd) (w 0xf9a335c66d0cd6 0xbc216466d87ee 0x290630485ee805f 0x290e185893f0c7d)))) (q (q (q (w 0x19b6217866d0855 0x291619183250f79 0x20f2523c97b06a1 0x2152524c839064a) (w 0x10fc1e84a4b8646 0x1a0634086e0949b 0x14bc370c3290c79 0x14f60f7853c8a5f)) (q (w 0x16a2527c6d90ee5 0x10ba528c06500ce 0x18c2d44a53881a 0xc941da4a5580c2) (w 0x289e2b58a2694af 0x17b252cc5b10b49 0x181c32f4a5b8c0e 0x181c1af866294bb))) (q (q (w 0x29862d8865e94bf 0x17c2531c3250fd1 0x14441e84a65857a 0x18c2534c4e314cf) (w 0x26f41844a6b892a 0x13b4303866294db 0x29c60af84e694df 0x29ce33282f70cbd)) (q (w 0x138a53ac2bd069d 0x124423d4a7788d6 0x29ee2ec85b894f3 0x158a53ec57b0bb9) (w 0x16ac2ee4a7f8402 0x2a0e14285e29503 0x1c22542c4990cc9 0x181c31e47098ede))))) (q (q (q (q (w 0x2a2628589b0950f 0x24604880951409 0x198a545c40d09d5 0xfec11c4a8d8c52) (w 0x804185423987fa 0x2a3e194889887fb 0x10b2548c3a51079 0x12bc1e84a9387b2)) (q (w 0xf4254ac4ad07ae 0x11c42754a97891a 0x2a6e1ef842e9533 0xf4254ec05f0855) (w 0xdbc3e44a9f87ae 0xb401884ac9543 0x2a8e24983d0805b 0x2542154aa587fe))) (q (q (w 0x2aa61eb8428954f 0x1622555ca910fd1 0x2ab62ee85e1046a 0xf42557c49507a1) (w 0xf42558c495080a 0x12b2559c4af096a 0x7042994ab587c2 0xf4424984e6956f)) (q (w 0x2aee26283d09573 0x1fa255ec3f907a1 0x1d442f549d993b2 0x123c1e847518d06) (w 0x142e28583d0957f 0x10a2560c1591409 0x1dcc32a4ac38886 0x28bc37846838d06)))) (q (q (q (w 0x28c2378c3cd0006 0x18d2517c2b70576 0xf4232dc65b05ee 0xffc2994ac58892) (w 0x2b2624a865e958f 0x2b2e41c83230f49 0x14b24ebc9d70a51 0x19c2174acd8876)) (q (w 0x17ea567c08d032e 0x10342144ad18932 0x2b56286866295a7 0xed256bc3f90959) (w 0x21445248309137a 0x214a56cc839107a 0x19d40f94adb8cc6 0x2b764e384a28ceb))) (q (q (w 0x17ec135859b0b71 0x14a256fc6630cbe 0x2b8e0c38ae1927a 0x138c572c12d09da) (w 0x61a573c4711532 0x1ddc3514ae981ee 0x2bb64d4818895d7 0x2bbe1b381a9069e)) (q (w 0x2bc620083f70ac9 0xd42579c5390bf5 0x9ac32f4af59352 0xc244e7818a95ef) (w 0x2bee1ba83b095f3 0x1c6257ec9bb0761 0x216a341c4d90d06 0x15e42f14aff88b2))))))) (q (q (q (q (q (q (w 0x12944ea852c9603 0x1c6e575871a9607 0x2bae0a084dd1236 0x2c1614285690bc5) (w 0x2c1e19883b50c7e 0x16ea55dc4bf1575 0x2c262f185dd04ce 0x624585c93d0a59)) (q (w 0x2c3e0978186961b 0x2c4657480f71391 0x2c4e3c0819d0f41 0x137258ac3df0959) (w 0xa404b4b1789e6 0x19c54e4097885a 0x2c664d28528953b 0x1cc43ab4b1b89b6))) (q (q (w 0x1c1a58ec71f0bd6 0xc20586790dc6 0x2c8615a85fe963f 0xc244e0c9c10e29) (w 0x2c964e783089647 0x16c44294b27830e 0x1c4c49985289653 0x1b542aa830c8e27)) (q (w 0x24ce081872f0e62 0x2cae25189c70315 0x61a596cb0b030d 0x2cbe08189c99392) (w 0xb0c1b6824106a5 0x1b7c3bd89750caa 0x13cc294872f0e62 0x1b2c48885b110a6)))) (q (q (q (w 0xc33b87270d82 0x200441f810101fa 0x25d60a085ab0b1a 0x2442598c1a10f85) (w 0x2cce2798b299652 0x1a843bf87290a52 0x1a863f1883b1236 0x214c59ac37f0f85)) (q (w 0x1ad259bc4f309ea 0x1ad639489330efe 0x13b42798b3715b5 0x40c35a85289267) (w 0x1bee37d83cc8d6b 0x2b6e3f181a70d41 0x1c342308b331635 0x3c400186790dc6))) (q (q (w 0x1e9456d81a701e6 0x11fc400883f0966 0x20ec3f18141093a 0x2a52079c0450746) (w 0x3cc4224461862a 0xb3c166801108c2 0x179c40184950bfe 0x11864a086ce81e7)) (q (w 0x69c367c3090a52 0x267432a494181ea 0xd9c0de83b1152b 0x2ce64c6883c9667) (w 0x1f8c1cf883b1666 0x16c442984f31282 0xca415a85ab1222 0x17fc41c84b30f4a))))) (q (q (q (q (w 0x6b43674941892a 0xe4c41c883d1492 0x12c44a088508d9f 0x2112079c84301e6) (w 0x1ad2079c0f31566 0x1f8c56d81a71266 0x20f24a0c0f91092 0xe64279831b1666)) (q (w 0x16c42ea88530c8e 0xe7c044883b08a2 0x16ac26187a51282 0x210429282b50c3e) (w 0xc3c32349419072 0x4404084510baa 0x12fc4228941059e 0x10bc401861f0bfe))) (q (q (w 0x193a4a0c3e70852 0x214c27985271316 0x1ad256dc6070c46 0xd9c41d4b338356) (w 0xe7c59ec83d1677 0x2ccc59fc7e3131a 0x1cbc398877b0caa 0x214c3c384f30a4e)) (q (w 0x16ac48885b1088e 0x20e415a84311092 0x25d43504b419082 0x2043f187870356) (w 0x4441d8045011a 0x2d0417e82cf059a 0x21042f388030bfe 0x16ac2188adb10a2)))) (q (q (q (w 0x25041f38429085e 0x2506194863e8d43 0x1a844228ac31221 0x3ce42180f307ce) (w 0x1c52350c4c30f49 0x293c32a47158e62 0x58441d836f069e 0x4b415a80d90022)) (q (w 0x17fc40189a10f86 0x13b4288849910a6 0x16ac07984eb09c6 0x200e1cf87e281e7) (w 0x166c4bac4950bf5 0x2bea079c0f31343 0x1b5a5a0c7330dda 0x10c421446d78dde))) (q (q (w 0x10a25a2c3d31687 0x10ba5a3c42b0056 0x2d2655a83e1004e 0x2cf61cd83951679) (w 0x195459f8b331072 0x1cbc15a87310ef6 0x13cc56d85270bfe 0x21143c38b491082)) (q (w 0x2d1c2188443088e 0x3cc42485ab1222 0x3ce4d08b291086 0x3cc56dc49309c5) (w 0x110c5a340f39342 0x3cc29c89749343 0x1e1c04487e281e7 0x10a45a383e69653)))))) (q (q (q (q (q (w 0x2d2e1ca883c9667 0x14aa079c0f307a1 0x6b426d8b4d934a 0x20ec3f1883d0282) (w 0x2d3e1cd83a3072a 0x3ca5a8c1ad0fc5 0x6ac3f140f3952e 0x40c0c34b538f0e)) (q (w 0x1be4393875c96ab 0x128a5abc3cd0c32 0xf425acc72d138a 0x1bd41e64b5b88d6) (w 0x2d761f185668deb 0x25262af89490acd 0x1e925afc0290859 0x20e4524832903ae))) (q (q (w 0xd4c0a08b3e96c3 0x187432f4b63869a 0x6ac0df8b3896cb 0xd4a5b4c78716cf) (w 0x1e925b5c83b0282 0x50426e4b6d81ee 0x12944ea852696df 0x1be637c83cc96e3)) (q (w 0x17ec30282ef0c69 0x2dd63b3863896e7 0x2ce25bbca490761 0x2ca25bcc1a7037a) (w 0xec2594c1ad037e 0xe8c41e8a49037e 0x4c459a883a96f7 0xe6c41c4b358282)))) (q (q (q (w 0x50435a8b7d9076 0x2dfe1d9883c8d6b 0x2c5c35a898d167e 0x1cc43bf86eb0e32) (w 0x13cc294872f0e52 0x20f415787869703 0x1a825c1c1ad0356 0x2e0c4c6883d037a)) (q (w 0x2ccc14284071702 0x210448882b50bc2 0x20ea350c0f31092 0xad411d835916c6) (w 0xec42618aca96c7 0x263459f83a3107a 0x2c5c27986b50fc6 0x1c645b185a7080e))) (q (q (w 0x1cc43bf86eb0dbe 0x2d9c295872f0e52 0x1a8421884470f0e 0x21244208911056a) (w 0x1c7a350c4f301e6 0x124c5b2471f8e62 0x2e0435088529703 0x12c455d884501e6)) (q (w 0x1a861e8861f0bfe 0x20ea5c0c16109d5 0x103456d4b859006 0x1a861e886a11086) (w 0x210a56dc1030611 0xd645b54b87928e 0x20ea1acc2b50476 0x50407783150d9e))))) (q (q (q (q (w 0x101c2108b17095a 0x13cc15a83590b4e 0x1b3e5bb883c86b3 0x1f8c4c68b3f0746) (w 0x1bac36f871906b2 0x1ca455687310efe 0x13cc29489110e5e 0x1e945bc8b8710a2)) (q (w 0x1a84257892f108a 0x124c32f88530bfe 0xd660798aaf07a2 0x2dea35ac1ab0d69) (w 0x1ad43f1898d167e 0x2d8c2d38407162e 0x1dfc37586df0e32 0x1e1c39787290e62))) (q (q (w 0x2ab421884470a4e 0x212407984f31222 0x1ad642082b510a2 0x211448884431559) (w 0x17fc4a388430d6a 0x124c32f885306b2 0xf443508aaf01e6 0x4c409b8b8486b3)) (q (w 0x1ad6288865e8d43 0x5042948943069d 0x14a2397c1ad0e33 0x248c1d8477f9682) (w 0x145c32f49438c7e 0x214a5b1c6231683 0x13b42798b6b8cbe 0x2dee081883896ef)))) (q (q (q (w 0x177a5c2c4930a65 0x18fc1428b878ad2 0x20f452481bf076a 0x2e2e577883c9713) (w 0xd6429c897507a1 0x2e362b4863886b3 0x17725c7ca4f0ca5 0x66c5744b918af2)) (q (w 0x1a8635087c29727 0xb5a29dc1ef0a75 0x7a410942d783da 0x14fe0f7853e8427) (w 0x932125c1eb0495 0x7a410b424d83d6 0xb660f682d8842f 0xb4a16ac1ed05a9))) (q (q (w 0x7b44bc42d383da 0x246046809092f3 0x90232dc4990cb5 0x150c2ba424183c6) (w 0x15de2a185768aeb 0x102a30cc5470c31 0x151c30d440b8782 0x185e2a386168c37)) (q (w 0xb0a162c1e50589 0x79416042c383ca 0x16be2a285ae8583 0x117a231c3c308c5) (w 0x784103445f8786 0xf561df83d4840f 0x25b229bc1e70a6d 0xf0458f496d83ca)))))))) (q (q (q (q (q (q (q (w 0x19de33b8002963f 0xa33cc6790005 0x19c4001466f8cde 0xe33980028ce3) (w 0x7ca339c6ab03e5 0x1abc0f946ab8d5a 0x7ce35981f28d5b 0xf32114c6bd0451)) (q (w 0x1bdc1e646af8de6 0xfd638183f4879b 0x1712359c74d0b89 0x1d242e246bd8e96) (w 0x1a6e3bb869a8b8b 0x8a2349c7690d25 0x1da41fa42298ed2 0x1a56398869487eb))) (q (q (w 0x1a2a34ec7310d39 0x1bbc34b468b8dde 0x1a7e377869e8d2f 0x1bf2377c76f0e69) (w 0x1dbc35b46f38ede 0x17163b785c48d6f 0x19ba37bc7710e6d 0x1dc4355466f8ee2)) (q (w 0x1abe3b886ae8d57 0x1ab2338c7610ce1 0x1d8437a46ad8ec2 0x1bf63a787048deb) (w 0xf32001c74f0005 0x1c9c38543cd8e9e 0x19de39386768e07 0x1a1237cc7270df1)))) (q (q (q (w 0x1b8c36146858dc6 0x1b3637186cc8d87 0x4233cc6e30cf1 0x7dc00841e983d2) (w 0x7be0f7801083ef 0x420f5c1eb0021 0x7d400841ed83da 0x1b8e409801083eb)) (q (w 0x42382c7e10021 0x20bc008470b9046 0x1cc641580108e4f 0x4239ac8330021) (w 0x240ff4011904e 0x3600681fe8013 0x14da007c00f03fd 0x25c20ffc541078a))) (q (q (w 0x69c5884537845e 0x1d2654b83588e6f 0xd3a3a5c3d30851 0x16242f1474d8db6) (w 0x1d3e2dd826703f2 0x7b23b0c53b0bf5 0x2ba23b4c00d0012 0x7043d287e30282)) (q (w 0xec23b7c1990396 0x170c425477186ca 0x1f8642487490eef 0x17f2409c33115f5) (w 0x18e2411c47901ba 0x20ae3bc88279242 0x2512417c3310769 0xeca2b6c56d0ade))))) (q (q (q (q (w 0xe8c3f1456f8dda 0x1f8c1d188389067 0x3dc4b8c0f9128b 0x170c4244b118946) (w 0x1b2a5cbc84b172b 0xd9c1a74b998cee 0x18f44e684a29737 0x2e7e097834e973b)) (q (w 0x1d343514ba186ca 0x2e8e36b83088e9b 0x2b425d2c13116a9 0x12443024ad1891e) (w 0x279426f4ba78bfa 0x2eae1ca88389753 0x10525d6c1890fc5 0x10b42148baf80c6))) (q (q (w 0x2ece58485571763 0x13543248a130886 0xec448a876e976b 0xee441e838f0662) (w 0x16e422185330332 0xd5413582eb1076 0x214c5a0866306be 0x21043d28851176a)) (q (w 0x124c25784c11576 0x1f842ff874907a2 0x1e1c0e88b8a8773 0x1dc04387e302c6) (w 0x110c299842d031e 0x63e41d812d1426 0x14cc1d1816f02c5 0x2b7c175844305a6)))) (q (q (q (w 0xf8c0c788530cc6 0x27d41ad80d903da 0xee442184e309ce 0xf4424985ff056a) (w 0xf4424a87e10e92 0x16e20b7c3d112ea 0x2d040c7c66304d6 0xf44246816e86b7)) (q (w 0x40407e867882df 0xdcc33d43b98316 0x1f861f18a048edf 0x25d61b383310761) (w 0x2cea56fca950765 0x114c4ad4b3b8736 0xed4491863e9683 0x177414285691717))) (q (q (w 0x245024bb58bc2 0x17fa5dbc00d001e 0x2eee15a8bb988a6 0x2ef62b482010ac9) (w 0x2ba2492c9250761 0x7443d287c30262 0x2c225dfc19903ae 0xa1456f4bc18af2)) (q (w 0x15e42ee85e30b56 0x26341ca8b7a95bf 0x2f0e22984a296f7 0x46608981191409) (w 0x1f0c1b381551075 0x1e9257dcafb0762 0x193a5e2c7e315d2 0x1bb41d84bc78b56)))))) (q (q (q (q (q (w 0x2e7607c8b9c9793 0x2ba45e5c71b09b5 0x75c3f187a50262 0x10b25e6c199038a) (w 0x2f3e031800507ce 0x3dc25186a70769 0x20f43d287e30662 0x7440e581c11216)) (q (w 0x2522353c199039e 0x126c0be495b92b6 0x2cd409886630f86 0xaf45934bd1825a) (w 0xdd44cf865297a7 0x1f8a4cfc60909f6 0xdfc3314bd5830e 0x16a413085bc97af))) (q (q (w 0x1e925edc5a317b3 0x1df40ea86ed1026 0xdd44cf86531216 0x664304883d09f6) (w 0x2efc07b8adc9027 0x1e940e287e308b2 0x3e425141d783ae 0x2efe01481e8933f)) (q (w 0xca4591c2bd1645 0x2dec41c883b0946 0xed25eec3950726 0x11143c3890b0372) (w 0x182431e876d0dda 0x2c425efc83d0662 0xebc588c6e51396 0x198c1af84451216)))) (q (q (q (w 0x20f41988bdf10a6 0x2134551853317ba 0x116426087a5092a 0x213c1e884af1082) (w 0x2e725eec85102de 0x2c441d84b9d8652 0x214c198866306be 0x6640eb8813107a)) (q (w 0x213422c86a70f86 0x125442087a517ba 0x2a8c1e884af0982 0x1a9e0b7884f10a2) (w 0x3dc409c1a31655 0x2f7653088529623 0x2e7457e8b3b1071 0x14ca59dc3310c12))) (q (q (w 0x1a9c5efcaa30886 0xec452f863c97c3 0x1c5c4e586ed0ec6 0x1aac39f857697c7) (w 0x12842a885ea97cb 0x1f8c046841497cf 0xf4c07b8ac3085a 0x2f8c2d884a10946)) (q (w 0xcc45da8b3b10a6 0x1e9422c81d7107a 0x12bc26085311082 0x13543538be10332) (w 0x213c4288aa307a2 0x1dc4ac408d82de 0x284a353c4a503af 0x2d1c5024959928e))))) (q (q (q (q (w 0x18f2270c4e1153a 0x2d8459dc3090bd2 0x40c5be4b619072 0x2fa60d18ae897c3) (w 0x24841ca8b610945 0x2ba4352867d138a 0x6640e287e301ee 0x24843728b0696c3)) (q (w 0x28125f5c6a51226 0x5640488bed9432 0x21245f58ae90fc6 0x6645b0883d0b86) (w 0x110c4a385331096 0x1e94096806712b2 0x130442084e309ce 0x23442184af091a))) (q (q (w 0x213c4288aa307a2 0x106c58f408d82de 0x2fbe1c4817c96c3 0x21020aec15d1581) (w 0x1c041ea4ac188b2 0x63e0c7865e97e3 0x4b42734bf38c52 0x2fde09684e897eb)) (q (w 0x2345fcc4bf07a1 0x2f6e2068bda811b 0x136a5fdc12d16a9 0x2daa5fec13109f6) (w 0x1e925b5c6070c12 0x72c41e890b105e 0x1992485c19903a2 0xbdc3184bff85ee)))) (q (q (q (w 0x242e0e7890a9803 0x1992601c3450e39 0x275a600c65f1802 0x2cdc3324c05836e) (w 0x89c2bb4c0789da 0x20ec15e8838844f 0x292431f45778746 0x302e1d8883c9813)) (q (w 0x1994606c51b07a1 0x6b43e1883d0712 0x114c26c4c0f8342 0x304e20384d89823) (w 0xd6429c84530b46 0x2b262498ac8982b 0x2de42944c1787a2 0x306e5648c009833))) (q (q (w 0x16ba60ec1bd0761 0x976327865304ba 0x157a3a1c7430b5d 0x2a0260fc3dd0af6) (w 0x308631c864f0ad2 0x157a611c45309b5 0x14e460f43dd87ba 0xfec1fb85dc984b)) (q (w 0x178420085de984f 0x30ae61280f29853 0xf42616c2af0bc5 0x30c61ac8c2f88ce) (w 0x168a619c53916e5 0xb9430c4c358a72 0x119c2fd4c378c7e 0x30ee10585649873))))))) (q (q (q (q (q (q (w 0x18e261cc6231871 0x18942fe4c37986e 0x30cc5a0892c987b 0x2d061e7857b1612) (w 0x128425280c908c5 0x6840db8b38987f 0xf4423583589883 0x18e4113863c9887)) (q (w 0x2eae5d5883c844f 0x1cfe357873f044d 0x141a622c14f1409 0x157a283c6f50e46) (w 0x1e9237ac5eb0a6a 0x2812391cb79125e 0x138c274847302a6 0x9741e48226988f))) (q (q (w 0x20ce4198a48844f 0x15a42f18c2d1706 0x148a624c6390c7a 0x1772625ca9902a6) (w 0x262c2944c4d8cae 0x26642944c4f8ca6 0xd62629c3b118a3 0x97262acc33079e)) (q (w 0x312a3a2c6f90e8a 0x11c41ac8413079e 0x315e35d82069897 0x2f6629c8bd91869) (w 0x42c0a58083032d 0x6fc3d287c30f0e 0x1f8c0cc8b79036e 0x1582041c98d107a)))) (q (q (q (w 0x14a2085c56707f6 0xd946024b5996b2 0x31663698186980b 0x316e1ff84031305) (w 0x20f262ec2b50611 0xca41844c5f8726 0xad41668c619072 0x13a406d847a98c7)) (q (w 0x1f8c0cf83b298cb 0x319e1ca83a3107a 0x2512634cac50a65 0x26fa4a2c2bd0282) (w 0x31ae27385ff025a 0x24b2636c55f1091 0x3dc2524c6f87f2 0x31542038c1098e3))) (q (q (w 0xcc45d54c1197b2 0x2c22639c3291757 0x114c2f74c758af6 0x1dd44908c2098ef) (w 0x31e60ff85ea9843 0x2db62638b6d0945 0xf4263dc5b11769 0x265c2954c7d8986)) (q (w 0x32062658c7c98ff 0x32165bc8c838f4a 0xecc32a8285143d 0x1ccc39586ed0eea) (w 0x287e56f84310a56 0x902289c51307a1 0x287a35fc6ad0d7e 0xd941a74a1f8af2))))) (q (q (q (q (w 0x321e2dd85de95bf 0xc410981f90456 0x15e42af85610746 0x262e4c586549913) (w 0xc41094c8b8a56 0x157c1d18a07191b 0x15da647c5790ac2 0x32342af4577873e)) (q (w 0x4445024c8d8ac2 0x324e25883d09923 0x324a64ac31b0c8d 0x1941254c978972) (w 0x326e2bf855e9933 0x32621eec57f07b9 0x4bc1a8435d86ba 0x319663284e29933))) (q (q (w 0x97e2da825f0cc9 0x13a412f835d0b51 0xd761b383b084bf 0x53c2734c9d907a) (w 0x32861b383b2993f 0x328e31583330c8d 0xdee315837b0cc5 0x199235cc6b9040d)) (q (w 0x329e2da8ca5871a 0x2eda654c5691305 0xf3c0464cab8c56 0x32be29e85a2995b) (w 0x2eda658cac51305 0x2f52659c38b071a 0x275a5eac0ef022e 0x32cc3314cb586ce)))) (q (q (q (w 0x32de27684f50f86 0x13b427a8ca70f85 0x32ee1b186729973 0x178265eccb30cd1) (w 0x14a42938b830862 0x288651086529707 0x2d9265fc4770c09 0x1792660c0f314ce)) (q (w 0xd9c50f4cc3854e 0x331e1ff8c74998b 0x2fda664c0f5030d 0x10c45404ccb89da) (w 0x1ca43b985270c9e 0x6b44014a8189e6 0x33362db86609007 0xf72411c8230bf5))) (q (q (w 0x101c3a543dd8a72 0x272c4d184a109b2 0x2de463e87a48e97 0x1d2c3948529199f) (w 0x210422c840319a3 0x3e41a582c099a7 0x18442a887a50be2 0x193c32a83d50986)) (q (w 0x106c38086cb07a2 0x2c7c33c86770792 0x136c01180c500a6 0x1dd425084a309b2) (w 0x1cac4e589a31436 0x10c4308c5270e52 0x325c420845919a6 0x100c4278801107e)))))) (q (q (q (q (q (w 0x155c5ed4cd38b1a 0x103459984290af2 0x251c2468c6499ab 0x325c66a8cd7954a) (w 0x214c6698843081a 0x15e44244cd38806 0x335642585c31426 0x14a2669c84519a6)) (q (w 0x1d2c3948c85990a 0x184266dc45919b3 0x116466d843107fe 0x200441f8c971082) (w 0x2eb2308c58d109e 0x114c275812d0326 0x1ca435489cb0942 0x336e03b85290e66))) (q (q (w 0x10ac1e983f9199e 0x335c667c8410852 0x1844421840d192e 0x335e1ef855e8c23) (w 0x149c66ec4311611 0x116425089c50e5a 0x5742618bc499bf 0x108427283d1025a)) (q (w 0x12842298b09154a 0x1ccc39486a91396 0xf8c1e98cc70a52 0x33865848a12978b) (w 0x1e92671c8530c22 0xf443c384c30376 0x210c5e28ce3088e 0x335c1e9884119be)))) (q (q (q (w 0x284c4248cc70abe 0x1844425853f0b86 0x214c427884519a6 0x10a41fc8b328c23) (w 0x334e2468946978b 0x1a8266fcaa50cbd 0x268c2c084db1966 0x298433187291222)) (q (w 0x33442188aa50a4e 0x1a86201864119aa 0x12542a48a611221 0x2c7c1e483d107aa) (w 0x170c6364cd18b1a 0x3344425853f18db 0x14c06286790e02 0x136426d83d30046))) (q (q (w 0x272c4d184a10946 0xffc55285270e52 0x11643508cd90862 0x200441f8c971082) (w 0x1a86308884f108a 0x334603b80911759 0x1f8a667c40d199d 0x157c64783d318e2)) (q (w 0x335450985c31092 0x2104667884b0a7e 0x2de429487291396 0x16e42ea8c6c991f) (w 0x9ac425853f0842 0x2b24331894709c6 0x2a942678495091a 0x32043d28c8f07fe))))) (q (q (q (q (w 0x21143508843192e 0xf241ea46118c22 0x31433c8b1f0e02 0x136c01180530793) (w 0x1a8625184a109b2 0x13ac096815d1759 0xf4c03b84a108a6 0x2eb6214842b168e)) (q (w 0x1f8a636c2610495 0x1aac3624c8f9922 0x20450242918522 0xb8c30d46c5810e) (w 0x1ce40ff85eb0be2 0x1d6e1e686f90eb6 0xf22648cb291079 0x14c25084a30046))) (q (q (w 0x1264248894680a7 0xc4618882128793 0x3194271846d0d89 0x2fcc1e844918856) (w 0x333e0c587e297e7 0x13a266ac12d19a1 0x62c6474cd98a26 0x12b4647c0ef004e)) (q (w 0x268c671c4d908a6 0x14a439987290d52 0x1dc49787a516f2 0x26cc21684070822) (w 0x2f440c64ce587be 0x1c5c2498b7b0d52 0x1284266883d0fc6 0xfe403b8b290112)))) (q (q (q (w 0x2114214842b07a6 0xf52673c1991082 0x33a625184a10046 0x101c26c871d138a) (w 0x214c35786ff19ce 0x1e1c31c86090c16 0x10ec21b84330b9e 0x1ca43b185290a4e)) (q (w 0x339442084590e96 0x2144422883f108e 0x10ce2a4884f0c22 0x1aa441d81410319) (w 0x1f8c38b8b7b0726 0x2ca404484a1107a 0x10a421583d300ee 0x18e42e4864e99cf))) (q (q (w 0x65466745c98c12 0x10bc0cac07701de 0x1e94256859b16f2 0x12341ef89490966) (w 0x1a8622c86a0999f 0xf445648ccf1082 0x1dd449085c910a6 0x1cb435489cb1346)) (q (w 0x149c39987290e56 0x2144400883f07fe 0x1524426884f0b1a 0x184442284330862) (w 0x10ce488884d1086 0x2f74113c609044d 0x24842e2873d0e82 0x1cac39684950eea))))))))) (q (q (q (q (q (q (q (q (w 0xffc552852707a2 0x171c2c68ce50862 0x2f7642788430a92 0x1cb2540cb8d1501) (w 0x14a45c6c72b1842 0x24bc3d28b791843 0x2ab2667c84f0c12 0x333c42985b118b6)) (q (w 0x14bc5d54ce590a2 0x2de442986090c7a 0x12543d2892114c2 0x149c1e8892f0e5a) (w 0x339421883ff154a 0x10aa297c84f10a2 0x10442d4806180c2 0x21445ee852e9757))) (q (q (w 0x2a063b18a808a5f 0x2a044e58a1b17cd 0x31e25eec4590c12 0x2a0435e8a1b0dee) (w 0x11642e3860917ba 0x26341d18a4897cf 0x15a45c1863f0fc6 0x1d2c4c187290ec6)) (q (w 0x15246574c798b62 0x2c6c26c8053080e 0x1ca45b389cb1346 0x10c422385270f0e) (w 0x2f9c42985b118f2 0x10cc297884108b2 0x2114400883f1086 0x1634427861110a2)))) (q (q (q (w 0x1ca429a875080a7 0x2564293894908a6 0x26cc21883ff154a 0x213c304891107be) (w 0x251a219c40d10a2 0x14be1ff8aa5152e 0x14f41eb8a6704bd 0x14bc20689b30852)) (q (w 0x334a219c43310a6 0xf64214452f8926 0x26342898b308ea3 0x2ca43c3883d0922) (w 0xf4c1ec8cdb16ce 0x256642084290856 0x1cb43ba89210b91 0x10c4598c5270e56))) (q (q (w 0x2134427891112b2 0x1284362895097cf 0xf4422980db142e 0x1034533894709d2) (w 0x62c0c987e298f3 0x1dc229849f09d6 0xcc41978038893f 0x1c041da80a30d0a)) (q (w 0x2dec1ea883d1212 0x336c24f84a30046 0x10bc3c3807716ce 0x31e41f483d90882) (w 0x1bb4354868b1396 0x10c429387330e52 0x2104426854912b2 0x21442068be710a6))))) (q (q (q (q (w 0x10cc48888450c22 0xe60298611108a 0x26cc297892f1255 0x2da429540a3881a) (w 0x265c6678431088e 0x214c304864f0ef6 0x14f42d185ab0b62 0x184442888450146)) (q (w 0xe4029840d109e 0x214c5338a608147 0x171439e8741044e 0x1cb41e487751242) (w 0x10fc29383d10e56 0x213c2a489590862 0x89e2e3840d0b1a 0x10c45b38c490f0d))) (q (q (w 0x265c49085270a52 0x1824327877b0ef2 0x168c2d585b110a6 0xe405182270a7a) (w 0x21444228053081a 0x62a01cc84f0c22 0x11a43f18b1501de 0x1dc362808907a2)) (q (w 0x18fc2e883b480a7 0x13a42398cd48147 0x1382113c40d128e 0x251c274843381b6) (w 0x33444a84469881a 0x114c09680db0942 0x127e206894709d2 0x26cc270cbaf0859)))) (q (q (q (w 0x1a1601c85c587be 0x18e43048ac910a5 0x248466b85690d17 0x214442285270e5a) (w 0xf442ea8431109e 0x100430883df1292 0xe429f8cd70d0a 0x11940898b148d0b)) (q (w 0xa41e88a050426 0x26cc2168403081e 0xf42380c22f07be 0x1cb42ea89210d16) (w 0x10c420085271292 0x159c2b486850e02 0x214442283df19ae 0xe429f884f0c22))) (q (q (w 0x12841e984e08d0b 0x101c26c871d138a 0x339c5b444e188b2 0x1d2c394852909c2) (w 0xb02270c84308b2 0x1b2c10982fd128a 0x19dc11780290c1a 0x157c21785eb0be2)) (q (w 0x165420480c50ace 0x136c1e98023080e 0x286c25084a309b2 0x149c39489cb1346) (w 0x210c22c84e10862 0x3164258801107e 0x213c29f884112b2 0x2ca45a5821289c3)))))) (q (q (q (q (q (w 0x157c216822f0052 0x39c06f45958ace 0x2c1c0c487a5025a 0x1aa4490883d0fc6) (w 0xc4c1ca83a30dda 0x1ccc396846d062e 0x14a41e88a050426 0x8bc2bd80770052)) (q (w 0x159c2af842d0b2a 0x16ac5c18b3e81cf 0x1d943ba864f0ca6 0x18242b48b8d0c72) (w 0x28c218bc8531612 0x88415c8259008e 0x30141a7816d0762 0x2dec080883d06ca))) (q (q (w 0x1a7c34081870312 0x14a439986ed0d52 0x1f0c41d87e30342 0x4b40a7815f02b2) (w 0x11b418b8a6709ce 0xf6450283d1017e 0x103c50980e707c6 0x200441f884709c2)) (q (w 0x213c29f8841018a 0x2dac533885281cf 0x15a42ea86390c12 0xc5e30486528573) (w 0x299c28988531402 0x138421084e289c3 0x12845bd8453107a 0xae42af83d316e2)))) (q (q (q (w 0x1dd44908a13087e 0x1ca4395872d1396 0x31407384310a4e 0x214442286851082) (w 0x213c01c853f0c22 0x39e3b38528818b 0x2e5a270c6af0dfd 0x2eda01cc039018a)) (q (w 0x147a062c3870706 0xa3433d4611879e 0x20ac32746858512 0x182459885cb0b9e) (w 0x1f8c09681888d17 0x1b2e081818a8d3f 0x1f0c28a83890cc5 0x1dee22c874a8ecf))) (q (q (w 0x1bd625083d30de9 0x17c2415c0c50cc5 0x251622989098b2e 0x25b24a8c0f31829) (w 0x15fc637495985ba 0x210c26c845306b2 0x24445ec8407081a 0x2cc639489a30072)) (q (w 0x10aa401c80318bd 0x11bc1e84b4b880e 0xf645028b7186b2 0x2dc43624b8387c6) (w 0x2e0c496842d0afe 0x20f25b8c5391756 0x2d461ca83a316a2 0x10ec3c38b711221))))) (q (q (q (q (w 0x2cc42938431109a 0x21445098039108a 0x2dc661c83d09663 0x2d921eec53907ba) (w 0x3304079882315a2 0x12841e9892d0afe 0x2bcc22983dd1082 0x272c488861d0a72)) (q (w 0x252a568cc850e52 0xf7c58a84b1032a 0x6843b383a6975f 0x2b445094767830a) (w 0xe442288511662 0x1f8c5bc8ae695a3 0x46408b87a5081e 0x208a087c0ef021e))) (q (q (w 0x2f6208cc64f0c0e 0x210c5098ae7881a 0x312c62285229663 0x251c5a484eb079e) (w 0x148e238840d06b2 0x24b45f3c4031291 0x284c624c3df0a72 0x312e01c8ad10c6e)) (q (w 0x208c22983cf12b5 0xf644a848238bf6 0x181c31c8569125a 0x272c4d189211046) (w 0x18dc42087290e5a 0x1652411c53909aa 0x149c2188bab1706 0x284c29c88230a52)))) (q (q (q (w 0x24b420084289047 0x25462068c4307b2 0x25bc4adcbbd0c7d 0xad416688391492) (w 0x145464f4bbd907a 0x11dc3f181a10f86 0x139a62fc6c50112 0x11ac2ff8c7981b2)) (q (w 0x25464a88a12995f 0x211462588231086 0x208e488803915a2 0x10aa568c31b060d) (w 0x312e3628a050822 0x312a660c61f0bf5 0x1b14220842d07b6 0xff42b24c439886))) (q (q (w 0x129432383d30636 0x1e9426780f90c3e 0x111c58443fd9082 0x21143d281bb0f0e) (w 0x334e2468358999f 0x335649683d90e91 0x20e4323830f0bfd 0x133c1fe861f091a)) (q (w 0x1ca44e587330dae 0x211464b852918fa 0xc3e41180390af2 0x331c1878c7d199d) (w 0x208c2bc803919aa 0xff608387a4861f 0x10342cd85ab0231 0x10fc2c18bc50bba))))))) (q (q (q (q (q (q (w 0x1cac3ba8749079e 0x212464b8777190a 0x208c01c8845061e 0x160c584411990a6) (w 0x2aa2187c3d1087e 0x4644284749887e 0x16c462d8c168233 0x247648e87329553)) (q (w 0xeec5bc8c19107a 0x191c14287a50636 0xeee2c18a0f0996 0x191c60bc2310bc5) (w 0xbac29d8bb70af2 0x198c2ff85fb0b6e 0xf44249848d1592 0x302a60cc61d1552))) (q (q (w 0x1bb4323831b076e 0x1ccc5b385d506be 0x149c3c38b650cc6 0x30642188447154a) (w 0xd621dbc61d0776 0x4621ddca61091e 0xe44228851076e 0xa42b341199046)) (q (w 0x305442143b7940a 0x302e2918c2b184a 0x17142388c8f1629 0x10b403b80631816) (w 0x338a605c3df1366 0x10a403b8063080e 0x30c41e783f91296 0x1e945bc85231086)))) (q (q (q (w 0x21243bb8845125e 0x1ca435489a31816 0x1e945bc85290e66 0x208c01c8845125e) (w 0xca44ad830a8a47 0x246c3f181171072 0x45e1ef8b1501de 0x45c421810f18c1)) (q (w 0x2c540778c631076 0x17ec2ff853b056a 0x1aa436b892116f2 0x1cb43d28467092a) (w 0x24bc1e88c310e66 0x148c218843f0a4e 0x4644118039108a 0x19bc10d86b88a47))) (q (q (w 0x114082896f076a 0xe6c4b488391492 0x20f415a8801107e 0x1ae626a8bb2808b) (w 0x4b406c8cd117d9 0x1ae442189f509ce 0x12342fd85ff18aa 0x1ae631b84950926)) (q (w 0xe435c8b410999 0x18dc29188411046 0x272c39986a90232 0x1ae642285290e52) (w 0x100c5b9859b0bb9 0x1d2c2298359079e 0x2f143bb840d1086 0x14a439486b91092))))) (q (q (q (q (w 0x21044118039108a 0x1ae608c86370a46 0x335424684030999 0x31e4362495b98aa) (w 0x17ec2ab842d1762 0x1254249848d0bfe 0x25a466384cc92d3 0x256c5848b670f0e)) (q (w 0x334c266495b908a 0x20f46168b6892d3 0xfe4201842d1652 0x125424687609683) (w 0x256c5a084cd12d2 0x208c01c88450d72 0x1ae629181190c6e 0x246a3b0c3931779))) (q (q (w 0x1f8a4adc98d16f6 0xd9c4b4c3a30e5e 0x2ece4ad883d1492 0x2cf459f8b551071) (w 0x2cf62738c6b025a 0x210c4ad8bb31939 0x256e2ff82b5167a 0x20e45248adb0fc5)) (q (w 0x20ec1668393073e 0xb362ff82b512b6 0xd9c32a85930699 0x1a045b382cc873f) (w 0x123437686a90dae 0x1e1c2668733092a 0x111c21f8aa50a4e 0x148c42086b90862)))) (q (q (q (w 0x18dc4118039108a 0x2ec2166c8530232 0xedc216452387ae 0x2eac1e88b8308de) (w 0xede55683590a72 0x2ab235cc2eb05a5 0x144c273474f8e9e 0x4b442187c308a6)) (q (w 0x20ec4a98b0f0946 0xe4c4c68b7b16aa 0x17fa4adc3951072 0xe6c3b08a49150e) (w 0x2dec353818a8ec3 0x5045f046a7931a 0x10340c4818b1086 0x2cf6216842900ee))) (q (q (w 0x1aa40ca8c2f0959 0x2cfe21685290e66 0x3cc5b8c53b16e1 0x18dc59f83df155a) (w 0xc5463087a4967f 0xad458a892f01de 0x30e436b85ff0a76 0x30c4399862308ce)) (q (w 0x2cfc218852b07a2 0xede2d883b6862b 0x17fc09680d919a1 0x2ec42358a6709ce) (w 0x2cfe1e88623085a 0x1f0c5d5c51b0cc5 0x20ec1d98c0506be 0xf8c2f18045050a)))))) (q (q (q (q (q (w 0x17fc29d85570a92 0x129422980c90bf6 0x188c59f83d30942 0x1a9c41e83b707a2) (w 0x1b5c35486ed1082 0x14a439489cb0e66 0x25a259fc637062a 0x19845c4884306be)) (q (w 0x25a641e86230d6a 0x804189896f1071 0x20ec4b485d50aca 0x1e1c2ff8761056a) (w 0xc4e41e8623088e 0xd7c1d88b4f1491 0x123c23586631086 0x256c41e831308a6))) (q (q (w 0x1b5c35486ed1082 0x248439489cb0e66 0x10c418a85290e5a 0xc4e59f83d10c46) (w 0x210c1d8872f1065 0x1bb433184e306be 0x1d8641e85290e66 0x210c3e1813715bd)) (q (w 0x20ec3b08a670a36 0x3242ff82b5008a 0xf8c25084a508a6 0xc4c41e83d30842) (w 0xeec5cb854912b6 0x272c59f83d10c46 0x1bb435486d70d02 0x210429487330e52)))) (q (q (q (w 0x4242564045862a 0xc4e21686c508ea 0xedc18983df16e1 0x317c5d84313888e) (w 0x2eaa18ac447085a 0x31045db87c305d6 0x17742f185b7055a 0x188c2ff85fb0aae)) (q (w 0x10ac4f18c128777 0x128436288430e22 0x1d86229846f08d6 0x1d842fd83bb0a75) (w 0xc541e983d10c46 0x111c1db83131082 0x2de45b387a50f0e 0x2ec2022c637008a))) (q (q (w 0x65456b8aa908e2 0x10b429487330d52 0x656022843f07ae 0x20f463d8b3d1065) (w 0x189416585fe8627 0x281c0148bb7140a 0x15ec2ee85650b6e 0x10a40318b95062b)) (q (w 0xede425843f085a 0x4f41dc85c317e1 0x40c41c839b1076 0x24466880230fc6) (w 0x114c23b84a10946 0xc4c4258bb1076e 0x200441f842d00ee 0x1ca44e586a707d2))))) (q (q (q (q (w 0x10fc29487330d52 0x6560ca8841008a 0xfec42489830eed 0x11421f819507b2) (w 0xc4e2d88c28832b 0x11421f8b410329 0x21144118119059a 0xde436740398072)) (q (w 0x268c350404586be 0x46629487291396 0x6564d18c111221 0x24d2166c57919ad) (w 0x2c0a1bcc6390862 0xf4c51443b799ba 0x10bc35482268773 0x311c29683e10e66))) (q (q (w 0x13b4234840d0862 0x13cc42185050f86 0x214c50988450072 0x1b3e1f1842e8777) (w 0x54c50b8a050d8a 0x13a4632853d01b6 0x11a44a3840d17b6 0x210c27683bb1426)) (q (w 0xe428287c309e6 0x127a1ddc853108a 0x1ccc39486a91396 0x11a421888450a5a) (w 0xf4224fc03909da 0x11a43b0c43f0a5e 0xe4279884309da 0x18241bc4823908a)))) (q (q (q (w 0x159c2b488510e02 0x2e541ef8cd7059a 0x211401c84f31086 0xb36420884b10a6) (w 0xf4c1db80f71905 0xde629f85790abe 0xede31c83ef0e7d 0x1cfe39487630a5a)) (q (w 0x114c4fa8c4509cd 0x15a42af86f507c6 0x11b427346f58c72 0xf440c48a05025a) (w 0x159c2bd80770052 0x327a419c55f085a 0xf8c2508a0508a6 0x2eb4207883307a6))) (q (q (w 0x1dac4cb852d0862 0x14143e184ed0dea 0x272c48984f31086 0x1524304873f1436) (w 0xe427e85010b8e 0x2144423883f108a 0x14fc166884506f2 0x213c1dd88531046)) (q (w 0x214c411884b172a 0x15dc2f742cd8776 0x2144304873f1436 0x20fc42385491912) (w 0x114c50985c70a7e 0x52c274840d09ce 0xb343f1884309da 0x140428287c3109e)))))))) (q (q (q (q (q (q (q (w 0x214c01c84f309fa 0x10343bb4379908a 0x14143e1814b09d2 0xe4279884309da) (w 0xde442443bb908a 0x214c16687e30776 0xde65148b2c859b 0xf8455a802701de)) (q (w 0x52c0a787e3140a 0x11c44fa84e7025a 0xb3428287c309da 0xe442984f31086) (w 0x11dc64f43bb908a 0x1bd61f185648aef 0x10fc2bd8b5f0ac9 0x11ac50283d107c6))) (q (q (w 0x208e27484e7081e 0x1cfc303864d18d5 0x159436d857910a2 0x334401486a31226) (w 0x20fc423842d0866 0x20ec09685c70a92 0x54c50283e302aa 0x210424f8a131046)) (q (w 0x15dc27e85010776 0x210c28287c3059a 0x13b4422885309e6 0xb7416149698072) (w 0xd9c57d86c9069e 0x256c03c883d0006 0x1aa434089cb0312 0x1ca408180fd0dda)))) (q (q (q (w 0x14b459687870e66 0x25a42188447087e 0x20ec50287e30026 0x4b40aa81530296) (w 0x20fc24f8a131046 0xeec42085e71002 0x14143e182cd0aee 0x211442984f31086)) (q (w 0x1dda009c03909da 0x4c4248155893e 0x13cc42183bb1082 0x4e01c884510a6) (w 0x9c58a848d08f9 0x26cc2168063140a 0x12c423e42cd87be 0x49426943bb975e))) (q (q (w 0x2cd450b818102fe 0x3344362805707fe 0xf7c4218411085e 0x2cdc41d4057859a) (w 0x12542cd81170cce 0xffc4a58949091a 0x1ccc36b86a909da 0x10bc428872d1242)) (q (w 0x49649787a507be 0x1ccc35483bb059a 0x4c42288430072 0x285c23e8b488963) (w 0x281425886c50846 0x1aa41dd82cd00ae 0x13b427a87c30e66 0x4c42288430072))))) (q (q (q (q (w 0x2c54246892a80af 0x10445028115125e 0x15c3f18091085e 0x1aa41ef82cd0776) (w 0x25dc5be40578e66 0x166c60043bb92c2 0x12341e8840319ae 0xeec3f18111162a)) (q (w 0x24bc03b8c970f4a 0x13b442289b3085a 0x11f61ef80130072 0x4940298a1707a1) (w 0x15c23e8c9707fe 0x210401c87330d52 0x14e42280131086 0x24842e78c730c7d))) (q (q (w 0x21443d283bb0d4a 0x1dc3f18c97125e 0x10c43c3842d0112 0x2134029852d159a) (w 0x2114421884107be 0x8ac2b240539426 0x1994659857d0bbe 0x125433440578b62)) (q (w 0x32cc2e285d507a2 0x159c2af8c1f045e 0x13b402980570a7e 0x210c27a87c30026) (w 0x21041ef88450072 0x36c0698b1480a7 0x325c02b812488fb 0x33442178067082a)))) (q (q (q (w 0x10c429687330d52 0x14c096847d059a 0x1f0c00984ed07be 0x211401c884309ea) (w 0x71c0be40539082 0x6243d28b3501ca 0x1dc04487e30776 0x1694208824a80af)) (q (w 0x16c465c8c070b46 0x2444166c777024b 0x210c02988490a7a 0x14e01c8013108a) (w 0xeee2c08641196d 0x17ac5658bc90eb1 0xe24303820b107a 0x19945bb835f1966))) (q (q (w 0x157c2b285350b36 0x1f0c2768c810776 0x2f9c2af43bb89ea 0x181c3b186388963) (w 0x8bc6748cb71396 0x159c2af86f30ad2 0x30041f4859b102e 0x13b441f884707a2)) (q (w 0x213c22c84ef09e2 0x18e2333c8510a92 0x1bb43b283b30ba2 0x17ac41e87590ea6) (w 0x19945b5835f0712 0xf3c4a485350b36 0x13d43e184ed0cce 0x14c22c88450072)))))) (q (q (q (q (q (w 0x21340098843109e 0x10a41dd866790a2 0x213c421805308b2 0x24ae42280390026) (w 0x10dc2b88b750a59 0x125c34f817a92d3 0xf4405580a70112 0x13b4217807708a2)) (q (w 0xeec42284f50f86 0x211c31b875b07d2 0x13c40098649107e 0x1634422803909de) (w 0x1a7c02b40a78a92 0x15e03b86c50112 0x2ae40b86f319d1 0x285c02b8667085d))) (q (q (w 0x13d43e184ed07a2 0x272c05583e90026 0xe427884ef0a92 0x286c0538847107e) (w 0x116439986a90e52 0x14b4427884300a6 0x15e422892b0862 0x29e1af838916fd)) (q (w 0x1d6c31c86070cc6 0x14b421b85cf0ba6 0x1bb43a9872d0ec6 0x1c5c38889c51396) (w 0x211c02b83d30942 0x13c432484ed107e 0xe427a87c309de 0x213c0298459108a)))) (q (q (q (w 0x1524009858d1086 0x1c543ab4057909a 0x1bb414280a68777 0x17ac2be87590bbe) (w 0x14d433286071966 0x15c09285b114c2 0xe427a87c309da 0x213c0298459108a)) (q (w 0x244202bc0131086 0x4c02b853d024a 0x15e42188450072 0x99c5db8ca30425) (w 0x10c42f185dd0456 0x12844e2872d0a5a 0x157c2b083d307c6 0x15f454144378af2))) (q (q (w 0x181c3318cb7014e 0x1c5c4e586ed0e7e 0x211c5d883d30942 0x13d43e184ed107e) (w 0x284c21b88510b8e 0xe427884ef0a92 0x210c22c80570a7e 0x21140098053109e)) (q (w 0x82c2ea8cbc8ccf 0x2dec52485670abe 0xfb431f86390c0e 0x128c25080ab07a6) (w 0x1ca439689cb1242 0x20fc42384310a5a 0x82e21b88510a92 0x199431685b7176d))))) (q (q (q (q (w 0x15ec6598cb707a2 0x13d43e184ed0afa 0x284c10586668d3f 0x13bc278801309da) (w 0x211401c84f50f86 0x210c427805308b2 0x212c5ca80570a7e 0x2c2c113405380ae)) (q (w 0x11a42068431085e 0xf7c01c84ed108a 0x4b45ea821280af 0x288c2738b15005a) (w 0x8bc21884011616 0x14fc66b85670e02 0x13b442283df00ae 0x14a016c0530072))) (q (q (w 0x15e0168841093e 0xc42105c3d91935 0x191c1f18421140e 0x15e4314855f0ac2) (w 0x89e1058bf307a2 0xd3a188c0571425 0x140c36d873f0bd2 0x1f0c351891306ca)) (q (w 0x53c0c4883d1076 0x28143f183950736 0x1dc01481930426 0x1524422883f108e) (w 0x213c016884108aa 0x2144273812d13ea 0x13b422984e3044e 0x4c18885c70072)))) (q (q (q (w 0x157c2b3822f00a6 0xae20c9c0570a7e 0x64c2168431126a 0x213c422855f0af6) (w 0x114c271822710a2 0xe427680570a7e 0x64e02980130622 0xb74127823f1461)) (q (w 0xec41a783510442 0x20f408083650766 0x1a044e586a7030e 0x1ccc39486ed0d52) (w 0x127e400883f108e 0xd3c18d85e915f9 0x20f41d383650632 0x244c36c89cb0d4e))) (q (q (w 0x3141d346679076 0x181c18d86630632 0x199c3b1873f0c7e 0x20fc42385690a6e) (w 0xb442084550a92 0x89c428812d109e 0xc442e380570a7e 0x57c0ae84e30842)) (q (w 0x1f0c28180d901a6 0x64c1f18a05029e 0x13b422984e713ea 0xe442280530026) (w 0xd3c2f483b6818b 0x1b9437486d91242 0xe5441e836518ce 0x3142f18c8d050a))))))) (q (q (q (q (w 0x11542a4883f108e 0x171c29f822710a2 0x127c29685030622 0x53c3e1815f1076) (w 0x5743f189f5140a 0x138c0c9842107c6 0x13b422984e7025a 0x212c22d80130072)) (q (w 0xb4420884f00ae 0x1582062c84500a6 0x1084062857d140e 0x15c29f83110326) (w 0x13b4029845309c6 0x107405540c58072 0x11fc250852d07d6 0x244c1e889c50e52))) (q (q (w 0x284c419857b0d4a 0xa410983a30fc6 0x211c2b3855f045e 0xe42768845107e) (w 0x14fc01688410a92 0x103c21680c500ae 0x84a0aec0530852 0x24241a641938456)) (q (w 0xd7c022883b057a 0x3bc18c40459072 0x2edc3e182eb161e 0x178c29b857d1966) (w 0xecc1d882850636 0xe543f1883b107a 0xd7c02283a30736 0x181c5b586630b6e)))) (q (q (q (w 0x21441e8847f0e7e 0x284c2df841d086e 0x1a043a9872d0a5a 0x27144e586ed0d52) (w 0xf6425087170e22 0x20fc423815d07a6 0x4c01c84ed108a 0x14fc01688410a92)) (q (w 0x31442780571096 0x214415c855e808b 0x284c1e98437087e 0x1cb44e589210942) (w 0x114218852d0e52 0x21040098053108a 0x213c02b853f005a 0x103412f402d818a))) (w 0x4c01c84ed0eee 0xb4424853d00a6 0x5b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(9,138553498910752),(22,133055940771872),(23,114359343890567),(28,15033811036),(48,114362766680203),(65,8080457604843490779166),(70,15101132974),(72,10671505551),(75,7674737343058112921744),(81,113650833504979998216749088),(83,96723400472947628630736928),(85,6936836654443241104748047967518786),(115,207264452149280),(121,1094505017351143598),(133,127008761258150),(135,73450324183867544023785569),(139,4192962094983325732610287530205351051645943833),(140,19109802627395240610011180698907721760),(146,626470506330021824330029834331),(170,8265127729004697804832),(183,133605763907758),(199,1139544862251368668),(201,819752450638798982),(202,8377259163050306731468710476480603),(235,13959225359),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,99515601338502),(255,194620672491619),(259,1324114368224616454),(261,136904701657289),(265,819750800968704134),(266,1035923583082487942),(267,1035927981128999046),(276,127243279689435022388150280),(284,7416487435123968778406),(288,1342130966025822218),(291,1058439931279917086),(293,837765199746654346),(294,1053944578930204810),(302,940944446718682437742161002572),(328,277328793864097631546246447120),(352,11289668611578937106450),(353,11289920813158069854226),(354,11289920815357093109778),(358,626470505997746204789971853403),(361,837769598330101906),(362,1089973376620331187),(363,1089973376486105234),(364,1089973376620322962),(391,1135044011470176468),(393,1139543212648112304),(394,344406135512994398099057254353779677061258),(395,14020088512500852293692),(417,1116998273120780440),(418,3449203),(428,1094503916161794222),(429,76473561182725834092019925),(430,11806479192865622130720),(444,59847067383107835782184982),(445,1139547609687875765),(463,940929335145896711482962829362),(476,9530122311),(477,3039575),(484,134705946779861),(486,14794739153262386675778),(490,1468229558448218118),(494,9335174031210683621591),(506,15532626928410053623816),(510,783713756471517208),(517,1486246156249423882),(537,986404330830938267),(559,12470404365078758055954),(560,2892087),(561,12470512453668838203410),(564,1058466873409667246),(574,127008022683795),(584,599229478014840646623592562833),(600,1117024664487215302),(624,12064621030353373036610),(643,2515266406971510306941989988876316),(645,123709890977992),(649,121510733349021),(657,1053962174002233545),(663,15772377301),(669,15705358563),(670,16242229475),(671,16242262243),(694,20106703344301110340738612848971055138),(695,1950094376806252576),(698,13282196226605860044872),(699,1094495670428213395),(714,69823804947923737378562081),(727,13429734148749316948012),(738,1053969321029198032),(740,114861825377949682773139548),(776,1008927827197239452),(779,13724918087124272185396),(780,13724936101522781667380),(781,13724936103172250435636),(813,136355885326525),(821,14351864145614343323654),(822,1035945575596540038),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,3449143),(831,3514655),(832,3547451),(833,37782916774058281973399612),(834,123616834470152191827386402),(837,4612231017211802427484),(841,3449113),(842,3514649),(843,3547417),(845,3416349),(846,3514653),(847,626470506256257366033328480347),(848,57496047686540309707782068453077696546),(852,3547423),(853,14499591230488700059682),(854,14647165183078376472610),(855,14499591248083033849922),(856,963869287847886934),(857,217710819360870),(858,1139544861982810325),(859,3186983),(860,851282596369686674),(862,215511796105318),(863,262473513392650549699564290058),(865,3350827),(866,95667310698639),(867,3186995),(869,10551929453568162258958),(870,3350835),(871,127007150162055),(873,1292586425543950368),(875,3547447),(876,3383611),(877,3416379),(880,1693419988129865753),(881,80273610948675),(886,3547457),(887,3187043),(888,2028448957264014187361744988487686),(889,3187015),(890,127558852329607),(891,3219811),(892,14942313105852063088706),(893,15052993570294320398402),(894,3285323),(897,3318099),(898,711649014735487006),(900,3187027),(901,1035908187906162790),(903,990912324880752787),(905,188572754477088),(906,3514711),(908,240188176272792579633177690143),(909,2842911),(911,3514715),(913,118209177722913),(915,1089951383434608754),(919,240188176272815098181674483743),(920,1080944184179867760),(922,1116972981198831736),(923,3579060201952221806617),(929,14610325769466728251436),(930,517249969260297448407461202620828462153794),(932,132505581207753),(933,15237947404190225195090),(934,1292566082363998234),(935,76171477306278366437572808),(936,127007553306825),(937,3416435),(938,3039547),(944,132506923524305),(947,5132053810658595515279968819224607),(948,810746350761476242),(951,1012672734756945604285477224482),(952,11806208973589243494429),(954,3416445),(955,15704899687),(957,15237947416834676056151),(959,37782510945674364966928413),(1008,1040440927007686794),(1025,102816014934049),(1027,819735405792378934),(1029,837749804301860922),(1031,864771402066083904),(1033,26297161982271606736691214),(1035,14315123807345938333762),(1037,981864992377716826),(1039,1008886590141939808),(1041,601711705396713269388786221202),(1043,231455318769768),(1045,9335151500565344010408),(1047,11806461178466374254617),(1051,1134987379708313724),(1157,96722367387718359660306545),(1158,1736913),(1159,13557637262),(1160,16108011694),(1161,3383583),(1162,2629919),(1163,1445673074652561430),(1164,9150593972441799458873),(1165,10551947470165694996502),(1166,1589806406348177440),(1167,1292568830941724704),(1168,3449209),(1169,3088705),(1170,36574286156377732552261664),(1171,36574286156377732283760672),(1172,8264979067335235330075),(1174,1094503917638443206),(1175,1761433),(1176,3088671),(1177,9002853376764601409627),(1179,4464634536726169583648),(1180,1585320400517603359),(1181,8486484160886587252763),(1182,2892063),(1183,3088695),(1184,1693419987324559385),(1185,4464580475937112916000),(1186,13651540937295543025707),(1187,129207382008018),(1188,9150666051479267770566),(1189,14228701326),(1190,14228791441),(1191,8855419025868775497821),(1192,1094506666350305454),(1193,86441553801713007995387935),(1194,708131022280062442320593084447),(1195,8855139778499468304443),(1196,282280554205729115229634494482),(1197,103373710015486996324737056),(1198,1585329197751148561),(1199,16108011627),(1200,10551947470165694996494),(1201,86441775180659589822799886),(1202,1008885485730537503),(1203,896295497529737232),(1204,4464634545523403595808),(1205,123708346867854),(1206,282280554095039643588122443794),(1207,11437526296992653131814),(1208,783674165931745303),(1209,11806479192865622130736),(1210,96718677800160054363815961),(1211,10551974489564368805902),(1212,837771247731761298),(1213,2629947),(1214,1445688469694595114),(1215,309514328670813196232205615135),(1216,8154325639884241059904),(1217,1139543212648366288),(1218,1139547611231568050),(1219,1139543212648317130),(1220,19647258394216945615552526),(1221,1589839395187032124),(1222,1581086),(1223,5940563246797531381790),(1224,963850593868234838),(1225,100066229608502),(1226,3121523),(1227,3514721),(1228,2892097),(1229,1445708812874547232),(1230,3121473),(1231,1540278906819895321),(1232,132506252296327),(1233,3383643),(1234,2892123),(1235,2842939),(1236,2580767),(1237,707150362641645626),(1238,3121499),(1239,8265136760946588352608),(1240,15101231313),(1241,127008023118026),(1242,1843353),(1243,139103322218696),(1244,3383607),(1245,176479737380920),(1246,2629943),(1247,1414228693312036890),(1248,2810167),(1249,1292563883072208918),(1250,3449175),(1251,2810143),(1252,3210048738393644548118),(1253,3383639),(1254,3088727),(1255,2547999),(1256,7896026205551691227270),(1257,9150548936445525671993),(1258,2892119),(1259,3579082717203525926944),(1260,105562713358366),(1261,18136064257745605194104854),(1262,1139547611231699122),(1263,1094504467595583658),(1264,1139543211977187537),(1265,3416411),(1266,2842967),(1267,1544785255830536218),(1268,118211460276366),(1269,1135030815182258288),(1270,9187528005075795230806),(1271,1085494517078237350),(1272,1085494517078286505),(1273,64683951527927537949917198),(1274,120960977617035),(1275,131957100101662),(1276,8486484121853924925523),(1277,1134992872366907451),(1278,8486340029205837258813),(1279,8929061886975671803965),(1280,1135002774078496829),(1281,19647110820264355939139598),(1282,95667310641286),(1283,132505111175335),(1284,9150670557827942449320),(1285,16108044391),(1286,8486340030308973068315),(1287,16174882992),(1288,1080987069159964814),(1289,16108044462),(1290,9298167939323382202461),(1292,127007552815239),(1293,3383667),(1294,3039553),(1295,5050916748228279694518374927663136),(1296,37783211921949166198521888),(1298,118211057139847),(1299,1855549574514270264),(1300,13288718417),(1301,3121529),(1302,1445688469694595098),(1303,16616688732438838669006218255830958086),(1304,2028404384168011861222355525255174),(1305,1693481561117065272),(1306,1693419988063002680),(1307,9298275992726473170974),(1308,226507516444728),(1309,132506990542897),(1310,1860050425496748082),(1311,92368641532038),(1312,13651153631026661179442),(1313,4464580470988974899222),(1314,1116976274834137143),(1315,1445688469694529562),(1316,864791195691196473),(1317,6863008486290155315225),(1318,16174973137),(1319,3121467),(1320,129207784136843),(1321,129207314727054),(1322,129207784038539),(1323,11806461178466844147744),(1324,1139543212648317098),(1325,1666466560019808306),(1326,139104060407925),(1327,139102985822269),(1328,1139544862318485724),(1329,7084261359569871495198),(1330,13651108582383788974135),(1331,139103053766856),(1332,1139531116342493384),(1333,136355885498548),(1334,1445686270402904086),(1335,139100838338653),(1336,990912328639144083),(1337,139104060407989),(1338,11585073225236054728730),(1339,1094495670428672202),(1340,1103514963975757970),(1341,1067481768574460076),(1342,1085497268072218825),(1343,1044962122311188519),(1344,124528251313966814658830427),(1345,132506722107441),(1346,1139545411738575036),(1347,206724628684856),(1348,123709890978001),(1349,129207314825370),(1350,1139547609688088764),(1351,9150449786876590481433),(1352,12886204480),(1353,127007553298574),(1354,1445724207111176252),(1355,1728712),(1356,1094495120404332698),(1357,127008023068814),(1358,13959913611),(1359,14430142663),(1360,7084252354570109820987),(1361,1810632),(1362,1810641),(1363,114362766712991),(1364,16980517099),(1365,12885426206),(1366,9150670557827942711496),(1367,2007240),(1368,2007177),(1369,1843415),(1370,118211594076295),(1371,1013430876397363357),(1372,120410617741466),(1373,2040033),(1374,1736903),(1375,14832787656),(1376,963865985487167571),(1377,132506252296390),(1378,132506252378321),(1379,123709823721632),(1380,16980476117),(1382,1585329197751205905),(1383,891800697821118603),(1384,1396217593001820198),(1385,129207314809030),(1386,1139544861244612796),(1387,118211594494102),(1388,614076294640288615206802948118),(1389,11437373169657520209951),(1390,157785757728790),(1392,157786428899360),(1393,3579082699059637731350),(1394,8154158991850325925910),(1395,9298253519816232853723),(1396,10551929440923711389721),(1397,27808651491856696322809878),(1398,1418651476888338446),(1399,309504657042854804172140847118),(1400,127007620407462),(1401,1099011915513651410),(1402,1292566082363932698),(1403,1139544860908822701),(1404,16926990841650492131688462),(1406,4464634519132641361952),(1407,7896026181907895705654),(1408,1121528813870252208),(1409,3579060207452397240342),(1410,132505110650929),(1411,931027632500442595833430671385),(1412,1135039612953886928),(1414,3579028655864109285390),(1415,10551803340134145040406),(1416,3210102781039014453262),(1417,5756068777307792465944),(1418,127008023134358),(1419,12765709902292852490266),(1420,190771777732640),(1421,3579082731498653351962),(1422,1562812850090295378),(1423,32039338462675541940060166),(1424,134156727762995),(1425,12654984380961251581974),(1426,1292563883072307222),(1427,16926990841650492131721238),(1428,783704956753944609),(1429,3210102781589172961294),(1430,3579028655864109285398),(1431,3210048751038095417370),(1432,9298253519815963951194),(1433,1035945575999684808),(1436,11677466654),(1437,931024605758256125913531342870),(1441,13557612625),(1442,13556654151),(1443,13960298631),(1445,13959807051),(1446,1562802403186180128),(1448,100616991678497),(1449,783713206245531681),(1450,10551929453568162258970),(1451,2515308503280075497729613917339700),(1452,3579082729299630096406),(1453,133605361344712),(1454,127008760971399),(1456,32947139632030936394186758),(1457,1139544312227045589),(1458,1139547611231781084),(1459,95664021446673),(1460,95667176087585),(1462,103371459517203152187834399),(1463,12765561280205473407007),(1465,9298276039463033012434),(1468,95664021446681),(1469,106114549735447),(1472,986403780672577675),(1473,8966176092742223249546),(1474,123709354016928),(1475,132506990280809),(1477,4464580475936844415008),(1478,106696595848452002762621020),(1479,1418702609883824188),(1480,1121528814205984976),(1481,10551929440373821358105),(1482,15436464235),(1483,15705358510),(1484,11326598117525976858630),(1485,11585118263981107462170),(1486,4464634531228745654297),(1487,11584825526706189361181),(1488,11584848044704326213661),(1489,1950089428668399638),(1490,86441553801710807428620317),(1491,133605831123122),(1492,1544784705470677018),(1496,128657491886278),(1498,72846488431799445993488416),(1499,98967724851368),(1500,134156727500883),(1501,134156726722611),(1503,91819019985034),(1504,9298280541963685781712),(1505,188030649032726),(1506,126458200195274),(1507,1711498158918238300),(1509,1292583676697788442),(1510,4564020058271003421383545512935453),(1511,8486466158589485056139),(1512,626464158657577913406034534427),(1513,284744042757759830836367278102),(1515,1139544860908806301),(1516,9298253519816232853706),(1517,1135039063265132763),(1518,596724882332046286089305677911),(1519,132506252279968),(1521,103674724075314191601696800),(1522,2271889873848535090615370251567138),(1524,10551929440373620023313),(1525,86749319824808418597928985),(1527,76472675527300427052957844),(1528,1837524727892598790),(1529,9335174029561348980936),(1530,120960977616923),(1531,120960977551387),(1532,16711950536),(1533,10552235715936553009183),(1534,12765709898993713274909),(1535,1139545411738632373),(1536,9335169527061367455956),(1537,3039579),(1538,3579082717203458818077),(1540,13872816334625274011752),(1542,139103053611165),(1543,76473265854643675704074271),(1547,1085495067505270953),(1549,1139547061408858332),(1550,11806353092076122865689),(1551,1085494518957662409),(1552,596749967690404270978947055648),(1553,1558361475721682970),(1555,132506990485703),(1556,132506990485680),(1558,1085495067505336465),(1561,76171477315286115515269330),(1562,1094504467595583690),(1563,113652751979878864227467348),(1564,1139544311555875029),(1565,1044962120432017577),(1566,1139544311555596466),(1567,103375628089504463476916294),(1568,95664021446685),(1569,8966176086143475531921),(1572,9150679567226556440791),(1573,8670906559033293021318),(1574,9335156015712461103312),(1575,4612208489316651335712),(1576,176478126571552),(1577,3579082717203525992480),(1579,1819510327235371014),(1580,29319845686869884500394006),(1581,139104396075209),(1582,1396214294534086678),(1586,8929215044004330766538),(1588,1085491220020101280),(1589,777500098112323837167787278395),(1590,1067455377946534026),(1591,1094503917638443209),(1592,1540278906014392345),(1594,9298244509318174605513),(1595,1666447868389384242),(1599,1932097572630560800),(1600,2039961),(1603,9298244509318241452204),(1605,37782916796576829731733536),(1606,8560329705972183711912),(1608,864786795564113953),(1609,16711868616),(1610,136905574121529),(1611,2040023),(1612,11584825526705652490269),(1615,990912328638898323),(1616,11806479192865622065184),(1618,1139540462862180509),(1619,1139539913106366621),(1620,1139543212648169577),(1621,9335174032306101125288),(1622,15101239470),(1623,9003105603640689860755),(1624,9335137998015416770772),(1625,1139514621251879069),(1626,37782510945674365168386080),(1627,76473560885451966210875483),(1628,76473228844061388218015835),(1629,960671696029296940649682370594),(1631,1094498968963268755),(1632,1121529913046376658),(1633,8892393620597372199057),(1634,5050916748228279694518374927654944),(1635,1135039612953878729),(1636,10551785325735635533849),(1637,120410079993883),(1638,1139544862318100653),(1643,127558852821207),(1644,986399382491603098),(1647,139104597410001),(1648,1135035764528775342),(1652,12619041175976788246600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eda022c3dd1891 0x42c177855f045e 0xd6430285fb07b2 0x82c07940538a72) (w 0x14b202bc53916ca 0x1cb43b18c370b9e 0x1be44e289cb0eba 0x3cc52e40ab8156)) (q (w 0x214405583e912d2 0x2104029845300ae 0x14e4092884d008a 0x13b441f88470a92) (w 0x13bc27885e70c92 0x211442180391972 0x260a022c013005a 0x32cc1ac8587087e))) (q (q (w 0x16c453086650be6 0x13d43e184ed024a 0x15c022891080af 0xe4009802d1086) (w 0x45c41d4045908a 0x1aa436b89211266 0x1ccc396862308ce 0x14b41e887a510a2)) (q (w 0x10c421f892f192e 0xe40228a130b8a 0x21144218013005a 0x135c4df85fe8157) (w 0x1b644e584a108a6 0xd7c053883b0dca 0xf4431186631266 0x178c1e983d9050a)))) (q (q (q (w 0x13d43e184ed1762 0xb40228a130d3e 0x211401c80131086 0x19aa062c0ab1082) (w 0x258408080fd00f2 0x19cc1d187e31236 0x191c428832d1492 0x20f41d882870636)) (q (w 0x200441f884712b6 0x29c10c883b0d52 0x198c65b893306be 0x1ca431186ed1396) (w 0x14b43c383d10e66 0x3142188447087e 0x284c34f80ab1082 0x1f0c009802d09da))) (q (q (w 0x211401c884309ea 0x148c1e840a7808a 0x1052055c53b1872 0x2ae0558b33179e) (w 0x11442580a71729 0x9c1bc87e2808b 0x11f40778a05022a 0x29e09683df162a)) (q (w 0x20e40c389310dc1 0x454077810f0fc6 0x3641eb8a05095a 0x17ec30284d30c0e) (w 0x1e94053853b1872 0x251c428812d125e 0x11c464b89f509ce 0xb401c84ed108a))))) (q (q (q (q (w 0xb2053c0450026 0x27ba062c04512a2 0xb4c5db83e30422 0xd5c06c82eb140a) (w 0x43e4fa84e70bfe 0xf44411843f0865 0x16dc087846b08ee 0xc52087c65f0cc6)) (q (w 0x10b42af840f0be6 0xf441ec857b0852 0x188c52681158c46 0xe427680c5021e) (w 0x4e01680450026 0x11405381551081 0x10b2009c0131092 0x11a4509402d87b6))) (q (q (w 0x210c053c4ed008b 0x316422803909e6 0x45e1e8846d193d 0x1e1c248840f140a) (w 0x1c8c2ca8b6707c6 0x31463a84690a7e 0x14143e184ed08d2 0x214c27988430026)) (q (w 0x284a062c8450072 0x49622083d10a5e 0x13b423480c5172d 0xe442984f31086) (w 0x111c09240c5908a 0x4c5b38787018a 0xe442984f31086 0x103c3f040c5908a)))) (q (q (q (w 0x2cc2092c42b085a 0x314422803909e6 0x2445a9415590a6 0x111c5b440918d8a) (w 0x15dc048812502aa 0x210c28287c3018a 0xe4276885309e6 0x1dda0aac8450026)) (q (w 0x4c5b387871886 0x13b428287c30aee 0x214c2798843018a 0x55442488450072) (w 0x55622c84a2818b 0x101c1ef8ac109bd 0x284a0aec42b085a 0x24421683e31896))) (q (q (w 0xff2108c8450026 0x2f443f1819716f2 0x1c444f1815d025a 0x21041e884590942) (w 0x10b41e983df07b2 0xcdc53542278332 0x294095825f9902 0x3940be818301a6)) (q (w 0xe240d386630f4a 0x2ca4044883d0fc6 0x6642768211044e 0x13d43e180c50026) (w 0x213c42280391086 0x296422801316d2 0x5f40c1807102c9 0x1e9441e80ed0712)))))) (q (q (q (q (q (w 0x6640c281a7035a 0x80436b8ad08423 0xec01987210256 0x101c0968a0509be) (w 0x3bc2178197159e 0x89e25084a307a6 0x1be442885711811 0x17c40ff87391902)) (q (w 0x1c444e587530ec6 0x24bc4208459044e 0x3b415e87e3131a 0x20e43d2883b0422) (w 0x16fc5a88b791006 0x66441f88470122 0x213c42684ef09e2 0x11041e8854909da))) (q (q (w 0x210c27a87c3014a 0x211400980c50072 0xe9c0a481968123 0x16a20a4c0ef16f6) (w 0x80429a85670842 0x1b5c3a9830d0be2 0x84625187170e22 0x8445bd8c910291)) (q (w 0x11645098cb90496 0x20ec25982bd1082 0x2de440188390f4a 0x664048800b16a2) (w 0x29422083d1109e 0xe442184f50f86 0x2da44228013018a 0x32ca048c8450026)))) (q (q (q (w 0x5fc05c80b50466 0x1282052ca9d00e2 0x12cc1e8414988b2 0x2104113c3d70423) (w 0xae621683d30292 0x284a048c0911221 0x66421680a51706 0xe427680c50026)) (q (w 0x3cc1c685b88623 0xf44311865f0cc6 0x14c2dc40f38882 0x5f40c180db04da) (w 0x20f407283890cca 0x1e941888b290d8a 0x3cc009819916f2 0x31442284f50f86))) (q (q (w 0x2da4488803909da 0x211442180130122 0x1f8c083819680a7 0x574502812d0282) (w 0xb32048c42d07c6 0x278c04888490a7a 0x66415c80a50e22 0x111c4278b790f4a)) (q (w 0x1f0c02988031076 0x13b4062884309ea 0x24642280130072 0xabc331825f0779) (w 0x244594883d0712 0x13d43e1819909da 0x2de43d280391086 0x21140298013018a))))) (q (q (q (q (w 0x10ac05284148123 0xfec34f80aa814b 0x294594883d185a 0x111c04880571762) (w 0x1f0c0298b670f0e 0x664276884309ea 0x31442280390026 0xf6408b812480a7)) (q (w 0x29c01c4057885a 0x9b42dc409180a6 0x303c3b381830792 0x2d440cc898d0712) (w 0x2de43d283d101da 0x41c2078a04814b 0x52c0cb808309d2 0x29441e83a7035a))) (q (q (w 0x2d440cc80910882 0x14c5bc87a51006 0x4c01c84ed018a 0x3945f74083908a) (w 0x2ca4362883d029e 0xe427680830123 0x2de43d280c50332 0x1f0c42280530026)) (q (w 0x20e42280131882 0x11a442580571729 0x1e940cc809080af 0x15c62087c316f2) (w 0x31043e18083088e 0x13b400980c500a6 0x21145b488450072 0x15344a040138026)))) (q (q (q (w 0x30cc1cd88491072 0x13642298459109e 0x1a8c35289e31242 0x2bac0c589f31076) (w 0x3dc4288013195a 0x172201cc8410fc6 0x26c43bd87630ee6 0x14e4268013195a)) (q (w 0x213c02bc92d1221 0x69441e8c2d00a6 0x22420387e30072 0x2ec4216842900ee) (w 0x21443d288411086 0x13b4287840307f2 0x23455d89b51566 0x214c65689b10a66))) (q (q (w 0x2bf2029c013039e 0xfe404640838c12 0x4c65689b1085a 0x3dc22c8b2a8123) (w 0x2945598840814b 0x2fac48840a78026 0x2ec407b892d0316 0x100c1fc88511082)) (q (w 0x213c0b784c5096a 0x210c0488077014e 0x1e940098cad1362 0xa14507808c8123) (w 0x1bb448583b5109a 0xcc4304863d0eda 0x20f40cc8abb10a2 0x14cc0e587a503a2))))))) (q (q (q (q (q (q (w 0x3382053ccad1362 0x213c0b784690806 0x20f43f18091014e 0x6640e881c10396) (w 0x4c65689b10a66 0x11645ce409190a6 0x289a055c609014f 0x316428884d032a)) (q (w 0x1d2a079c1851319 0x18d4372860308a6 0x20f40fd82b5076a 0xa1407982b115b2) (w 0x17742f185b30b36 0x213c4968849018a 0x20e407c83290156 0x13b402980390746))) (q (q (w 0x214420188531086 0x2acc42089b50f4a 0x1dc2878bb11576 0xfe42148407085a) (w 0x32b44d88091011a 0x68c59c40918026 0x26d43d280910372 0x14e00980530f0e)) (q (w 0x24626c89e5094d 0x32b44d885210a65 0x4a055c0530026 0x2aec42840c59566) (w 0x1dcc50086530c12 0x11645e6874b107a 0x32b44d880c51082 0x214c42184fb0026)))) (q (q (q (w 0x2ae05580530f86 0x284a062c9a706a1 0xfe4079c429081a 0x4c65689b1011a) (w 0x2b4c58441078156 0x26c4046840307f2 0x4c0838117995a 0x64401c40ab8156)) (q (w 0x10b42148077080e 0xfe40cc87a51762 0x14cc26284b5098e 0x26c4421852109f6) (w 0x14c3e18853195a 0x4c055884f02de 0xfe408b80f28073 0x213c0b78cad1362))) (q (q (w 0xe601c80130156 0x14e05281910fc5 0x14a055cabb0025 0x131c3d285330332) (w 0x10b403b84b51082 0x4c65689b107f2 0x128c5b6897080a7 0x13b426c871d138a)) (q (w 0x10a422c840700a6 0x131c1fc88410f4a 0x32b44d883d1096a 0x14e421884f0026) (w 0x3ce1fc8c5b1761 0x32b44d880571761 0x14c0b783f90806 0x14c0b780f30026))))) (q (q (q (q (w 0x4c01c8cad1362 0x14c286804480a7 0x4c65689b10072 0x15e2b18b94808b) (w 0x11a4425853f012e 0xfe421680a90806 0x14cc022808d141e 0x26c401c80530a1a)) (q (w 0x15a04bc013195a 0x25c0e282b10456 0xfe4507842d0152 0x300404685b70806) (w 0x14cc29f80450156 0x14c28684691096 0x4c65689b10072 0x212408a810e808b))) (q (q (w 0x11a44258a130b86 0xe4029850d008a 0x4e0098cad1362 0xe62c286411055) (w 0x124c022c40307a1 0x15e26289b680a7 0x3d457c408d8a66 0x2a63128662812f)) (q (w 0x18ca01cc0530071 0x4dc26d40ab892a 0x43e29c8948820f 0x1dfa08ac4f31969) (w 0xcc443541178a0a 0x13cc4cd8ca0824b 0x57629c85a88297 0x19520b7c415085d)))) (q (q (q (w 0x12344a5419186de 0x65e55a83e1032b 0x32820e2c5e912d9 0xcc4629425f952a) (w 0x4e409e86788573 0xcb41b883b0859b 0xec417286528623 0x13d460242e586e2)) (q (w 0xd8419583b0862b 0xd5e28d8a8c8657 0xd66007800d100d 0x13821bcc9930859) (w 0x1a8467484f909ee 0xede22c89a31396 0x64a1edc2811071 0x1592014c02904f2))) (q (q (w 0xffc216886307b6 0x178a0c9c3f90806 0x100c1e7894b04f6 0x170443383ff07f2) (w 0x32ba0c9c1931072 0xf6e5d88493092a 0x20e421682810acd 0x14fc43285c310c6)) (q (w 0xff613d85e087bb 0x201c1ee83db07a1 0x10a421680630126 0x30821edc8390326) (w 0xd621eec60909e6 0x2243c444338012 0x14a40d381bb0fca 0x13cc216877b0e52)))))) (q (q (q (q (q (w 0x325c42f87a710b6 0x2aa44368abb1902 0xeda21bc86907b6 0xede3048a8117ba) (w 0x6f43c48c2d10ad 0x216c49787a70376 0x18e42b483ef076e 0x193c29387791242)) (q (w 0x216427983dd171a 0xede3048861100a 0x11a6327877b0ee5 0x1f9405280770859) (w 0x11a427d87c50382 0x14cc3d3885b0332 0xedc42f89b51566 0xf4443684930c12))) (q (q (w 0x16340c985ab0b62 0x1f92052c86907b6 0x4fc42f87c5156e 0x137c27684f309f6) (w 0x1ce4203867709b2 0x14d40ff80c70b46 0x128c2f585ef0046 0x201442c84590292)) (q (w 0x20bc42b40238b1a 0x12dc0e881990f4e 0x13ec42f87c50a66 0x215a063c4ed09e6) (w 0x10e41b38789055e 0x115c16f87450582 0x7fc2f585ed08ba 0x9743a086ef0d8e)))) (q (q (q (w 0x2acc42f8527083e 0x216c063864f0ca6 0x286c3ba89970046 0x1dac37689cb1346) (w 0x18e43b687630eca 0x163443088590c12 0x15a443485c707b6 0x15242f082850bba)) (q (w 0x10dc43580a5155a 0x2aa443640238326 0x8e1ed8023014b 0x1f9442a81a91941) (w 0x2172063c3a5073a 0x8e1ed802315a6 0x70624a848d0bf5 0x178212ec53907a2))) (q (q (w 0x12342fd827b0b36 0x10a421683d1092a 0x20e41ed80230326 0x1b94063886c8047) (w 0x25842cd89131592 0x21542b3828f0352 0xe5c1ce828110ae 0x14bc42e85c110c6)) (q (w 0x20e4045878900ee 0x10a421683790fca 0xf6c011886707a2 0x26d442f40238326) (w 0xe943f240c78f4e 0xcc41cb885686f3 0xe9441c43db8c7a 0x10de29c81c0883f))))) (q (q (q (q (w 0x20e222bc19307a1 0x17c06d88070126 0x10344a384e91296 0x11a60118aa50a5e) (w 0x124622c8add1235 0x10dc1ce886910aa 0x68c07b88631072 0x1e2442d87a70b82)) (q (w 0x111425784c110ce 0x2c5457f449f8886 0x2cb44d180ef09be 0x24e420381410e52) (w 0x215c2178855035a 0xe5c045839d10d2 0x17044318839086e 0x10c40c9886708a2))) (q (q (w 0x115c24f885f091a 0x107c3f2846910ba 0x3240e244b58046 0xa2c58d872f0ca6) (w 0x5041b3891b050e 0x215c42a8ca105ca 0x6ac4308397073a 0x1dd441c80c989e6)) (q (w 0x1ccc39586ed0d52 0x1e2443681ab0a5a 0x217c25a844714c2 0x217422b8495093e) (w 0x10c420f87e508d2 0x14fa0e2c023154a 0xd7c2af834f1642 0x50456486630baa)))) (q (q (q (w 0xe74064885510da 0x170c4318839154a 0x64c1e8848d092a 0x1ccc34086a90dda) (w 0x6ac296872b0eea 0x110c42f84470f12 0x71443285bf10ce 0x18e222bc0230862)) (q (w 0x15a42bc886b0c12 0x219c434853f0abe 0x21942e188630b7e 0x20e422b837888d3) (w 0x8ec1a9885486f3 0x15942ed8283073a 0x36415a8807041e 0x139c2ff8423025a))) (q (q (w 0x1754564445789c6 0x14fc234855f10da 0x1ccc340883908ae 0x6ac296872d1242) (w 0x111c3c4841f0fca 0x2174218844310be 0xf4424a848d06f2 0x219c2e188630326)) (q (w 0x2a940e288650b7e 0x23c21740238046 0x2174011840f038b 0x27d2011c83906f2) (w 0x2a940c983d1091a 0x24e21bcc08f0856 0x272c42f84578e52 0x5243f2849f10ae)))))))) (q (q (q (q (q (q (q (w 0x14e443483a5072e 0xf7c42d843107a6 0x9241e885a90046 0x17042df886310ca) (w 0xde442e819310ce 0x127e35c866288d3 0x324434886d0bfe 0x1bb435487750292)) (q (w 0x1ccc395872d138a 0xe743f288571272 0xf7c42d83a5072e 0x2174005802307a6) (w 0x110c42f8aa50862 0x123424a84470f12 0x21b225ac19307a2 0xe9453087e50192))) (q (q (w 0x1cac37686a90eea 0x1e9c0dd852d0e66 0xf9c2e1892f10ca 0xf4424a84b510c6) (w 0x110c223885f0f12 0x10ac2188aa508d2 0x23c00280230326 0x2c22064c37910ba)) (q (w 0x14fc2ff839d093e 0x11645d441bb8aae 0x215443481410292 0xe941ce81c10fca) (w 0x6ec1bcc02307a6 0x124c203800b0046 0x64c1e8848d092a 0x170c43185bf10ce)))) (q (q (q (w 0x218c1ef885b10ca 0x104442e88650b86 0x8c0648421081e 0x46427980a48193) (w 0x2194402885910d2 0x3260648838814b 0x215a0ddc4f30a4d 0x66443587a712ea)) (q (w 0x14cc25f84c103a2 0x9fc21544698926 0x11644f3449f8b4e 0x275449c44b58292) (w 0x1364203849e898b 0x127e0dd84f30862 0x21ac3d3860907b5 0x127c42f8abb136a))) (q (q (w 0x1ca438889e308b2 0x21740a489cb0ec6 0x21b401183d30a5e 0x20e40c983d11592) (w 0x101c1bc43db90d2 0xf9c01588390856 0x14bc42e80230a7a 0xae42d819307a2)) (q (w 0x217c3d381a70149 0xb02052c4bf0986 0xb7439d84690d9a 0x17ac31e885f03fe) (w 0x21ac30483b70bde 0xf8c40380bf014a 0x1634064802b0a92 0x1d8c3a987170dda))))) (q (q (q (q (w 0x1f141ed85ab1396 0x1c444f1845917fa 0xf4c434885b0292 0xf44297885d0046) (w 0x6ec42f402b8326 0x1ca401584310886 0x217442d81491396 0x21a40c983d10a5e)) (q (w 0x2c7a015c02307a6 0x2fc27c8101009e 0x12d426f81870312 0xf8c0968199100e) (w 0x9ac43181810306 0x219c2de85c104da 0x19245fe87c50056 0x124c2c680c9100a))) (q (q (w 0x1c5c3548459092e 0x21740a4871113c6 0x21a40c983d10a5e 0x216c1ed802307a6) (w 0x246c0d685088057 0x2c7c37e81010e4a 0xd4420c80550816 0x215c0a084b509be)) (q (w 0x59c1bf838910aa 0x1a043548459100a 0x52438889e30e2e 0x1e9a052c35f10da) (w 0x13d442f89b51726 0x2943e28131096a 0x218c1f18807017e 0x2aa433188670b82)))) (q (q (q (w 0x1c5c354802b10da 0x8c1e9885b0292 0x124c23f858d0192 0xf44297885d092a) (w 0xae2015c8690326 0x215c42a84f306ce 0x2aa41cb839d10da 0x17040d388671072)) (q (w 0x218c42f87a710d6 0xf7c559892f192e 0x14bc42e80230056 0x1f92015c19307a2) (w 0x1e9a015c02b083e 0x2acc4da885b18e2 0x1cba052c02307a6 0x1c54052885f09e6))) (q (q (w 0xd9c0a0834f0dbe 0x1f9442b8855056a 0xe941cb839d0bfe 0x64c1e8848d092a) (w 0x20e4554886d0573 0x10dc43185c110ce 0xf44297885d0056 0x271c574402b8326)) (q (w 0x4b40ac87e5014a 0x1e9c29984e70332 0xf444da8493091a 0x201c1ef885b0326) (w 0x8c2e1886307c6 0x16fc43384430192 0x1942160c02b10ca 0x182443442dd8b26)))))) (q (q (q (q (q (w 0x155c2948601171a 0xde64368b090a0a 0xdfe2ad85d70505 0x77402082f10255) (w 0xa6c14f82a106b2 0x16dc126837f0bc6 0x21ac1bc8ac90cc6 0x1cdc0d087a71902)) (q (w 0x3644e887e50f8a 0x139c0968159029e 0x16fc433883907a6 0xf8c40383df10b6) (w 0xac43285c310c6 0x109c160885f0192 0x125424b80230842 0x29c40c983d1091a))) (q (q (w 0x201c0c983d1091a 0x21942e1886307c6 0x10606480230056 0x77627480db09c5) (w 0x218c1f188070082 0x8c01588650b86 0x2f0426640418192 0x1042498aa514ce)) (q (w 0x16fc43381930582 0x21942e1886307be 0x2a8a020c0230056 0x1d8c58342c18326) (w 0x272c3d386ed06f3 0x219c05289b50e2e 0x105455387e50b7e 0x219441c80410192)))) (q (q (q (w 0xe2c33140a58056 0x1f142db835906ff 0xede27984f510da 0x272c0a481c110d1) (w 0x155c1db85290e52 0xa141dbc5e30afa 0x16fc43383d30766 0x218c1ef885b07c6)) (q (w 0x8c01588650b86 0x1254160804110ba 0xb441a7885487b7 0x21a426b85ff056a) (w 0x265c0a484a10a52 0x1b9437586d91396 0xecc1ed8a3a883f 0xf4c052885f083e))) (q (q (w 0xf7c42d85bf10ce 0x170c43183e3100e 0x324011802b10ca 0x123424a804110ba) (w 0xeda1edc19307a2 0xf8c2df886707a6 0x170c43183df10b6 0x2174011802b10ca)) (q (w 0xede24a82c10082 0xedc14b86630b75 0x64c1e884950582 0x219441c85bf10ce) (w 0xb2c43443b78056 0x21b41ac82fb07ba 0x19a42be82970636 0xedc2ee85e1176a))))) (q (q (q (q (w 0x2941ed885f06be 0x10442e83e3100e 0xf4424a84970582 0x218c1cb88570326) (w 0x20e42df88670b86 0x8c064802b10ca 0x6940d680c6814b 0x1f941cb8857014a)) (q (w 0x20e40648415154e 0x29643580410056 0x52443482b91071 0x10c40dd87291396) (w 0x16fc433844310be 0x10442e83df10b6 0x170c431802307a6 0x31e436802b10ca))) (q (q (w 0xe742ae824d0505 0x197c2ec85b70382 0xe643f241bb892a 0x14b40df81ab10ae) (w 0x21a40a489cb0e52 0x217c3c480c70376 0x1094221844707a2 0x3241e981930862)) (q (w 0x216c2df88671072 0x21942e1886307be 0x10442e80230056 0x6fc1db40418582) (w 0x2aec323885f05e2 0xa6c1ac8b910c56 0x215c14b802307c6 0x178c1508789053e)))) (q (q (q (w 0x2942e188630af2 0x16fc43388390082 0x15e4584802b10ca 0x219c4318041014a) (w 0xac43285bf0b86 0xae10485608047 0x10b2020c3670105 0x269426c40a5812a)) (q (w 0x279425040c78a52 0x111429940c989be 0x98c13386648327 0x85e11782168377) (w 0xae616486210bf9 0x1d2160c2630bc1 0x9a60bd817d04d2 0xf421acc1310311))) (q (q (w 0x6d43e043b787b2 0xf84043842c836b 0xf7653384e687b7 0x10bc552805f09c9) (w 0x17b220fc40f0852 0x10fc2144469857a 0x15a41008a4288ff 0x282224fc55f0ace)) (q (w 0xeca25ac1f9052e 0x3540f644cd948e 0x13ac55f84e889af 0x17ec17782d289c3) (w 0x11c430245098c0a 0x17ec17786048a43 0xb4c302452388e2 0x84a291c4710a46))))))) (q (q (q (q (q (q (w 0x84e2af8567045e 0x149e1b281b30765 0x14de2d48c6d0b45 0x2ae22b8c4030ac9) (w 0xf7c2b3459595ae 0x10ac1fb84e08b77 0x10342d445c9885e 0x180e3aa85ee8c03)) (q (w 0x169a319c2bd0bdd 0xc1a333c4070b56 0x65458a4669857a 0x12a44a5419587be) (w 0x150451844a9891a 0xf7c2b24679878a 0x11ec24784e88d3f 0x2bc4228447b9702))) (q (q (w 0x1a9e2188b4a8d43 0xf72366ca2b0ca1 0x10b237ec3d108d6 0x1c0621f8b0907f6) (w 0x15c2391c5790ac1 0xf644db457187b2 0xfee1fd83e68e4b 0x1e32397c1030945)) (q (w 0x1cde44687e90356 0x21fc3fc812f0fad 0x1cfe28285288e73 0x2be23a0c5b30b49) (w 0x2440547458206 0x1c123a5c00f001a 0x1d560078009001a 0x203a366c6cd0c75)))) (q (q (q (w 0x1d6e004800d001e 0x203a073c0e70c79 0x159a0abc15702b6 0x14e42b0415b8a72) (w 0x18c654286308ecf 0x16923bbc5b70969 0x18ba3bdc2430b6a 0x13d43ee462f8c62)) (q (w 0x2b142f1463189e6 0x21dc27a87c68eff 0x1f0e2d885de8f0f 0x18c43e78505119d) (w 0x1f8630e86608c63 0x2ee2389c71302a9 0x18c450a48018c0e 0x200e2dc86608c63))) (q (q (w 0x1d52225c44b07a1 0x147a411c29b052e 0x126460689b714ce 0x20be12187409057) (w 0x20604080870e09 0xa9e15382ad0ea9 0x20ce1e78ac518e9 0x20e62d88bff14c1)) (q (w 0x20ae330882b0cc9 0xb0241dc5790bbd 0x247429442c18b6e 0xce43d187e9037a) (w 0x18ac3238c810636 0x161460b484389da 0x31343234847954a 0x211e2c28aa5108e))))) (q (q (q (q (w 0x1982411c8230fc5 0x170c3fb48498b62 0x1fd43208a611097 0x21462c18aa30af2) (w 0x1fc42f182851085 0x1d52421caa51576 0x210e4288843108e 0xec2423c8230bc5)) (q (w 0x14b439986ed192a 0xcfc3234853837a 0x198c1af88530fd2 0xf443d187f10c52) (w 0xffc2188c811576 0x210c4288755108e 0x198c1788646908f 0x214442188470c56))) (q (q (w 0x211e12187e29087 0x31ba428c4f30fdd 0x16042b048538806 0x211e42387549213) (w 0x104e23b84130e09 0xf4212ec3f904b9 0x18945ec890b8af6 0xb1c2fe8ba7123b)) (q (w 0x92412282130eaa 0x159c117800500d2 0x84e12e892d0a72 0x92c06e820f0e09) (w 0x188415c85fb0bfa 0x1c14107824a848b 0x17ec2fe80dd0592 0xae4313891c8573)))) (q (q (q (w 0x8bc130859f0eaa 0x97449685390ace 0xe6c12542c78426 0x263c0be420d841a) (w 0x4dc27684f30f82 0x1c72164c4df09b2 0x1e8c164891d904e 0x36c3f787ed173a)) (q (w 0x91c382841308ea 0x8343f287e3041e 0x18945b987ff08a6 0x181c31382f705f2) (w 0x7f412282b90ffa 0x24b42b485390ace 0x30d4203821304ba 0x159c1178847058e))) (q (q (w 0x83612e892d0a72 0x1f8c10784110e09 0x8342d4825d0ace 0xb2c5d342138a72) (w 0x8bc3a0890b0eaa 0x83412e892d0ace 0x43a122c2130a72 0xf42087c3cf0c3e)) (q (w 0x16d40878b730afe 0x37416585fb0eaa 0x9744968567045e 0x84c29c820d0b4a) (w 0x16d431a410f848a 0x18942de42138eaa 0xf442bf821303fa 0x91408785fd174e)))))) (q (q (q (q (q (w 0x159c117820d0b4a 0x43e29c825d125a 0x10aa106c40d0855 0xb5a109c4450116) (w 0x91617785f701ba 0x5f40c1805900e9 0x91e08787fa80b3 0x11640aa83bb0be1)) (q (w 0xae620a890e84bb 0x1c1a163c19b1991 0x6fc3f842c98d86 0xf420dfc9650f0a) (w 0x198a16bc6630c5a 0xbe61ff8aa5155e 0x29ea209c4030b11 0x17403a458984ce))) (q (q (w 0x1b1604586c48bef 0x2020dfc1bf0e6d 0x188c35a40818112 0x1ad600787688113) (w 0x19e2079c3ff01e5 0x150c2b641e783ce 0x19c4344807c8adb 0x2e9c31a85fc8cf3)) (q (w 0x1400381628d13 0x1cde20682128e0f 0x17223a0c4ed09cd 0x156c10b4769881a) (w 0x98412640318062 0x3222adc59f00d2 0x32621583d3080e 0x162e2b0810b0b15)))) (q (q (q (w 0x1c1217bc2f70c8d 0x16923f1c093011e 0x3c39a48478b7a 0x22fa495c009001a) (w 0x177a498c8bb0c12 0x11642f549338b3a 0x16dc3178ccc926b 0x3400781ee9283)) (q (w 0x3c0f449498012 0x256e304886a92a3 0x1b3a4b2c5311789 0x18bc33046cf8126) (w 0x25a61fc8aa28c5f 0x1d4c2f64971895a 0x2636229874092eb 0x194a4c7c995062d))) (q (q (w 0x1fd2400c4db1002 0x103459949938b82 0x1fec08787f6932b 0x274615e8308934b) (w 0xcce19983351291 0xd4a19acaf70cc5 0x138c09684530c06 0x24008460389d2)) (q (w 0x7aa4f7c00f001a 0x177a4f9c00f0012 0x178a500c6470cb2 0xaac2c28a0585f2) (w 0xe5c01c8a04942b 0x19842eb86468073 0x281609787ce8baf 0x32322ebc5d70071))))) (q (q (q (q (w 0x32ac2eb4a178af2 0xe41528a15072e 0x175e1cb8bb68073 0x285601c8383070e) (w 0x191a511c3450d49 0x5045024a278c3a 0xaac2c28a00940b 0x175a01cc039142a)) (q (w 0xe419f83390b6e 0xcfc19c85d68557 0x190c666433f8072 0xe1c15280390bbe) (w 0x1eba01cc2ab067e 0x207a155c10301ea 0xcfe006800f0012 0x175e09b81410f81))) (q (q (w 0x1ea43f380f710e5 0x1e9c07b885a8c87 0x243854a018556 0x178a50ac00d001e) (w 0x11c42ca4a2b888e 0x11c402984e69477 0x290e081830a80a7 0x2d52523c12f058d)) (q (w 0x6941d84a49922a 0x1441204a5d8646 0x235a538c34d069e 0x2a0646a8a7b8b7e) (w 0x18ca28ec51d02f9 0x6943fa463388b2 0x12542684a858f6a 0x31606284dc951b)))) (q (q (q (w 0x2f4a54ac6930e59 0x22e2553c85b1402 0x16dc55ac8b70b7e 0x2af45614ab7994e) (w 0xdc61b8876e9573 0xebe31f8923075d 0x1dbe28084fd0df5 0x81a55ec20f16b9)) (q (w 0x19a40108a7103e2 0x1b644dc89d1057a 0x2b060108206957f 0x2b2e193831f0cf5) (w 0x11a645d893108d1 0x2862567c5391169 0x1adc1034087810e 0x2b660108ad18ce6))) (q (q (w 0x1f3256ec24313bd 0x13cc28288af0aee 0x10340ee4adf89da 0x2be65a3899095ef) (w 0x2d1a57dc1fd0d11 0x265c2944aff881a 0x13cc0a083510dbe 0x19aa585c1ad06ce)) (q (w 0x170445a4b21827a 0x2e143bf4b298a72 0x66414284430826 0x1b6437283b112e6) (w 0x1034274441386ce 0x504457850f025a 0x8ec1b3841306a2 0x268620689a09663))))))))) (q (q (q (q (q (q (q (q (w 0x22e259ac5790c8d 0x7ec5048b378b82 0x100c54b4b39916a 0x274a59ccb390c8e) (w 0x1ebc4bf8b3d9902 0xd3436c86e514ba 0x2cfe42d888906ce 0x22f44e989310c79)) (q (w 0x22c4264c4c90c92 0x1ebc36e8921167e 0xd3436c86e514ba 0x22241b388bb057a) (w 0x9fc2e44b4190b6 0x1b644578351025a 0xd9c1d886e51616 0x2ce25a3c1ad0476))) (q (q (w 0x22245a3831b04e6 0x14e42d0859d0bfe 0x2cda59cc8b70bfa 0xc6c4e986470b0a) (w 0x22d459c86b1168e 0x90c2fe85a10a72 0x2bf259cc889116e 0xd9c5a3c8bd13a6)) (q (w 0x24225a4c889035a 0x2d2e29c89098412 0x9fc5a7c90f07a1 0x8ec58588af081a) (w 0x181c5a4861f116e 0x1d0a585c8891672 0xaf459f47438d5a 0x8ec42d8b0b1176)))) (q (q (q (w 0x22bc09685c89617 0x1b94489891b030e 0x1ebc50081a514ba 0x168413f89b510b6) (w 0x1fb444483670bfa 0x32643e645a1916e 0x170445c8b310826 0x22dc11d8367116a)) (q (w 0x1584485858a8827 0x22dc209853904fa 0x7ec310862713a6 0x1a22209c7ed1112) (w 0x18d2598c5391696 0x2d2e3248b39892a 0x8de11b877f166d 0x26c4216823907a1))) (q (q (w 0x9fc5a5861f046e 0x90c358827d04e6 0x1ac459888b5116e 0x168412186490826) (w 0x22dc3f68b0b1162 0x1b7449084c8846f 0x1b643728a5d0f5e 0xd9c45d82bd069a)) (q (w 0x22c411b885b1112 0x8de11d87ed1616 0x22e4457870116b5 0x1b641a885bf0282) (w 0x274c1d886e504fe 0x163411d83670c92 0x321a11cc889035a 0x22e44f6883b04c2))))) (q (q (q (q (w 0xcec35844138a92 0xa5c663848d099e 0x22e42098b350536 0x192429282390b7e) (w 0x155c21642398b1a 0x9fc22185e30993 0x22e42c6853b04e6 0x8e445885a18b7e)) (q (w 0x8e62c6853b0fda 0x17fa585c2730825 0x21cc11b85fd0472 0x2cc62e188b48473) (w 0x104c14d82970d61 0x188459885bf1172 0x181c2c686491692 0x28840cf87cc8c43))) (q (q (w 0x11e427484ed0a1e 0x934005806900ca 0x2e9c302868903fa 0x168443983670c92) (w 0x181c2c6888913a6 0x8dc11c86211162 0x2c2a11cc8730fda 0x192411c8b310b7e)) (q (w 0x8e643982370b1a 0x11a4498858f0ca1 0x22241b38649117a 0x9c42b0458f90b6) (w 0x170c45a89ed0826 0x163c2df858d0c92 0x1b7436c83450ee6 0x22ec29f82bd069a)))) (q (q (q (w 0x8ec11b858d0472 0x21cc444836710b6 0x22bc0a08b16846f 0x2be211cc407081a) (w 0x13b456f84e902a6 0x10b20a9c4f3115e 0x9c61fe8aad184e 0x1f342358a4d02a5)) (q (w 0x13cc28285ff115e 0x16ac32886550c0e 0x268c3ba82390b4e 0x6b41d886e50dce) (w 0xf3c55c415386ce 0x1942209c4431666 0x114c0a084df135a 0x17f430288af0c0e))) (q (q (w 0x104c203859b081a 0x22c422182710b56 0x25ca138c36702a6 0x104e37685e3050a) (w 0x1944496877d07ee 0x2e9c30383d11216 0x277c29c85ab0bfa 0x9c63f6827106ce)) (q (w 0x22e45948afb108d 0x222432489d304e2 0x54c55d88b084e3 0x54e45a85c11172) (w 0xfde1918c810f5d 0x54e45b87ed02a6 0x14e45d3820b07a1 0x222442d827102a6)))))) (q (q (q (q (q (w 0x26d43d74153916e 0xd9c138c6e514ba 0x1b6438f82391162 0x22bc0a0834f0dbe) (w 0xd9c29e85a9081a 0x1cea11cc8bb057a 0x11a401081ff059a 0x286c4b789d1069e)) (q (w 0x205444e89b90db2 0x22ec15e83670c92 0x22f44e989311472 0x11a642d88890c92) (w 0x19dc35d86c1157d 0xd3c01080fb00a2 0x1b6418389d10b1f 0x25fc1d886e51372))) (q (q (w 0x168615e8367035a 0xc1c4e8858f0699 0x9c415e89b90db2 0x205444e85a11162) (w 0x8e42a488bb06ce 0x174c49c4271916e 0x11a41fb82708b1f 0x22dc44482390a92)) (q (w 0x54c3f6823990b6 0x17741fe84c882a7 0x16ac325852b0862 0x170c45a85bf1172) (w 0x31d41e84271835a 0x22bc23583f7949a 0x17fc138865509e6 0x16341b386490c0e)))) (q (q (q (w 0x170c45a85bf1172 0x2d24138c6070bfa 0x1b9c3758775132e 0x22241b381ad0762) (w 0x1df42b4841287fb 0x17fc30386510d9a 0x22f41b385ab152e 0x15a41d744138886)) (q (w 0x104c2f085dd050a 0xff445888330886 0x163444483670c92 0x170c45a85bf1172) (w 0x20cc5ef43af917a 0xff60cc81ad1162 0x2934096846b09cd 0x16ac2c98b9106a2))) (q (q (w 0x104c13886508827 0x287c27684f3115e 0x170c45a83fd06ce 0x19242c685bf1172) (w 0x12fc18742718db2 0x1dd44cb82711162 0x1b9437386eb075e 0x22d41fe83670762)) (q (w 0x16342df88b90b86 0xc3a138c6491112 0xc6c4e98b350c3e 0x170c45c88b504e2) (w 0x1fb42c686490b7e 0x183c22f427182a6 0xb342f685f10e1a 0x3ec07f85970282))))) (q (q (q (q (w 0x286c4e8834d069e 0xec437289b90db2 0x321a1d7c2bd06ce 0x158405581fd04ee) (w 0xc6c4e989ed166a 0x16fc45c83fd075e 0x22243248815113a 0x163429f885b1176)) (q (w 0x9c4055cb310a92 0x1fb4439823702a6 0x8de4da88b082a7 0x9c60d287af035a) (w 0xebe3028ba708f1 0x20020a9c3a502a5 0x2c7a1fec77513c6 0x3fc02784170b22))) (q (q (w 0x2c5c295865501f6 0x265c3b9891b12c2 0x1b7c36c867f0e3e 0x104e2798141069e) (w 0x169a0a9c39702a5 0xe7c2d588b7081a 0x17da1cfc3670caa 0xbb40be8181015a)) (q (w 0x13a416981fd05d6 0x9cc1cf84ed0aee 0x22bc09686e70eea 0xd3c09787cd0282) (w 0x9c41d986e50db2 0xad44448367050a 0x1fb2056c87302a6 0x8ec11c80ab8156)))) (q (q (q (w 0x1b9436c834d015a 0xad414282710766 0x21cc444836702a6 0x274c4a140ad8fda) (w 0x321c2b489ed117a 0x22241b386490b8e 0x2972139c8b70b86 0x1ebc500832314da)) (q (w 0x9c4444439f90b6 0x251c507851288d3 0x2cfc11d85a90bf2 0x2a2a23cc40d056a) (w 0x11e443944c9829e 0x7f4139447982a6 0x15dc663851284e7 0x170c45a827305a6))) (q (q (w 0x22bc3248479116e 0x11a444483670826 0x21cc42d8153056a 0x2b9c45a4273902a) (w 0x22e42df85c1116e 0x104c457864904e6 0xad4234888906ce 0x2054439885b02a6)) (q (w 0x1cfa056c7ed015a 0x4bc1a786df132e 0xd9c05687cd04e7 0xad43f684691112) (w 0xe7c11b887302a6 0xad444483670fda 0x2d02056c87302a6 0x2b405582390476))))))) (q (q (q (q (q (q (w 0x19aa055c7ed10e6 0x8ec14140ad81fe 0xd3403b820102a7 0x26e436c818b060a) (w 0x2aa11cc6e51226 0xdbc13940ab874a 0x5042798c5884e7 0x2ae1cb80aa860b)) (q (w 0x170445b87671169 0x8d411588b90b7e 0xe34358422b8536 0x161445c439f8716) (w 0x11a62be87c28827 0x16dc3328c291819 0x22d42da8adc88f3 0x22e42df85c1116e))) (q (q (w 0x181c51945a188f2 0x197c2ef88bd13a6 0x308c2ff45f796ca 0xed40a086e51346) (w 0x13b428a831b115e 0x1894075866305f6 0xe7c14282970d62 0x9940bc45f98456)) (q (w 0x188652685e28c1f 0x22d410485390215 0x1f604c807c8217 0xe7a04ccc2914cd) (w 0x22f2325c8bf0456 0x198c303861d0dc2 0x246c45785150c96 0x1b9437489131242)))) (q (q (q (w 0xa1419188bf076a 0x14e44ee858a8c97 0x16fc2e088b7116a 0x9dc11585f91172) (w 0x222405588bf10e6 0x283c2dc458b8fda 0x197c2fe859b07a2 0x15ac01588b48b73)) (q (w 0x17dc31d88b90ad2 0x187432c85f3117a 0x139c23585b90c0e 0x4b40a088af09d2) (w 0x1f0c2e188b68b73 0x8bc45a85c11172 0x1dc0a9422f8412 0x1b64489818906a2))) (q (q (w 0x16e428a88ae82a7 0x1ba449081530282 0xe3444483b10dca 0x16e659e839f045e) (w 0x22d42e1840d116d 0x13a427385f30ac2 0x54c0968141115e 0x1ac431d822f0ad2)) (q (w 0x181c30e8625117a 0x13b429445f38cc6 0x24844cb85f30bef 0xec437286e90dd6) (w 0x132c60645f38b42 0x17cc4e9861d0cc6 0x22d22dcc8890b72 0x161c2e185e315e2))))) (q (q (q (q (w 0x161e2d883d1116e 0x170445b810b07a1 0x8bc2c388b90b7e 0x199431186250d62) (w 0xfc05d45f38cc6 0x170408588b68bf3 0x1ac461488b90b7e 0x2c6a085c6250cae)) (q (w 0x50408585ff08a6 0x13b428a8c0d115e 0x16e41af85a10be6 0x13a4457410b846e) (w 0x42a2dcc12d0282 0x22fc3f688730b16 0x2a4358410b8156 0x26c401640a9873e))) (q (q (w 0x103c23583d11322 0x2a22c5c4e909ce 0x1fb2054c1bb0456 0x932325c85b0c96) (w 0x22bc1418069081a 0x25dc48d85b900ee 0x8bc372891302a6 0xd7c1c6839f14ba)) (q (w 0x280405588bf10e6 0x17ca366c85b0f5e 0x15dc2c545a18b42 0x62c09688af00ee) (w 0x1b9448981531236 0x1b3452e822f1162 0x21cc2d0835f073e 0x1ebc05588bf10b6)))) (q (q (q (w 0x1fb4500864b1402 0x162e43980ab0f5e 0x22bc4588ae11235 0x17ce27685150a32) (w 0x21cc0858a010b16 0x2ac45f87ed1112 0x10b41ec8a968217 0xacc53085d90a76)) (q (w 0x134337868700fa 0x6241a880fb01fe 0x244c36c85ff161e 0x1b943128c3d14e6) (w 0x227411583b30d62 0x4bc4448365102a 0x9ec14287ed0f9a 0x18745a341bb8376))) (q (q (w 0x6ec42d422b8c0e 0x21cc08580ab117e 0xace27a81068377 0x14ec1e8857b0c41) (w 0x2b3c45b458b94c2 0xaca2ecc5bf0b82 0x11ac37288af1346 0x22e459e858b0762)) (q (w 0x17fc2fe84530bb2 0xd94115888906ca 0x22fc3e682371112 0x42c0dd88730156) (w 0x26c2ba82288377 0x16fc2e1879115fa 0x90403e83cb0916 0x19cc360868701c2)))))) (q (q (q (q (q (w 0x19dc337868d0e7a 0xadc17f82530cd6 0x3ec07f8303009a 0xd3c1a8816d02d6) (w 0x1b6434d8b0f0312 0x1b9437386e91226 0x2054459889d0766 0x216c142812f06ca)) (q (w 0x1f627687ed1112 0x22bc28685291161 0x1bac4d18997020e 0x114c59e83b10dca) (w 0x13b444483650bfe 0x1ac4036826e8137 0x1a6c13e822f02da 0xec437286e702a6))) (q (q (w 0x189432d865713a6 0x22241b2809b0c3a 0x274a036c4ed025e 0x131c4db409b8996) (w 0x6ec03e806c81c3 0x1fb405588bf023e 0x1b6439810b0f9a 0xb1a03ec2f90a65)) (q (w 0x2972083c12f1226 0x1ebc1b281070dca 0x1b444487ed0f9a 0x1b642d88730216) (w 0x186a083c5970bd9 0x198c45f410b8906 0x87c56c416b86be 0x18ec4b789d10a9e)))) (q (q (q (w 0x205445988bd13a6 0xd8c42d88bb057a 0x22da0ddc88906c2 0x27b435885bf194e) (w 0x154c45a8561046a 0x622114c5350402 0x79c09e8353009a 0xc840f3c0fb01fe)) (q (w 0x18ac1148669061a 0x5ac30385ed0376 0x26e436c8a1b1242 0x22fc37286e91226) (w 0xd8c42d88bb057a 0xc320b5c88906c2 0x286c2f6822903ce 0xaf448989b90db2))) (q (q (w 0x2b343c841e79176 0x22c414d82991172 0xa5c6538ab48453 0x8ac11486b08457) (w 0x181c31581e70e52 0xed44e983210cc6 0xa1445f885b02d6 0x22241b0836306be)) (q (w 0x79e3f689b502d7 0x10342738945116d 0x4b40a085b9115e 0x286c1a78229869a) (w 0xa141d986e50db2 0xaf43f6888903ce 0x177a0f3c85b1176 0x8ae1cf86590b0a))))) (q (q (q (q (w 0x1b6450d822902a5 0x104a0a9c8bb057a 0xc6c4e986470b1e 0x1b9439483b10766) (w 0x198c1cf822f02a6 0x22ba0a9c88910b6 0x4b40a0845309ce 0x1b6450d834f0bde)) (q (w 0x1ac411785868453 0x22e4115866508f2 0x274c31586290b1e 0x1b9439483b10766) (w 0x22fc0a986070452 0x22ec15e88890156 0x54e11b887310b6 0x1cec3b181ff1479))) (q (q (w 0xed42e886850c76 0x205445988bd13a6 0x8a62e085bf1112 0x22e42df85c103fd) (w 0x8bc33985870dde 0x18ac31486b10432 0x286c49085ed0376 0x22cc37286e91372)) (q (w 0x216c45d82bd102a 0x181c444836106c6 0x8410d8ad08377 0xd8c15e896f13a2) (w 0x10842dc422b86c2 0x15a41a985e30abe 0x1d8c2f6863b0b2e 0x1b444dc86db0ea6)))) (q (q (q (w 0x14fc2e188b50456 0xed445c85b1116e 0x22cc45e89d30452 0x216c45d82bd102a) (w 0x181c332888906c2 0x6ec640835f0cc6 0xd7c3318665156e 0x2ac45f887302a6)) (q (w 0x1fb4055887303ce 0x1cec0ff41bb80da 0x1b9459e83b08453 0xaf4115c34f0db2) (w 0xd94097885b1176 0x6ec43988890f9a 0x79a0ddc06d0fda 0xd3c09787cd0152))) (q (q (w 0xa141d986e50db2 0x2a63f68889117e 0x16842bb838b05a5 0x1b641a78141115e) (w 0x21cc4e983b10dca 0xad444480ab117e 0x8aa0a9c1531902 0x2a40a987cd025e)) (q (w 0x1fb444480ab10e6 0x198a054c1bb056a 0x1d20a9c2eb05de 0x7f40be8181038e) (w 0xb5400580d901a2 0x9b403a41e785b2 0x3440be8181038e 0x914284800b01b2)))))))) (q (q (q (q (q (w 0x79c33186650bea 0x2a41af83650f9a 0x2ac45f88730376 0x1b445d40a99112) (w 0x216c43982b5057a 0xa1453683ac80db 0x1ebc19187ed1402 0x8e452e41bb90b6)) (q (w 0x1ebc42d8a010646 0x291a0ddc7ed0376 0x31da0f3c12f0e9a 0x22bc56a84e70c0e) (w 0x1b4409681410ea6 0x22ec0b589d1154e 0x1fb450088bf0c96 0xd7c42d87af0646))) (q (q (w 0x22240dd83650f9a 0xd7c2d088be82d7 0x22240dd83650f9a 0x2ac03680a902d6) (w 0x2fd4553416b90e6 0x198c30385ef08a6 0x19fc3a9891b115e 0x22ec4e886d50da2)) (q (w 0xc8c0dd835f02d6 0x21cc05487af1402 0x222405588bf10b6 0x22c2054c06d0fda) (w 0x145428c88af0e32 0x28b20b5c4ed0fda 0x11c33541bb825e 0x2c3c0c480fb01fe)))) (q (q (q (w 0x5b412c8673025e 0xd3c36f869d0cfe 0xecc1d88321063a 0x216c40a88b3113a) (w 0x6ec09784ed1112 0x11e3f6816b0f9a 0x13c1a989a716dd 0x3ec07f866b009a)) (q (w 0x13e0a081870312 0x22e40e3844d0bf1 0x19cc145828d0f22 0x22740c4804f00ee) (w 0xa140a088151166 0x314404d83b515c2 0x303428c88af1162 0xd941b087cd0a2a))) (q (q (w 0x222442d804706c6 0x79a023c4ed0fda 0x28042f987cd06ca 0x1b405480470f5e) (w 0x2ac45f885b10e6 0x1fb413887ed1112 0x12fc63440479112 0x1b63038a60809f)) (q (w 0x26e29984c10895 0x11a054c61d0cc5 0x1b6453a4047874a 0x114421540ab8dca) (w 0x1a0453a416b921e 0xe5c02341bb8e66 0x79e50783d0808f 0x2b2115c1391641))))) (q (q (q (q (w 0x11c42040ad81f6 0x17b408585f0808f 0x19ec377875f03fe 0x374169410b8ce6) (w 0x8de3118662845f 0x1fb211cc5b10bc1 0x7640c942459402 0x96624981e683b3)) (q (w 0xff2137c4430bc5 0x11a159c4f30282 0x172216cc8410742 0xc0e2d48a5500ca) (w 0xace0a089bf0565 0xd441a680cb12b1 0x2a42018c0c873f 0x11342f143ad944e))) (q (q (w 0xb3c65f43cb8af6 0x26e0ea809a87fb 0x104e3f683a51081 0x112e4af8a0b11d5) (w 0xb12228c3250f89 0x13cc46644bf9732 0x193431e44c1920e 0x51a2bac7630762)) (q (w 0x129a0a3c6710d32 0x12fa2c3c3bf0786 0xed2065c1e50196 0x162e19084bf8516) (w 0x27dc3fc810f1325 0x40c5928b54821f 0x168627986528b1f 0x20ea2dcc9cb0e5d)))) (q (w 0x1b2a2ecc26b04c6 0x16fc46445ef95c2 0x17d60988ae28be7 0x133a2fcc5810ac9) (w 0x133e32384930806 0x111c2c282ad0bc5 0x291409287a6855b 0x24b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(9,174),(17,1490998),(20,100067437764751),(21,1044962122311000233),(22,114362699333767),(23,114359343890567),(24,128106460790951),(28,139104932995265),(32,37783396492972694656450592),(34,1908948),(35,117660227911766),(39,1121528813467697312),(41,1094502817254269082),(43,139104932864221),(44,66497856829283426775498896),(48,114362766680203),(54,1139543212648267893),(62,1139534415548350624),(64,80274080784414),(65,37783396492972694723559456),(67,127007552839815),(68,1139544312226996437),(70,1139547610023592096),(72,27808651550416138681237526),(75,16926990841650492131713038),(76,9335137998564434337968),(77,123709823328401),(81,113650833504979998216749088),(82,114362498277535),(83,36574286205931623916429337),(84,1139547611231649980),(85,11843327642267988451354),(86,117570471175457090184601610),(98,27808651491857247890653210),(99,3579082731498653696032),(100,62871485063663234191081498),(101,282270278373146871828672757766),(112,139103322218649),(115,4464634536726974890016),(121,139104395935945),(131,13651113095330942828587),(133,4125806661722910743014263376384913609589063714),(135,133606770196510),(138,37782510941170765541015584),(139,4612122903329129103389),(140,19109802627395240610011180698907721760),(146,1116992773347090489),(163,1825580289944514897476308764278790),(164,1540294300586926150),(165,309514329630138468605683433504),(169,139102986346675),(170,1540294300586926102),(171,7084391984856363483200),(173,1094503917571063974),(174,1094503917571096746),(181,1080987069428400270),(183,1053962172860842122),(199,1139544862251368668),(200,14020088505352482938909),(201,123709823385745),(202,127008022642830),(203,118207567478919),(218,5829873742162616893457),(221,13023919262985399754778),(223,1008911880251637793),(224,16309305557),(226,111063963394187),(235,13959225359),(236,123709823656081),(238,120960977551507),(243,16174973104),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,99515601338502),(255,194620672491619),(259,1324114368224616454),(261,136904701657289),(262,129207314808974),(264,14430044313),(265,123708615549073),(266,1035923583082487942),(267,1049465169229701254),(275,14430036121),(276,224307486441571),(277,117570471193471488694116358),(279,950361788171845811),(283,1139544311153205436),(284,1139543212648169648),(288,1342130966025822218),(290,7896026205551489368087),(291,1058472916629209118),(293,837765199746654346),(294,1053944578930204810),(300,16175046832),(302,4243192539750297124886),(303,309517654212968340240143351840),(308,66496823744058005491155082),(311,132506722246832),(312,963817603619627039),(313,37782510797047329315872797),(328,277328793864097631546246447120),(339,8892141388778314014750),(341,963853886832238615),(342,136905372278929),(345,8458542304514273450104985848602655),(348,1053962173062168714),(352,1139543210836074669),(353,11289920813158069854226),(354,11289920815357093109778),(355,10551785325185745502233),(356,2711851),(358,123615100291544634567647238),(361,837769598330101906),(362,1089973376620331187),(363,1139531665427103925),(364,14362820694),(366,14020088509751536091179),(370,114859759342597481028821024),(379,1121523863249158325),(380,16980254908),(385,1058470171944501387),(386,309514329630138465305336471574),(391,1135044011470176468),(392,11806479223652350337056),(393,1139543212648112304),(394,3579078213603831447581),(395,14020088512500852293692),(405,11806208973589042167833),(409,1121521114201645228),(410,139104597278893),(415,1008905284121591904),(417,1116998273120780440),(418,3449203),(427,1139547609218121885),(428,10551947455322220896270),(429,76473561182725834092019925),(430,11806479192865622130720),(440,123617277192009961460531234),(444,1020159315328989975626167615513),(445,1139547609687875765),(447,1139544860908757149),(463,52174511276858908223245567086349860904),(470,9335174031207529119901),(471,8966135553199758000274),(475,15503884487),(476,9530122311),(477,3039575),(484,134705946779861),(485,1085494517279621265),(486,14794739153262386675778),(490,1468229558448218118),(493,118211459817607),(494,1139531116342476954),(506,15532626928410053623816),(507,1135039612953878740),(509,1049465171377447046),(510,1094498968963309715),(517,1486246156249423882),(521,14362001438),(527,120410617725067),(537,819754099772031030),(539,133606435250389),(549,16108044518),(552,6715317470896962609180),(555,1855536378159833119),(559,12470404365078758055954),(560,2892087),(561,12470512453668838203410),(564,9335137998015349260457),(572,9335137972173134995613),(573,599229175598864247485581377675),(574,127008022683795),(575,132504708784326),(584,34759975013187609233186838),(591,69823804902845401987997718),(596,14430134414),(600,1117024664487215302),(602,9150670557827942441133),(607,11806208971938969419793),(608,9298276025712023183453),(610,1544788003871268895),(612,1058466323049455763),(614,19647258443765338347929626),(615,75264635291046463315312792),(619,98416425255046),(624,120410080870554),(643,2515266406971510306941989988876316),(644,8966135548799832473746),(645,123709890977992),(649,121510733349021),(654,5111721883152100232447106416328852),(656,1094498968963571890),(657,73450582456316567458594962),(659,11806208973588706598929),(663,15772377301),(667,8670987639222433071242),(669,15705358563),(670,16242229475),(671,16242262243),(685,130305752514731),(694,2454431560583041301546289728946210),(695,1950094376806252576),(696,15503794342),(698,1020159311048953521964807815200),(699,1094495670428213395),(707,188022327369750),(708,130307833077937),(709,11806208971389213605905),(711,26296202859679909463449626),(714,986406529988247702),(720,14020088509750865256508),(727,13429734148749316948012),(732,1860034480363200543),(733,127008761372838),(738,1053969321029198032),(740,120410080493710),(747,711654509138894875),(748,1121528813870096557),(759,29319845718407726342856718),(761,131956025942106),(762,29319845736409480401494038),(763,193528878342176),(764,1121523314097201318),(768,129207784661162),(769,544759813427198308464242081834),(775,56826044448500371395133588),(776,1008927827197239452),(779,13724918087124272185396),(780,13724936101522781667380),(791,9335169527061367193780),(792,1135030266030686301),(793,111829918476942290041921591),(801,7896044219949998620695),(819,129204025663563),(820,11437499272096421175334),(821,14351864145614343323654),(822,1035945575596540038),(823,14499438098204019736582),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(827,14942159955973048975366),(828,19948530483311984024567814),(829,15089887040847405711394),(830,3449143),(831,3514655),(832,3547451),(833,37782916774058281973399612),(834,123616834470152191827386402),(836,9298276039463032750258),(837,4612231017211802427484),(841,3449113),(842,3514649),(843,3547417),(845,3416349),(847,127558852731046),(848,8855477610053836783760),(851,9530122315),(852,3547423),(853,14499591230488700059682),(854,14647165183078376472610),(855,14499591248083033849922),(857,217710819360870),(858,98968060395688),(859,3186983),(860,851282596369686674),(862,215511796105318),(863,262473513392650549699564290058),(865,3350827),(866,9799082127),(867,3186995),(869,10551929453568162258958),(871,127007150432391),(873,1292586425543950368),(875,3547447),(876,3383611),(877,3416379),(880,1693419988129865753),(881,80273610948675),(886,3547457),(888,2028448957264014187361744988487686),(889,3187015),(890,127558852329607),(891,3219811),(892,14942313105852063088706),(893,15052993570294320398402),(894,1139544311085990042),(896,1135039612953632910),(897,3318099),(898,711649014735487006),(899,837756402579759239),(900,3187027),(901,1035908187906162790),(903,990912324880752787),(905,34760196396652087761698838),(906,3514711),(909,2842911),(911,3514715),(913,1121528813870399654),(914,1139537714419048647),(915,1089951383434608754),(919,1540278906819895327),(920,1080944184179867760),(922,1116972981198831736),(923,1058469622188466321),(924,8855274911783164182555),(927,1585335794820972573),(928,120410617364573),(929,2271899778577775211286597128749090),(930,26296202859679909463449614),(932,132505581207753),(933,837768498281513018),(935,76171477306278366437572808),(936,127007553306825),(937,3416435),(938,810742502202261534),(941,864790096045736000),(944,132506923524305),(948,129207314366606),(951,123315045737123898500644930),(952,11806208973589243494429),(954,3416445),(955,9335169526511208620205),(957,1139539913509036205),(959,1085495068646342832),(963,8264979100320718872634),(1008,1139547611231781052),(1009,788216806007496734),(1025,9335151511563211866284),(1027,819735405792378934),(1029,837749804301860922),(1031,864771402066083904),(1033,26297161982271606736691214),(1035,14315123807345938333762),(1037,981864992377716826),(1039,1008886590141939808),(1041,1085466478122352670),(1043,231455318769768),(1045,139104060244156),(1047,1085496717980590253),(1049,9298244509318174744777),(1051,1134987379708313724),(1052,1139543212648267957),(1053,1121528814205984944),(1057,9335174030106943537182),(1059,9298240006267967209642),(1060,1139544862318485692),(1061,128653464494110),(1064,8043492053604476100638),(1065,133606435250377),(1156,1121523315976298665),(1158,1736913),(1159,13557637262),(1160,16108011694),(1161,3383583),(1162,2629919),(1163,1445673074652561430),(1164,9150593972441799458873),(1165,10551947470165694996502),(1166,190773388542056),(1167,1292568830941724704),(1168,3449209),(1169,3088705),(1170,36574286156377732552261664),(1171,36574286156377732283760672),(1172,8264979067335235330075),(1173,1116991675178483832),(1175,1761433),(1177,8892389116999019921579),(1178,13651113095330339184727),(1179,4464634536726169583648),(1180,1585320400517603359),(1181,8486484160886587252763),(1182,2892063),(1183,3088695),(1184,76473708765689468830515373),(1185,4464580475937112916000),(1187,129207382008018),(1188,124806650757288),(1189,14228701326),(1190,14228791441),(1191,8855419025868775497821),(1192,6641602578041531351174),(1193,86441553801713007995387935),(1194,708131022280062442320593084447),(1195,8855139778499468304443),(1197,9150404784419448447030),(1198,1585329197751148561),(1200,10551947470165694996494),(1201,86441775180659589822799886),(1202,1035951623716290721),(1203,896295497529737232),(1204,1810631),(1205,123708346867854),(1206,282280554095039643588122443794),(1207,11437526296992653131814),(1208,121510464995478),(1209,11806479192865622130736),(1210,1878064824006230066),(1211,10551974489564368805902),(1212,837771247731761298),(1213,2629947),(1214,1445688469694595114),(1215,309514328670813196232205615135),(1216,8154325639884241059904),(1217,1139543212648366288),(1218,1139547611231568050),(1219,1139543212648317130),(1220,19647258394216945615552526),(1221,1589839395187032124),(1222,120406858768467),(1223,13688047119174080364604),(1225,126454441320478),(1226,8671005662968670716104),(1227,3514721),(1228,2892097),(1229,1445708812874547232),(1230,3121473),(1231,1540278906819895321),(1232,1085496717913841799),(1233,3383643),(1234,1040418382992457758),(1235,2842939),(1236,2580767),(1237,707150362641645626),(1239,8265136760946588352608),(1240,15101231313),(1241,127008023118026),(1242,1843353),(1243,139103322218696),(1244,3383607),(1245,176479737380920),(1246,2629943),(1248,2810167),(1249,1292563883072208918),(1250,3449175),(1251,2810143),(1252,3210048738393644548118),(1253,3383639),(1254,3088727),(1255,2547999),(1256,11437499272096421175318),(1258,2892119),(1259,3579082717203525926944),(1260,105562713358366),(1261,18136064257745605194104854),(1262,1139547611231699122),(1264,1139543211977187537),(1265,3416411),(1266,2842967),(1267,1544785255830536218),(1268,118211460276366),(1269,1135030815182258288),(1271,1053941280395296874),(1272,1085494517078286505),(1273,810742502403670154),(1274,120960977617035),(1275,131957100101662),(1276,8486484121853924925523),(1277,1134992872366907451),(1278,8486340029205837258813),(1279,8929061886975671803965),(1280,963870386016215063),(1281,19647110820264355939139598),(1282,981870484633411611),(1283,132505111175335),(1284,9150670557827942449320),(1285,16108044391),(1286,8486340030308973068315),(1287,16174882992),(1288,1080987069159964814),(1289,16108044462),(1290,1035926881885814886),(1291,75264524642109965081100456),(1292,127007552815239),(1293,3383667),(1294,3039553),(1295,5050916748228279694518374927663136),(1296,37783211921949166198521888),(1297,3039519),(1298,118211057139847),(1299,1139547611231748280),(1300,13288718417),(1301,132506721845393),(1303,16616688732438838669006218255830958086),(1304,2028404384168011861222355525255174),(1305,1693481561117065272),(1306,1693419988063002680),(1307,9298275992726473170974),(1309,1094495120403939478),(1311,92368641532038),(1312,13651153631026661179442),(1313,11437373169657520111647),(1314,1116976274834137143),(1316,11843201538727830872090),(1317,6863008486290155315225),(1318,16174973137),(1319,3121467),(1320,129207784136843),(1321,129207314727054),(1322,129207784038539),(1323,11806461178466844147744),(1324,1139543212648317098),(1325,1666466560019808306),(1326,11806208974138932191257),(1327,139102985822269),(1328,1139544862318485724),(1329,7084261359569871495198),(1330,13651108582383788974135),(1331,139103053766856),(1332,1139531116342493384),(1333,136355885498548),(1335,139100838338653),(1336,94911671576630870917136428),(1337,139104060407989),(1338,11585073225236054728730),(1339,1094495670428672202),(1340,1103514963975757970),(1341,131956428595296),(1342,1085497268072218825),(1343,1044962122311188519),(1344,131957100642400),(1345,132506722107441),(1346,8486213926217247629345),(1347,206724628684856),(1348,123709890978001),(1349,129207314825370),(1350,1117027412125221016),(1351,9150449786876590481433),(1352,12886204480),(1353,127007553298574),(1354,2892057),(1355,1728712),(1356,1094495120404332698),(1357,127008023068814),(1358,13959913611),(1359,14430142663),(1360,7084252354570109820987),(1361,1810632),(1362,1810641),(1364,16980517099),(1365,12885426206),(1367,2007240),(1368,2007177),(1369,1843415),(1373,2040033),(1374,127008761045127),(1376,1324114368224616471),(1377,132506252296390),(1378,132506252378321),(1379,123709823721632),(1380,16980476117),(1381,123617129618052973334986786),(1382,1585329197751205905),(1385,129207314809030),(1386,1139544861244612796),(1387,118211594494102),(1389,11437373169657520209951),(1392,157786428899360),(1394,8154158991850325925910),(1396,10551929440923711389721),(1397,27808651491856696322809878),(1398,1418651476888338446),(1399,309504657042854804172140847118),(1401,1099011915513651410),(1402,1292566082363932698),(1403,129207382007955),(1406,4464634519132641361952),(1407,129207314808967),(1408,1121528813870252208),(1409,3579060207452397240342),(1410,132505110650929),(1411,931027632500442595833430671385),(1412,1135039612953886928),(1414,3579028655864109285390),(1415,10551803340134145040406),(1416,3210102781039014453262),(1417,5756068777307792465944),(1418,127008023134358),(1419,12765709902292852490266),(1420,190771777732640),(1421,3579082731498653351962),(1422,1562812850090295378),(1425,12654984380961251581974),(1427,16926990841650492131721238),(1429,3210102781589172961294),(1430,3579028655864109285398),(1431,3210048751038095417370),(1433,1035945575999684808),(1434,1121530463808970936),(1436,138555110105268),(1437,931024605758256125913531342870),(1441,13557612625),(1442,13556654151),(1446,1562802403186180128),(1447,14228734094),(1450,10551929453568162258970),(1451,2515308503280075497729613917339700),(1452,3579082729299630096406),(1456,32947139632030936394186758),(1457,1139544312227045589),(1458,1139547611231781084),(1463,12765561280205473407007),(1474,123709354016928),(1475,132506990280809),(1477,4464580475936844415008),(1479,1418702609883824188),(1480,1121528814205984976),(1485,11585118263981107462170),(1487,11584825526706189361181),(1488,11584848044704326213661),(1489,1950089428668399638),(1490,86441553801710807428620317),(1491,133605831123122),(1496,128657491886278),(1498,72846488431799445993488416),(1501,134156726722611),(1503,91819019985034),(1504,9298280541963685781712),(1505,188030649032726),(1507,1711498158918238300),(1509,1292583676697788442),(1511,8486466158589485056139),(1513,284744042757759830836367278102),(1515,1139544860908806301),(1517,1135039063265132763),(1521,103674724075314191601696800),(1522,2271889873848535090615370251567138),(1524,10551929440373620023313),(1525,86749319824808418597928985),(1528,1837524727892598790),(1529,9335174029561348980936),(1531,120960977551387),(1532,16711950536),(1533,10552235715936553009183),(1537,3039579),(1542,139103053611165),(1549,1139547061408858332),(1550,11806353092076122865689),(1551,1085494518957662409),(1555,132506990485703),(1556,132506990485680),(1561,76171477315286115515269330),(1564,1139544311555875029),(1565,1044962120432017577),(1566,1139544311555596466),(1567,103375628089504463476916294),(1575,4612208489316651335712),(1576,176478126571552),(1577,3579082717203525992480),(1579,1819510327235371014),(1580,29319845686869884500394006),(1582,1396214294534086678),(1586,8929215044004330766538),(1589,777500098112323837167787278395),(1594,9298244509318174605513),(1599,1932097572630560800),(1600,2039961),(1605,37782916796576829731733536),(1609,16711868616),(1611,2040023),(1616,11806479192865622065184),(1618,1139540462862180509),(1619,1139539913106366621),(1620,1139543212648169577),(1624,9335137998015416770772),(1629,960671696029296940649682370594),(1632,1121529913046376658),(1633,8892393620597372199057),(1634,5050916748228279694518374927654944),(1635,1135039612953878729),(1637,120410079993883),(1638,1139544862318100653),(1643,127558852821207),(1644,986399382491603098),(1647,139104597410001),(1652,12619041175976788246600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186e5228a8f0f55 0x127450080f90f45 0x192e00689f28c43 0x19365d284f515c1) (w 0x1ffa2fac4f50be9 0x4c4464465790a2 0x230c28346598fae 0x140c27f86fa8cb7)) (q (w 0x1a1e35483588ce3 0x18e22f7c5ef0045 0x225234cc5470a86 0x40c42e469d9952) (w 0x1cc0bf46b1915e 0x1b360a0885482ff 0x5f20bfc38d02fd 0x178a075c0eb0716))) (q (q (w 0xc9431f46ef8afa 0x5ee552817a8df7 0x24aa228c4510fb5 0x1cc2219c433064a) (w 0x1c360068009001e 0x1c6615e84590be1 0x1cee47d84f3118d 0x19da39ec0dd12f1)) (q (w 0x1bc20a1c143028a 0x6843e4414588aa 0x1d3627a87c888ab 0x1c823b3c151101d) (w 0x6ac3c146878d0e 0xe0c40147918342 0x1ad41d7438383fa 0x22144b087fe875f)))) (q (q (q (w 0x1e440da87848f4f 0x1e460d08b0e836b 0x19323d7c19d0fa1 0x69c3d5464d8342) (w 0x6f43d147c3835a 0x25241d747cd835a 0x2440d43af801e 0x1c32400c00f001a)) (q (w 0xef240ac2a3055e 0x14da40dc1cd0546 0x1dc2e44841881a 0x1e9c4674851825a) (w 0x206e1c2881a8f4f 0x216e4428141119d 0x2542439c3df0961 0x252a004c00d0012))) (q (q (w 0x1e1c43a400d87be 0x2c3c48d87ce8f0f 0x22de0f585a8915f 0x18823f1c0950fc5) (w 0xaa440a462185fa 0xd6e28b835a902b 0x1d0a45ec1fd1281 0x227c32d47438a8a)) (q (w 0x9ce0d082728cb7 0xd6a0f2c1e5145d 0x6842fa435b8c46 0x45e0db81168beb) (w 0x134223cc38d08f1 0x68c3c148bf970a 0x242e58987a291d7 0x24b63fc819b0fad))))) (q (q (q (q (w 0x23aa486c90d0a65 0x2272475c90b0336 0x143429949318b0e 0x23dc2e188ee9283) (w 0x23ec2e188f2928b 0x1e543d787f092a3 0x170c43d41b5836a 0x170c3ea47af90fa)) (q (w 0x170c46349598fa6 0x24b43dc495f918a 0x169c13a842a925b 0x25e623884e284eb) (w 0x1e124c8c36f173d 0x23ac48587c1035e 0x21fc2e0887a835f 0x235c2e088d291d7))) (q (q (w 0x114c27689469217 0x26fe27a88cc935b 0x274e2eb8a050fdd 0x23c24efc1ab1599) (w 0x1fa24f6c8ff0b82 0x2da4f9c7c30f9a 0x1c2a05bc0bb02e6 0x1d9a0b9c7310b82)) (q (w 0x1fa40d087c9029a 0x13b45ac415782ae 0x1d9e27584e908a6 0x28b607281c70255) (w 0x5fc0be838b001d 0x39401e803f181a 0x115622a87e882ff 0x28a517c4670bfd)))) (q (q (q (w 0x1ccc39686ed1242 0x174c2e78b8a8147 0x222a051c0a30a5a 0xe84009474d8e9a) (w 0x6dc0d687c09473 0x139a22ac455036f 0x6b43fa4a3d8a2a 0x28fc0954a459122)) (q (w 0x291e0d68704947f 0x53622a8157029a 0x6020abca47101d 0x170c44942ed85da) (w 0x1a40304a479122 0x1c2c2e1801080c3 0x12fe19784be80d3 0x7dc0f68a590d11))) (q (q (w 0x2d0a0fbc1ef03d6 0x18246274689880e 0x26632e80988e17 0x10a232ec5ab184d) (w 0x14143e44a59949a 0xe940094a6d9136 0x212e42587f4951f 0x1812553c1df00b1)) (q (w 0x1d6a556c0d901b6 0x5440a64ab5835a 0x53c0ab414d88aa 0x2ade01f83e682a3) (w 0x198a0a2c45b0289 0x138255cc335071e 0xf8c29e4abf881a 0x142068a530a6e)))))) (q (q (q (q (q (w 0x28be3118a2e959b 0x11ea031c0630859 0x2b520b0c00b02c2 0x306c0fe826b14d6) (w 0x103c0b0447b8a1a 0x2b3e13f85a882c3 0x26c2122c6210489 0x2c52568c44306b6)) (q (w 0x18245104ad581de 0x186c42b4ad986ea 0x6a40cf878295bb 0x2b7e0a084da8f07) (w 0x224a571c91b0e36 0x222a573c8d5035a 0xa840094af1835a 0x2bc657887ee95f3))) (q (q (w 0x1fa2573cae70fed 0x66e3e487ab0336 0x245a57dc1a50f41 0x4a48bca5d01ea) (w 0x2bc44604b0b872e 0xc9c101830a9627 0x1fe03f8010963f 0xaca590c28f0f2d)) (q (w 0x2c9635182b38db6 0x2ca60d68b4d16dd 0x2dba57dc19f15f5 0x1fc258cc1ad1632) (w 0x115444687d1033e 0x270e4e181869663 0x19ca59bc2a10795 0x175c1a74b3d865a)))) (q (q (q (w 0x255e4ab8894967f 0x175c59f8bbb09b5 0x1ca44d187330d02 0x21f42df887e967f) (w 0x1e8c0d887c09683 0x4a0cdc19b15f6 0x8242fc41b1873a 0xf9410785668bf3)) (q (w 0x1f040d9878495f7 0x236c0d687fc8367 0x2d1e2d8882a9687 0xc5a0d9c7830365) (w 0xa0a18bc34f149e 0xc2c14280770402 0x1aa436b83b50316 0xe5c42747838dda))) (q (q (w 0x12925a4c897149f 0x9143f24b4b8e2a 0xa5c00942459402 0x31609b80c49403) (w 0x218a4e3c9c7094d 0x2d3645a87f50e8a 0x2d325a8c2830025 0x2d36431887b057a)) (q (w 0x1fea5a9c395008d 0xe944274b59874a 0x24541ae4b5b8ff6 0x1b946504b5d92c2) (w 0x2d9e097818896bf 0x33624080cd0de1 0x122624480c10de1 0x2c02378c4731629))))) (q (q (q (q (w 0x20ea133cb9104ce 0x19fc0c34b698b66 0x3040c34b6b8456 0x2d6a060c0f10242) (w 0x2f2078cb49035a 0xf4c2524b5b954a 0x2be057818296db 0x236203ec51900f9)) (q (w 0x2d62078c0f1136a 0x225c07887bb034a 0x62a078c84f149e 0x1d7430c4a4f8d52) (w 0x1a9433e8a428c33 0x2d6604987268ebb 0x2dc61ff83f915a5 0x1eaa1b8c21b06e1))) (q (q (w 0x273431e4b738346 0x163a5bac1550c12 0x2de615e8b77825e 0x5225bdc2bd0b1d) (w 0x116426f4b7d8e2a 0x2e06178866296ff 0x1ff21ddc3bb094d 0x1c6c26f4b839086)) (q (w 0x2e1604a80128e37 0x163a392c7251761 0x2d525c4c2bd0282 0x9ec0094b8b9352) (w 0x2e4e0478012971b 0x17fc2ec82eb075d 0x159429f822d0152 0x8b659a85790abe)))) (q (q (q (w 0x3641c7800b04d1 0x49456e438f85a6 0x2e5627684d895bb 0x30a24bac9750e21) (w 0x160c2f14b979402 0x2e762db8ca49733 0x1f425cfca670cc5 0x2e9644688770ee2)) (q (w 0x245a5d4c5c311a9 0xe2c17d4917834a 0x102c16482409757 0x94402a84190593) (w 0xd4c1a78adf09be 0x1d643ab86810e3e 0x2ba2128c1410be2 0x111c2f0440b834a))) (q (q (w 0x21401d80ba8833 0x9c61388412810b 0x9c4444839316a5 0x104e279852884e3) (w 0x11a17bc2f105ed 0xedc21640478362 0x38404d4889929a 0xb7e16f867481c3)) (q (w 0x200e0fe862b1005 0x26dc28b857b0efd 0x1dfe1128be48a2f 0x17741428569124d) (w 0xa421649278bc2 0x79a2b1c5630053 0x289c2ff8231091a 0x13725a9c61d0b0a))))))) (q (q (q (q (q (q (w 0x1cba2c8c6550b22 0x2eb622c871d138a 0x5521bcc6e506f1 0x14ca4eac52d13aa) (w 0xb9c5184baf84b2 0x484111801504ae 0x62c09183b50182 0xa1c1458b3c8447)) (q (w 0x205a12bc3b30762 0x10b2173c4350872 0x196426e443592d2 0x278c276850d1192) (w 0x67c3b849698d46 0x88e11183b09463 0x111459ec08b0869 0x1fba5d9c4450a66))) (q (q (w 0x2ede0a484a50d62 0x2ee6441832510dd 0x1b2a5d9cbb30025 0x2eee43487fb01e2) (w 0x2ef6464814110fd 0xd323e1c7c31119 0xb7636d877505ba 0x28260fc85b71411)) (q (w 0x12924c8c9a91321 0x2f2607c8bc59646 0x2f364e889bd06b9 0x10b422280a311b1) (w 0xc942e088ef07be 0x225c04580f11206 0x325c1d08869072e 0x9842cf824c912f)))) (q (q (q (w 0x85c030c28300c2 0x10b42f185e107be 0x111c15083db0856 0xe841ce889711fa) (w 0x1a2462c42178116 0x1eea130c14115d6 0x40c07a88bb0976 0xf641d0886904c2)) (q (w 0x232c2e0884f11de 0x1464606851511b2 0x3c44ff8367120a 0x13b44408a8f0ff6) (w 0xf6e0ca88ba84c3 0x25844a980ef00ee 0x2a3c3fd80f11236 0x1a2655289b28b3f))) (q (q (w 0x22ec5aa88511775 0x167c465840d0d12 0x23bc48983a110d2 0x1704372884f11ee) (w 0x3c413083b30b7e 0x9864408a8f0ff6 0x114c1e989c7030d 0x13a4271842f025a)) (q (w 0x10342df88f689c7 0x21a408184e310a3 0x2a3c3fd80f10742 0x772271c2610026) (w 0x23c049872710a2 0x138e13084e3109e 0x77454d81c516b1 0x23dc477840d07be))))) (q (q (q (q (w 0x22ec2df85c1109e 0x240a130c26109c6 0x138e19287bb1902 0x225e1da88518646) (w 0x21a42cf89130dca 0x170442788ef0742 0x984465888101e2 0x167e49c88d884c3)) (q (w 0x232a477c36103e5 0x1fec09681410ed2 0x244c22b4939951e 0x10b222bca8f0ff6) (w 0x115c46c844516da 0x24e45aa86a5138a 0x85c04588bb0206 0x21a42e985bf11ee))) (q (q (w 0xa3c427879d0742 0x2a3c3fd80f104c2 0xc403042179102 0x28ac20c842b085a) (w 0x111c1d082a10116 0x85c47e80130063 0x3bc08183da80c3 0x15e431f890284c3)) (q (w 0x8041edc5610ad2 0x248433e88510616 0x3c4130818b0d4a 0x23f44a28a8f0ff6) (w 0x3c444b44578a7e 0xf4c25288ba912f 0xc2c10085670b76 0x9844dc89cb10a2)))) (q (q (q (w 0x19ca46cca8f0ff6 0xc241b086d516d6 0xa1c42881e50762 0x2364372858b112e) (w 0x1ec03c894504c2 0x20b447288a908ae 0x14fc54787fb01e2 0x3fc115818884c3)) (q (w 0x14fc1ed894488af 0x1aa422b878287b7 0xa1c1b0876d0ce6 0x21441da83b107b6) (w 0x20b447288a90b16 0x21a454787fb01e2 0x16ec45d43db8742 0x1b944898bbb128a))) (q (q (w 0x1dc13f828107b6 0x4c1d0886904c2 0x23f44408a8f0a7e 0x986030879d042e) (w 0x24142d583670ca9 0x13b428a847f184e 0x10343ec84e919b2 0x624465812d025e)) (q (w 0x2a3c3fd80f112c2 0x1b9c3ba86e51226 0x22ec49787ba87b7 0x21a4081845781ea) (w 0x24e442781870742 0x1b9448983db00ee 0xf6e54787fb01e2 0x1f6620882490b51)))))) (q (q (q (q (q (w 0x3c40c38b5508ad 0xe844348a8f0ff6 0x245c1958cba88af 0x2fc259866b0f76) (w 0x239445483e10e4e 0x2a3c3fd80f1105a 0x1c9e08184a48657 0x1f64195882d9176)) (q (w 0x21a454787fb07a2 0x115c35289c50742 0xa0a195c3d31272 0x155c44b82851266) (w 0xe84434853d0aba 0xcac1eb882c8aaf 0x2a3c3fd83d30aae 0x1a944e283a110d2))) (q (q (w 0x167a195c93908ae 0x155e21684310886 0x115c48987290656 0x213c1d088690b16) (w 0x1fec078807b00f2 0xcae49c83db151e 0x115e54785570ff5 0x21a435289c50e4d)) (q (w 0x1ca422b83d30742 0x1fec49c81891226 0x24122abc0f1151e 0x245c1ae835f168e) (w 0xf4425987bb0646 0x115c2ab88bb07ae 0x1ca41ed83a110d2 0x1e7419581891226)))) (q (q (q (w 0x24e410b88fd00c2 0x2a3c3fd888104c2 0x169a030c01301e2 0xcae2d882390846) (w 0xd9c1ae8a5d09c5 0x9fc434832b120a 0x18400983a104f6 0x1fec078826107b6)) (q (w 0x85c47e8881151e 0xc1c1a483b080c3 0x2d22078c21b0442 0xf24530406180c2) (w 0x85e21f8a4d14ce 0x1c3a130c40d0605 0x8d44c1427f81a6 0x103448742358472))) (q (q (w 0x280a195c0770607 0x25a1a4c32301ea 0x2a8a1edc323034a 0x2ba202c12b080a) (w 0x253454940af8162 0x115e0e980bc8163 0x138e08189c70d95 0x1f0a2abc2970d69)) (q (w 0x1ecc3f8855d834a 0x26742d0459f93e6 0xe84426470f8766 0x10b42988a108e4f) (w 0x195e32b87f08a63 0x293a121c2430025 0x3e4252479d80ee 0x26c401683d08f77))))) (q (q (q (q (w 0x1f0e4c88b0e805b 0x26da3fdc29d0025 0x110c4a0853301e6 0x2b7c2f485a0905b) (w 0x278c3ba834f0b43 0x25840a086a30db6 0x22c216484d89e6 0x128622984a090a3)) (q (w 0xf7c23a81130959 0xf3c23283dc90d3 0x16162c285e288cb 0x4a440c4951219) (w 0x11ac2ff48978126 0x28f459848a98c46 0x16e622985b89177 0x232e154833d0779))) (q (q (w 0x1f243f4819d0f19 0x18742fd41b38366 0x157608f855c91b3 0x2eca0e9c1d31195) (w 0x6941a441d583aa 0x232e5e78b328693 0x1dfa35fc1e30d7d 0xca45e445438a86)) (q (w 0x2c61e780b08eff 0x2eda066c3c30199 0xf0c0a248f7893a 0xe3e175838e828b) (w 0x129a116ca610459 0x2f8c25148fd87a6 0x1f9653187e49207 0x24363f48c530fe1)))) (q (q (q (w 0x1f1a499c1370fa1 0x13b428284e91356 0x54c35a493989aa 0x26462be802a928b) (w 0x26761b38b2512c5 0x27fe3d880f510b9 0x280e3d483311105 0x18120b2ca5102c9)) (q (w 0x2262168c47505a2 0x1f943fe4a4f9686 0x298e5dc885494a3 0x219c44a832511fd) (w 0x2a41358b649527 0x2d0e192835c964b 0x22345a4c367122d 0x1f1c1ba888496b3))) (q (q (w 0x18941bf49fb93f6 0x1efc1bc890096cb 0x155e14d855696d7 0x9e613c85590bc5) (w 0x29da12fc36704bd 0x2b4c20689b11512 0x1dd45e385a68ab3 0x7e4279872b0496)) (q (w 0x854303889b0826 0x17fc4c283a10b3e 0xb3c1d181130632 0x11d4003839b10d2) (w 0xd4a10ac88b111a 0x116415e84df134e 0xc344e084a68497 0x13cc530889a8633)))))))) (q (q (q (q (q (q (q (w 0x170444843a389da 0x170447944a7912a 0x241253bc90110d3 0xd441a98367057a) (w 0x218c08187f4920b 0x1dee3bd80129767 0x16125dbca8f0b3d 0x3644c245858536)) (q (w 0x2a5c2ff4bb981b6 0xf425ddc62502a6 0x2eec35a8949174e 0x14412786be8d6b) (w 0x1d22028c34f069a 0x18e1eb8a4d00c6 0x2eee14a82990ea9 0x4a5e3c3970b3d))) (q (q (w 0x17045904bcf8fc6 0x10f459e89109643 0xe844334b3d936e 0x2f561fc89b697a3) (w 0x1fd4098868709b9 0x8e2343c8c50fa6 0x110c5d8842d171a 0xd625eccbd50a1a)) (q (w 0x1f5c46487f912d2 0x146427686870b82 0x101c48880a50a1a 0x10f421680770852) (w 0x1a1e5ec8bd5136e 0x29434389b5035d 0x24444db8b3d087a 0x29628c8bd517b2)))) (q (q (q (w 0x224c4328a5711f1 0x4c42eb87c6835f 0x61a098ca0510ea 0x297c319443d9796) (w 0x175e3a986db14ea 0x1a1e44c8a5d0f79 0x25a63d883231115 0x281644581a90f25)) (q (w 0x11a2366c6cd10b9 0x67c3eb44698536 0x1bcc3464a578ff2 0xb8401a80e307aa) (w 0x1a4c0908123090a 0x62c58886a5019e 0x643498122806b 0x25c0c580350d4a))) (q (q (w 0x2e0200cc32901ea 0x29345cc403585ea 0x14e455642e187a2 0x226430d8c1c85eb) (w 0x146c11b44858f7a 0x217c2c787f0846f 0x14bc5b883d08c37 0x297e1ce886e8de7)) (q (w 0x18fa588c6a91236 0x1ccc3b6852d0b9e 0x4c44c8add1622 0x10c434e889a8b9f) (w 0x14b4209863f0b9e 0x226458887330eda 0x3d4292855d15ba 0x51a2e7c7ab10ae))))) (q (q (q (q (w 0xc2c4e8801d0096 0x1b5c4bb81870182 0x18f43b686a90d2e 0x260c44d86090e7e) (w 0x2034443852d0862 0x1a7607a85250aba 0x3d436b89d114bd 0x1e340ee86c48e7f)) (q (w 0x22544ae840d041a 0x10c427685690d3a 0x1db429685290c7e 0x173c445873f0e66) (w 0x157456e88571132 0x12222aec7ab0a4a 0x157400945cf87e2 0x424086880e8abb))) (q (q (w 0x1cfe0d8886e8d3b 0x203a4aecb8f06a1 0x225c545805f029e 0x11dc5c9880e94bf) (w 0x142a52fc89714be 0x11dc54544c7898e 0x2c4644b8b93101e 0x2cf659889b50335)) (q (w 0x1564285865d0321 0x129c294888d1302 0x1a8c48987750e52 0x251c2768b3d16ce) (w 0x203c23b815f10de 0x297c3e48b1100be 0x1fa426a889700ee 0x2a2a02fc5491522)))) (q (q (q (w 0x2954407847705ea 0x225c02f88910a72 0x187c13d82e080bf 0x181c3d586e11132) (w 0x5040c686a51242 0x1dc02f888b10de 0x6c425380130fd2 0x135c08985ff10ae)) (q (w 0x11d407781110d3a 0xe8a089c897101e 0x2acc4468529155e 0xf5c0d184a70323) (w 0x22c009427b895a 0x1ca413d878d0747 0x11d403b818d1226 0x222c0a08897101e))) (q (q (w 0x6363d5886f00be 0x17fc26986450429 0x126c5598475059e 0x215c16780df0bfe) (w 0xf5c3d5818d01ea 0x11d408984ad084e 0x24bc02f8897101e 0x2252089c1b113b2)) (q (w 0x244c21d87290322 0x22340df8189161a 0xfe4559878d0fd2 0x4b425680950116) (w 0x203c08980db01a6 0x222c44b8077011e 0x133a089c01300be 0x63630e8c811576)))))) (q (q (q (q (q (w 0x6463c689b516e5 0x6940d489b50f01 0x2eb456f41918322 0x10440e2421588b2) (w 0x4b43b4888a838b 0x1b2c0c3891b00ee 0x1824319427b8206 0x10dc42983d087af)) (q (w 0x9ee13d886e886f 0x11ac3838513128d 0x137a21dc3cf0ed2 0x170c3da449b8282) (w 0x24d445944cf8f6e 0x151c2a088c311ca 0x150650287ee89a7 0x15661ae89151235))) (q (q (w 0x1efc3ff885b15d1 0xbe013802e8c8b 0x138a32eca4d1761 0x15d2383c3d300ee) (w 0x15d638b89cb0dda 0x22ce2e685d31915 0x1ff2472c99906b9 0xa3c4494935951e)) (q (w 0x252439149818f32 0x176c01449d98012 0xa61ef8cd70b76 0x2a8a502c23b06a5) (w 0x214e55285c510a6 0x246a52aca8f1489 0x1ae41764a5f81ea 0xe1400742ed85a6)))) (q (q (q (w 0x1c7c26c400f8702 0x2abe2df88f89523 0x62c0c3807b0455 0x1861ce80609623) (w 0x1052130c2611081 0x184427484180e2 0x213e194830a80c3 0x9042d786c30e8d)) (q (w 0x12403785930483 0x16be0b6865504a6 0x94c024806f0591 0x278c0b6835109ba) (w 0x2d1a024c69b0db6 0x24c217406f8626 0x1ba0b6c40d07c2 0xf6423f425386be))) (q (q (w 0x12941dc852c8593 0x1a9448989c50e52 0x13f4173852c8773 0xd9c37589d7132e) (w 0x106c12042e79942 0x97c26e825500aa 0x90665086e51346 0x20f212ac45904a1)) (q (w 0xe421f0c3950742 0x4dc3e443918bb2 0x1b0e51c8adc89fb 0x28aa031c3cf00c5) (w 0x56c03047478542 0x13bc278881682b7 0x1ecc1d287cc907b 0x148403047a58f4a))))) (q (q (q (q (w 0xace15980608a43 0x139a392c50d0e49 0x110c5d747cd8a1a 0x28ae221842a93af) (w 0x20aa302c60500c1 0x13b4571482b9852 0x261403045d78bae 0xaae55982aa930b)) (q (w 0x224c5b9c5bf1129 0x2e3e1508bae9703 0x16464f187750b21 0x2eea3d2c7a50f55) (w 0xa6614a8299156a 0x2ad63cb81a91121 0x1fa43ff89730fcd 0x96e12d874292e7))) (q (q (w 0xbce17982f100b1 0x1e063c281a50f01 0x1e040dc81a90f45 0x1e060a08b9a8373) (w 0x2e66619862715e5 0x88415e831d00a1 0x11c623880609737 0x182165c2cb00c1)) (q (w 0x189403046278c4e 0x17f62fe80608c4b 0x1822fdc5fb00c1 0x14e403045ff8bfe) (w 0x14fe2f3853e8a73 0x18230ec61d00c1 0x119c03046238c46 0x11ae235806088cf)))) (q (q (q (w 0x182237c46f00c1 0x11d4030447788ee 0xb562f382d488eb 0x18230fc61f00c1) (w 0x2a6403042cf859e 0x29e62f38a789533 0x29aa29ec5e70a79 0x2d8c0304a6b8bce)) (q (w 0xd6e1ad806096c7 0x1825ddcc3900c1 0x2240304ba7974e 0x2f2e63580608113) (w 0x306a5eac5e718c9 0x7040304bd98bce 0x15de2bb80608383 0x182291c52300c1))) (q (q (w 0x277403046fd8dfa 0x22f62f388bc93bb 0x1823f0c7e100c1 0x179c3174bdd987a) (w 0x289e51380608c5f 0x182284c50900c1 0x28ec030405380a6 0x2a605480609477)) (q (w 0x1821d6c3ad00c1 0x43c030415d82ba 0x2bce5798060821f 0x1821fec3fd00c1) (w 0x7dc0304a2f945e 0x2b362f38acc83ef 0x58223dc5e708f5 0x2ab403041618bce))))))) (q (q (q (q (q (q (w 0x25e64bc8060955b 0x18259fcb3f00c1 0x236403043af875e 0x2d4e5a9806091b3) (w 0x182454c8a900c1 0x2c940304bdf9982 0x2ee65dc8060964b 0x24125b2cb6500c1)) (q (w 0xb4403049058bce 0x1ad635a806085a3 0x1824cec99d00c1 0x8dc030485390a6) (w 0x6360c68060846f 0x18217ac2f500c1 0x17c0304437886e 0x134e2f384d280bf))) (q (q (w 0x1822f3cad100c1 0x44c030443b8876 0x1865cc80608227 0x21fa04dc4c70135) (w 0x26fc46d44c792ae 0x2b461928ad8937f 0x1b9456cc9b913a1 0x17ce2f988c69733)) (q (w 0x2f8643285bf10cd 0x2f963ea81a10fed 0x17fa5f3c5c110c5 0x2b1c5464bed81b2) (w 0x2b1e0e883890cc6 0x97a5f7c35f0761 0x19425fac2850b56 0xd9c65085cd8b9a)))) (q (q (q (w 0x198c1aa82d297fb 0x298c073435582a6 0x3006441887717ff 0x2e5e53385b7172d) (w 0xb02602c7770025 0x2245cb8665149a 0x113466140898b6e 0x301e32085de889b)) (q (w 0x177c5cb86410669 0x16dc5cb866504c6 0x16dc04c8bd88c83 0x22432088bd04c6) (w 0x19065478b308133 0x100c2f282631179 0x16dc552849307a2 0xcd60fe8a6b066a))) (q (q (w 0x100e0fe837d0c5d 0xa962db82a51055 0xf422f2ca8f037d 0x16dc330862301e6) (w 0x2cf219ac3350132 0xcd41c68387151e 0x13c4f0808c866b 0xe4320404f8332)) (q (w 0x160c226408d866a 0x11346068b9c889b 0xe404685e50b6e 0x13e19a804f066a) (w 0x7e441d8297142d 0xcd65008478811b 0x1f9a152c3870549 0x1f1c43a88770c9a))))) (q (q (q (q (w 0x17821c3c2fd008e 0xa5c25a8c0719be 0x2e92226c5b70026 0x13f444544799232) (w 0x19942248610896b 0x2e442ec853f168e 0x21da224c5b7011a 0x197c27685170a56)) (q (w 0x24844cb863b0c0e 0x21bc1d886e90dd6 0x177c2b4888314c6 0x160e49988c089fb) (w 0x1b644cb8a750a56 0x6ea308c6e50dd6 0x222c3e4852b026e 0x6ee30883b1174a))) (q (q (w 0x114419281371199 0x1ccc3408a75096a 0xbf40dd89190a56 0x10c427e84ed0a2e) (w 0x22f41af82630582 0x26419a84490806 0x16dc02782a5089a 0x11342248bd905fa)) (q (w 0xcd404c85b705fa 0x6ee1928924826f 0x2cfa201c2591649 0x293429583a50c46) (w 0x23344df84498026 0x1122226c4310fb6 0x11340dd888b0e9a 0xa9419a804f0132)))) (q (q (q (w 0x178421885df0ad2 0x2232224c1370b6e 0x15a422488db0376 0xa9402785b70bbe) (w 0x16dc16087e08893 0x112459282c1954a 0x2e1a224ca01026e 0x6c444181bb1402)) (q (w 0x1cfc224804f0b6e 0x100a224c449054a 0x11243f0840384c6 0x266a224c1370b6e) (w 0x298c2f083b10862 0x16dc43788770806 0x12d21bec26306fa 0x1a04490834f0df6))) (q (q (w 0x14ac399872d089a 0x13c15284ed06fa 0x123c2ff82b50862 0x178428f85df0ad2) (w 0x197c6668263066a 0x112430380990b6e 0x186a201c2fd026e 0x100c48c8583151e)) (q (w 0xad45048853008e 0x98c28f848f0bfe 0x13b419a809906fa 0x181c66685b70cbe) (w 0x13c15281370892 0xb0432f404f85fa 0x1124303804f0b6e 0x15c592404f826e)))))) (q (q (q (q (q (w 0x15c28b8c0480af 0x15e5008137009e 0x19941318ac50bc1 0x13c2db8b6300ae) (w 0x29f4602404f826e 0x4dc3f089b7158a 0xd7c33286610932 0x126428f85b7009e)) (q (w 0x13c1af86650cc2 0x13e2db8099066a 0x1aac1b685ad0ca9 0x941ea86ff0d5e) (w 0xc1a02bc21f07da 0x291209bc3091582 0x66441688d3074a 0xa9664087b484c7))) (q (q (w 0xb06192832311e2 0x218a131c3a904c5 0xb0616083078742 0x23143768bef173d) (w 0xcd629689d50e66 0x21ec5a681d71789 0x161450a837b074a 0x13c07c83350862)) (q (w 0xb0446c83a110c6 0x22d4314848d11a6 0x325c1708abb0f6a 0x14ec12c8a0f1902) (w 0x1fd2160c01304c6 0x2f7219ac0f5074a 0xcd418489d1056a 0xc1c43d80130a76)))) (q (q (q (w 0x265c29484ed06f6 0xed437286eb1372 0xa6c50a828504c6 0xe444882c1052e) (w 0xc8c18342638026 0x4c22580391122 0x98c55d88d28073 0xe6152844b0072)) (q (w 0x3ca131c5c310c5 0x962160cc0d0a2a 0x6d659881b5055e 0x6fc1e88af9141d) (w 0x6d60da851b1616 0xc1e22c89e702a9 0x28ea19ac7cd1175 0x148c2908aad01aa))) (q (q (w 0xdf617582d486f7 0x1d5a1f6c98f07ad 0x11644cf440398fe 0x113626088da8893) (w 0x2352247c3250761 0x12d62df88fb1166 0x226a260c6091465 0x123a27ec9fb1542)) (q (w 0x26e4334451798a2 0x147e19280a28a37 0x128c291c9cd0c7d 0x246c0a0871a8b07) (w 0x16b65d488d28b0b 0x21ba2dbc1ad1129 0x231227ec4fd13f6 0x128a308c8c90b82))))) (q (q (q (q (w 0x15743f444c5898a 0x18a61ce88708abb 0x12ae25584b31295 0x17fa317c0f9109d) (w 0x245458746418c0e 0x67c0818a310ccb 0x1aae54787f0833f 0x217a38dc4531309)) (q (w 0xccc10080f71386 0x22c410585710f66 0x2a8c64081410636 0x2cd46668853036a) (w 0x16fc54788d70fe2 0x2354460861d0152 0x17e41a0433390ee 0x132c1fc8013072e))) (q (q (w 0xab40ef838e8997 0xcfc640849716a6 0x235c55185d907a2 0x4c2df8a8f072e) (w 0xbc41a384cb11aa 0x22340cf86aa855b 0x299c3e884cb0672 0xab405483330a2a)) (q (w 0xab61a3831b10be 0x14ec2fd873d0bf9 0xab630e8347055a 0x107409085cf0245) (w 0x2dd456387fe85e3 0x18dc2998443021e 0x2eba199c1d1093a 0x43c009843f053e)))) (q (q (q (w 0x2a8c28c87ff16ea 0x1732199c1d10666 0x19243f4897306ce 0xce63f387790dd2) (w 0xe544da82450665 0x182424e81b10672 0x2acc3f643338ff2 0x13ec32b87c10666)) (q (w 0xce2199c64909aa 0xf8c3828161072e 0x7743f1842f1536 0x182419987ef081a) (w 0x17043fa89f709da 0x24c20b0c7f90026 0x1faa199c89d0206 0x161c0818339874a))) (q (q (w 0xaf42f887570e2a 0x2b6a1a3c3c3078a 0x2974205838f8696 0xd2c1d8440b8646) (w 0x26d445081ad16aa 0x221c20587ad15b6 0x289c24a83f68697 0xc944558579166a)) (q (w 0x1aa436b834b0636 0x40c2c387170dda 0x16341a38a8f0fd6 0x4c4388b0b110e) (w 0x18fc455434b8362 0x1a9464b85431242 0x25dc3c782b7050e 0x1dc04583db0692))))))))) (q (q (q (q (q (q (q (q (w 0x15242e383c71022 0x24bc3d683230026 0x6c4438834b113a 0x1f2a1a4cb0b110e) (w 0x77c096812f04d2 0x125c2188447165a 0x252c216841f0926 0xf7c45083490952)) (q (w 0x3d42c2889f030a 0x1eb40d283c30782 0x21c41a5889d125e 0x2acc58588870362) (w 0x4c19c834b113a 0xe741ae88708693 0xf1e1cb88868697 0xed4247828504a5))) (q (q (w 0x1b40dd4253864a 0xc4c2b4835f181a 0x1b62d885df00de 0x1be1e183c514c9) (w 0xf7c206852f14b1 0x94444e889f07b7 0xf1421b82bd068e 0x18a41a488a50786)) (q (w 0xf0c1e0849a8693 0x167c27980c6878b 0x24bc55988ad1142 0x31e1e183c11552) (w 0x20fa1a4c349107d 0xd261a487eb074a 0x10344a387490a25 0x254c44f43c188e2)))) (q (q (q (w 0x4b41ce876910e2 0xefc271818700ee 0x29321dfc1030786 0x1034106866d0876) (w 0xe7443883c5113e 0xa7c4eb43c38fd6 0x6a40d588871142 0x6641e1808b0f1e)) (q (w 0x1c4435489e3077e 0x1fac08189310e2e 0xa7e44e8349074a 0xefe2388aa5128d) (w 0xe5c1df80c7113d 0xa1411c88ac818f 0x1e3c0d483b50696 0xf1439086ed0062))) (q (q (w 0x8e643888870fd6 0x2a740b180d312e1 0x11c41e08a8b128e 0x31c11c889f0697) (w 0xa7c1d28397073a 0x1034567820c818f 0xa7e1e283388473 0x1c7c11c83bf913e)) (q (w 0x31c29e806f0eae 0x281211cc6290692 0x103427085a9025a 0x10fc14f889f0787) (w 0x1d643ab86810e3e 0xe7443882bd00de 0xd24063853d0472 0xe7441f40c7907e))))) (q (q (q (q (w 0x22ac19283c68473 0xf1a1e2cc81018e 0x31c1e287ad0646 0x170c45240c7907e) (w 0x31e1a488a3018e 0x11c42068b7114d1 0x65e04981968693 0x20fc19cc3330671)) (q (w 0x229c2e088a2878b 0x11dc54543c7818e 0x279419943f785ea 0x35444f8b15053e) (w 0x278c14f441f9516 0x11dc199889f0e22 0x1812199c83f08ea 0xe943f58333083e))) (q (q (w 0x1f6455e86e305ea 0xf1c41f806f0a72 0x229c2df88a50eae 0x1be41f8629018e) (w 0x24c1f18a53077d 0xd1c44e4333914a 0x1b8c04784111536 0x21c42df88a50666)) (q (w 0x20fc06388a70472 0x8e6037871f078e 0xcce03787150789 0x21c43f581a714bd) (w 0x4443d6889f1142 0x12ac5298ab3073a 0x1bc33f883f032a 0xd1e1e3833307be)))) (q (q (q (w 0x1e3c4ef8ab31141 0xd1c04a808b0fd6 0x265c41f80c7114e 0x12c204ac33300de) (w 0xf7c04a853f192e 0xf1c06382390666 0x227c1bd8338812b 0x1bc38f8715053e)) (q (w 0x2541ce88710a72 0x1be17e883f078e 0x229c03785bf1149 0xe8442c406f818e) (w 0x2f7a037c83f00de 0x12bc4a5409588d6 0x83c00940c787be 0x61c48a83b08473))) (q (q (w 0xcce48f8188853f 0x18fc31e860d0a85 0x13a40ee81628673 0xefe23a8ad6868f) (w 0x61a1e2c40d1531 0x68c3f443c795ea 0x107e0dc87ab0f1a 0x1ea224dc141078d)) (q (w 0x1bb408a83b51496 0x2d5a24ec4130e66 0x12be03784f109de 0x219c47f8b4310fd) (w 0x2c6a258c901112a 0x132e446888b09e6 0x2bca270c3ad1201 0x2a6a030c0610c4a)))))) (q (q (q (q (q (w 0x12f443944fb882a 0x235c070879a8a5f 0x1fe449681a1033a 0x28e443345438fae) (w 0x1736378844a8b0f 0x173e44a84c7122d 0x2a4a2efc7f9072e 0x2d5451888b9097a)) (q (w 0x1b7c36c867f0dca 0xe5c44a8a571742 0x1fe409685df0f72 0xaf40a787d702b2) (w 0x17f6433815f10fe 0x2bb2302cb551171 0x8ec5a7835300ee 0x251c2a185110b52))) (q (q (w 0x4b42258bdb081a 0x5643fc814f01b6 0x219c0af887f057a 0x14ea2a1c53d1472) (w 0x183606c85210de6 0x67446b809b0f35 0x1f5c3fc892d0342 0x1a6c3ba85ae833b)) (q (w 0x2d540d0c3c70d46 0xefc1b788b90206 0x1cdc28589010f36 0x1fe4069812d0a1a) (w 0x219c3eb815f10fe 0x251c27689111472 0x150c0ce844b01b6 0x235a1dfc159029e)))) (q (q (q (w 0x183445c45af95c2 0x13b41df85af16aa 0x150c0ce844b128e 0x36c0968a3910ce) (w 0xefe0a781590ff2 0x23fc44a84c7091d 0x53c0af8bb9072e 0xd422a1c3a110ce)) (q (w 0x24041b786510b26 0x1b6c3ba86e50a86 0x219c5aa86a31226 0x17fc1d088b90c0e) (w 0xbd447a8a130b9a 0x36c06c80d3025a 0x57c43f81590ff2 0x57e1df814f0fae))) (q (q (w 0x57c00983a10bf9 0x5660ac814f033a 0xecc1d88221073d 0x1fe20afc6ed0d02) (w 0x69c0734221951e 0x2acc47f88d70652 0x235a1cfc4ed0972 0x1fe40ce81a70a1e)) (q (w 0x12641cf83d0877f 0x1fe43dc85ff0c0e 0x28ec088810901aa 0x44623b815909ce) (w 0x225454583971425 0x1b5c35486ed0816 0x1ee429482210e66 0x11dc0ac84e709da))))) (q (q (q (q (w 0x219c08888b910fe 0x194a1cfc8d71902 0xad43ba85ff0c0e 0x40c58787c30d46) (w 0x2aec1cf436f86de 0x102e64087b8873f 0x139c1cf8a8f077e 0x2d6a1cfc47702b2)) (q (w 0xcf440a870d00e6 0x17fa25cc1cd066e 0x1fec1de45439672 0x3542a183810b5f) (w 0x39401f84b9080a 0x155402b41cd839a 0x248431784a50c7e 0x185436b89cb0eea))) (q (q (w 0x1ca4395872d0c26 0xca429480e70e66 0x13b44718829077e 0x15e03787f90206) (w 0x129403d82cd17e1 0x272c5058b550d96 0x1ccc3948a8b0d52 0x7343cd81ab0a52)) (q (w 0x24041f480570f72 0x13b44148a3d0a26 0x21fc23b815909ce 0x22e43fc810311fe) (w 0x736037811111ae 0x1f5c0ce8ae1161d 0x139c27688d7039a 0x40c43f847702b2)))) (q (q (q (w 0x73608888b90ff2 0x1f5c0ce836f1201 0x21fc276850f0f9a 0x28f4480436f8ff2) (w 0x6b428b84c706ce 0xdbc46b81cd112a 0x56427384ed0ff2 0x44445c887f08ee)) (q (w 0x28f4263411191fe 0x219c44a84b10a2e 0x23fc29487330dda 0xe7c5478110839b) (w 0x4460d88a3910ce 0xdbe56d893f0c79 0xe7e3eb819d0f85 0x1c00584d70b29))) (q (q (w 0x112a1dfc15901ba 0x12c60ac80dd1516 0x12e651e8383098d 0x15c3dc81c90809) (w 0x143c10588d711fe 0x1fe202bc8b90a26 0x6b40e6439f873e 0x15c10588d7112a)) (q (w 0x21fc1cf85130a1e 0x1fe408184e709da 0x15e45c8a3910ce 0x1ce444a8a93053d) (w 0x200c1c184b9066a 0x40c02b8901147a 0xba400983a50ff2 0x28e4433837d05aa))))))) (q (q (q (q (q (q (w 0x135c06882b50962 0x2a2c29f80070016 0x22e408880dd02b2 0x40c5954057877e) (w 0x6ac4da88d681a3 0x11cc45c845301a2 0x3463cd83a50ff2 0x34445c88130f71)) (q (w 0x1fe408184530f36 0x34623988b9074a 0x22c3b488890895 0x56423680d1039b) (w 0xc642008a7e81a3 0xfa41ec83d5085a 0x112c50586ff07a2 0x1e43b4866f0a7e))) (q (q (w 0x1e6c068807700f6 0x44441480bf039a 0x1fe4081846d08a6 0x11cc45c8159074a) (w 0x21fa068cbd100de 0xe8443382bd073a 0x346009811101a2 0x7363b4870715a5)) (q (w 0x2a4c105851304fd 0x19f413fc9d10896 0x344545853f0dba 0x44443f82fd02b2) (w 0x1b4413f433581de 0x5640688a8b0a7e 0x3bc088887f05fa 0x164c3a0865484ff)))) (q (q (q (w 0x28f4480889506ce 0x1dd443f8a8b11ea 0xaf419a834d04fe 0x240444a83670222) (w 0x21fc0ac80d1147a 0x3d40d28bcc84ff 0x15c17782d4866b 0xc8c19a40578222)) (q (w 0x37c07287b905df 0x21fc088889504fe 0xbf402b8a8f0ff2 0x5640688a3d1202) (w 0x177a02bc013072e 0x19fc30240df8e72 0x2e8422586df0a5e 0x37c3dc8397112a))) (q (q (w 0x15c3eb819d0e72 0x14fc15e8a8f0ff2 0x4440ac80d11516 0xe742c3801310fe) (w 0x2c2c44a40578026 0xf4206fc1ad01a3 0x44628984e708da 0x5663c889a91741)) (q (w 0x67619e83370e19 0x244213fcb990ee1 0x2ef219aca13086e 0x2454365437d8726) (w 0x1f44804383891e 0xe7e1ce89108727 0xe7c21b839d1425 0x111421a81d8873f))))) (q (q (q (q (w 0x6940d188950f36 0xefe1cb833483b3 0x245c1ae835f0725 0x1b941df88950646) (w 0x1ee40ec8a5f1226 0xe7c5de887f1192 0x26d402b8a8f0ff2 0x18bc2aa801883b3)) (q (w 0x2acc47f88b90f76 0x1a9433e89c51576 0x1ee415581a30316 0x1dc045879b136a) (w 0x2a3c3fc833503b2 0x12542ff401982ce 0xb3c29989b108de 0xa7a0b3c01910ce))) (q (q (w 0x22e41b3833101ee 0x2aec559890111fe 0x22540d281670a32 0xe6c5de887f072a) (w 0x2a3c3fc801910ce 0x664da87b900ae 0x198c5de835f122d 0x1ee428c861d17ae)) (q (w 0x59e0e888950396 0x76643f8bbd1691 0x4c0b38901073a 0x1fe402b8a3910ce) (w 0x22540e587b9151e 0xd0a0b3c01903a2 0x7440e581671472 0xd9c27041678032)))) (q (q (q (w 0x2a1c33142cf86be 0x146449088ff0687 0x2404352835f059e 0x2ef40ec8a5f122e) (w 0x219c19181b110fe 0x1ee444a81671472 0x640cc81cb03a2 0x2a3c3fc80571192)) (q (w 0x2b8c0d8887e8033 0x28e443382ab09da 0x26d43dc879b0346 0x22e422c8a8f0ff2) (w 0x15c46480191566 0x4b4074826882cf 0x1aa42998be91362 0x22e40b381550e2e))) (q (q (w 0x2324005879b1566 0xaac3dc801900ae 0x219c54787f9136a 0x6c45de40e99472) (w 0xdf20b3c7f915d2 0x68e54787f900ae 0x68c18384ed0325 0x1aa40b381a5112a)) (q (w 0x1fe415581550e2e 0x28e443380e9151e 0x232400c89b50f72 0x2acc45c40e980ae) (w 0x2ef45e940e981d2 0xc8c0d8816790fe 0x6643dc81d1112a 0x219c4da82ab01d2)))))) (q (q (q (q (q (w 0x2a3c3fc80191472 0x255c53a401980ae 0x19641ce887f072e 0x15c54787f90032) (w 0x19640c386a30db6 0x2a3c3fc80570032 0x295c06840e98026 0x346547801901d2)) (q (w 0x40c45c84b70555 0x34654787f901a2 0x164435140e98b0e 0x746081829e8347) (w 0xe84433839d0b9d 0xefc3dc8659066a 0x3a402b87f9136a 0x74200cca8f0032))) (q (q (w 0x3a644a88671526 0xd3c39782b50e35 0x2a45eb835f10fe 0x253c27989010c3a) (w 0x1a8c36d88c909da 0x1ca429486a5138a 0x22e446b8b551226 0x235c02b80df03a3)) (q (w 0x1fe439388670032 0x3542a140df951e 0xf41c48a2d01ae 0x1620fdc1fb03a6) (w 0x104c27689010712 0x2d5448987290a52 0x19343eb879b0356 0x34c5588a2c80b3)))) (q (q (q (w 0xbec31286270a3a 0x7ec007870d0596 0x1f5c0e480e500b2 0x6446b80df0c9a) (w 0x1c9c43380571192 0x16654787f91172 0x28fc1de80d30c1d 0x1640fc881b070a)) (q (w 0x1f5c0e480e5000e 0x232400c88d70c9a 0x22e4393886700ae 0x12ba003ca8f0ff2) (w 0x18f4294841305c6 0x244c1f589210e52 0x2cbc596858f0d4a 0x18d202cc10316aa))) (q (q (w 0x17fc01f8499181a 0x5e406c80db16b6 0x1e6c15180730306 0x67400780590356) (w 0x1c18d833d066e 0x39447f88e30392 0x235c06f864d0fae 0x219c02b88c90032)) (q (w 0x2a3c3fc88b90e4e 0x2a4c0d68058800f 0x23fc43388e3112a 0x69c1948058801f) (w 0x23fc00780070f72 0x232447188b901be 0x235c54787f900ae 0x1e39388670032))))) (q (q (q (q (w 0x104c17183ef095d 0x1ca431e863f0a52 0x2c9c35289131242 0x1ee201fc187165a) (w 0xfc07a80db925e 0x232400c88d711fe 0x2a3c3fc88e300ae 0x37e003872710ce)) (q (w 0x219c06f832901b5 0x37e39388ff000e 0x69c3dc892f000d 0x6446b8a8f0ff2) (w 0x245c44a40df81be 0x2404054835f0712 0x1ca4294841309da 0x61c2fa89130fae))) (q (q (w 0x1ee20bcc1a701ea 0x1c06f8179097a 0x15c464872710ce 0x6446b8a8f0ff2) (w 0xe0378002800f 0x141a06fc06f0ced 0x1bc1e6417980de 0x72603786f8833b)) (q (w 0x1aba0fdc06f102d 0x1bc335426980de 0x4660378118859f 0x15b2166c06f0599) (w 0x1bc3b742fb80de 0x2b603780ac860f 0x8aa0f2c06f03c9 0x1bc338422b80de)))) (q (q (q (w 0x51e0378146866b 0x50a065c06f0195 0x1bc244414380de 0x88e037822286fb) (w 0x2c421c9c06f0cf1 0x1bc173439780de 0xe6e037883c85cf 0x14a2037c06f05e1)) (q (w 0x1a4c394812102d2 0x245c16386a51226 0x5a60d6832301ea 0x2c5423a8b930e61) (w 0x23c39842c7832a 0xc61ce803085e3 0xbca098c1850261 0x6440df41fd83fa))) (q (q (w 0x123455289f485e7 0x40c4e38b54873f 0x243c1cf83d0877f 0x23e207808f0856) (w 0x2f821cfca511219 0x1f521e6c9f70206 0x10c436943d58b7e 0x4a0e6c1cd0d96)) (q (w 0x2bdc45b408f811e 0x77404781ef011e 0x100623884e683bb 0x28d415f82cf03f5) (w 0xb441bd42bf8612 0x10161928b3a85a3 0x2cca207c4350a65 0x25f4650448988fe)))))))) (q (q (q (q (q (q (q (w 0x235c4da87b88933 0x22543fc81ad034a 0x2ae05583b28963 0x12e619180f502cd) (w 0x131e077819505b1 0x21fc15e81670b1e 0x13435f44d7977a 0x2a4c25c840a89c3)) (q (w 0x112a1d4c3a905fa 0x12e43dc853f0a5e 0xaf45de858f05b2 0xea41d8450790fe) (w 0x21fc53a86d90dca 0x1e4056451d977a 0x128c4c685288a5f 0x1b9437589cb132e))) (q (q (w 0x30400a81468a87 0xdf2060c04b0246 0x14b41f8801509e2 0x265c09181210a52) (w 0x2c9c02586d50d2a 0x3d40d380970612 0x5409f806e812f 0x61c4bb85290a5a)) (q (w 0x1a5433f89970246 0x2c6a00ac0f5034e 0xb1409f84f10bd2 0x1a3c36382cf033a) (w 0x30c24580e30d1a 0x48c09083f3002e 0x32a00bc2e3034e 0x7427883ef057e)))) (q (q (q (w 0x25dc294852d027e 0x1a5c4898733030e 0xc2c17180170d22 0x1dac36a86e10c7e) (w 0x69c07a8097002a 0x5e1d08910802b 0x772037c2cf0ce5 0x30e57f8097881a)) (q (w 0x47c29283a5178d 0x2c2c2f240e38026 0x11641dd411f8a4a 0x48629a85390e32) (w 0x9720a3c5b70ff1 0x43413885670a6a 0xcc15e8af101de 0xec107802314a6))) (q (q (w 0x38c3d28a3907c6 0xe743f382470a4a 0x676547811f0026 0x14d438c8b7d0ead) (w 0x1ac138802302ca 0xf4c1ef83a115e2 0x924038808f0822 0x1f9c0ce8705038a)) (q (w 0x4c22a8247073a 0x16a20b2c11f151e 0x1ac0a6886f0242 0x23c208810315e2) (w 0x55c138824900e2 0x47c1e983e307be 0x1ae0d68a8f08aa 0x14d415e825504e1))))) (q (q (q (q (w 0xcc2b3886f021a 0xec107839d02b6 0x714529815715e2 0x6b41f0802300d6) (w 0x149407187a502ca 0x2a3c08f80130b1a 0x1f9a019c11f0d8a 0x226a01dc86f035a)) (q (w 0x2eaa035c7ff035a 0x244a280350c5a 0xe2c05740358412 0x2912038c4550532) (w 0x27cc07680350b82 0x197a01ac455194e 0xaf45d386230b3a 0x52413840af856a))) (q (q (w 0x1c542e08a450b76 0xd343b486df15e2 0x10bc05983d302e2 0x156c1af803d174e) (w 0x197c331864b0b3a 0x27cc045819906fe 0x9f411d8455194e 0xe741d2803b015e)) (q (w 0x17ea057c3a10046 0x16741aa80dd05aa 0x12541bf865f015e 0xe9422a839d0742) (w 0x2bc01a8282815f 0x253460680ed00e2 0xe9425889f308aa 0xd622084470116)))) (q (q (q (w 0x6fc01e84470175 0xa6c0cc89f30a4a 0x149404581be80e3 0x13cc389407180e2) (w 0x37607a8b26815f 0x123a071c2bd0652 0xb5a086ca7512f6 0x21ba0a4c38b181a)) (q (w 0x6fa0a6c88b0282 0x13220abc2950526 0x2acc3d9416588e6 0x7162558194833b) (w 0x2fb20abc1570025 0x300c520424988ea 0x2914469425d89b6 0xee01d887684fb))) (q (q (w 0x2c2c4978ab30b3d 0x1ac46e4293951e 0x66c04d81b280d7 0x2e411980428137) (w 0x3443984043816a 0x2e60188012816b 0x12b2068c2990025 0xf8c0b7419b8952)) (q (w 0x2a3c5734005800a 0x34c0bd416f8a4a 0x472069c0e5145a 0x2532013c02700fe) (w 0x34c013812b01da 0xa4c1ca80b3017a 0x27bc19e82a9007a 0x6640b783850702)))))) (q (q (q (q (q (w 0x231c39d83ec80ff 0x1234059c4e70bfe 0x9c05b83ff07a2 0x219414982710d72) (w 0xddc43e835f072a 0x27bc154838911f6 0x9e0b783850702 0x9c06a80d70165)) (q (w 0x4ac64088f91672 0x1fc0bb817502e2 0x23ec4f7833d007a 0xe241c0838510fa) (w 0x9c40cc835f06ee 0x5bc1ca88650526 0x27bc19b85ae804f 0x9c0e9819900e6))) (q (q (w 0xabc509403d82de 0x9c0cc83bd053a 0x4a422b407382de 0xf40cc8183154a) (w 0x1cc19b89ef0546 0x1fe0b7802703a6 0x3b4093894d0179 0xcdc4f782a300fe)) (q (w 0x9c0e9819900e6 0x1fda013c03d02de 0x1edc0d3803d8732 0xf2013c16f004e) (w 0x5bc01387990356 0x2f941cc816e804f 0x2b845aa4027804e 0x10b41e98bc4807b)))) (q (q (q (w 0x7c06640738862 0x2f14397852d07d6 0x163c3a2804b0206 0x2b6c36a89970e2a) (w 0x9c1dc407f857a 0xfac29640b380ee 0xc3205bc307094a 0x244c4dc86cb003a)) (q (w 0x31742ff40bd8206 0x1ccc30386d701a7 0x48a06ac52901ce 0xf4c3dd40d7952a) (w 0x198c1af848e823b 0x1ccc30386ed024f 0x2c12094c52d126e 0x14b40d7863f0862))) (q (q (w 0x26e44cb86e50ec6 0x18dc17e89d10daa 0x224c01380a311ea 0x10c4296412b9616) (w 0x5c615e830c82df 0x5d64a98a2307ad 0x9420bbc5f90025 0x5e20bdc3bf0aa2)) (q (w 0x15744464183883a 0x1aa434b8222834f 0x2cb4399813d0dda 0x10c45da41ab8a5a) (w 0x74e59181548367 0x3065aa80c10d95 0x18fa119c8e50825 0x248434c42959242))))) (q (q (q (q (w 0x246c0a086a5007e 0xa76007810e8533 0xa8e3228b7510e9 0xa562b482950d49) (w 0x19f44e284050945 0x2bc44242a99242 0x13cc57140af90ea 0x4fc11142af88b2)) (q (w 0x1aa434b832315d2 0x21bc40488790dda 0x554248871710aa 0x1b9411142bf81ee) (w 0x26e409e86950cfe 0xaf44e88b270daa 0x222c42e88750646 0x3dc15f88191186))) (q (q (w 0x30fc38481fa8447 0xb160578876857f 0xb5610380df0d75 0x2e6a16bc9291181) (w 0xcde4e882e38756 0x2c3219ec3d31605 0x2f41664377825a 0x1a1465080ab0dca)) (q (w 0x3282166c367057a 0x1bb436b8681066e 0xdf641c8754866f 0x15a431f893f0cd1) (w 0xe162bc87468703 0x1fe20b8c10302e1 0x1fa43fe8a510146 0xe562eb86a28713)))) (q (q (q (w 0x23e21ccc1030921 0x21921cec8f10b86 0x212c5d981030b86 0x224c4aa887c874b) (w 0x22121d5c8c710ca 0xeee467886d12a6 0xef61b3810d0045 0x1f6a1ebcbe710cd)) (q (w 0xfc608184510532 0x1f3c4668325033d 0xf543eb43f390ba 0x3542dc872887ab) (w 0x1016570895281ab 0xc9402c441189e6 0xfac01280cc88a3 0x1294397830b0a5a))) (q (q (w 0x140409e89b9132e 0xa7c37286eb0aea 0xc941b38b430a2e 0xfac2408182819b) (w 0x24042df88fa8307 0x115e2df88d488ab 0x1fa41b284f5073d 0xe2c424439f8fe2)) (q (w 0x262c29444758c4a 0x12463ae86ca8917 0x43224ac69911cd 0xd9c53a44a986ca) (w 0x12ae44c886b120e 0x132615584b705b1 0x43226dc9b50f61 0x2acc16c455186ce))))))) (q (q (q (q (q (w 0x15764da87b68ab7 0x4a22b3c9b50f79 0x3d401f456d8862 0x233a01fc8e90f7e) (w 0x15bc3ac45878082 0x8fc078806e8adf 0x1b6c33e86e506a6 0xccc35186a51226)) (q (w 0x2c9c07f80fb12c2 0x164e49787a881e3 0x127e1ef849f01ea 0xed22cec8551106) (w 0x1ba421885691506 0x21dc15484c50b06 0x131616c81031106 0x131411189b50f51))) (q (q (w 0x298c2ce82d908b2 0x14fc51c886f10aa 0x3d43de44c59552 0x160e46d8b2d125e) (w 0x1754004825914e5 0x8c2e2857d009e 0x14fc01485bb19ae 0xa6064842c8013)) (q (w 0x95c25f836311dd 0x8a064c2cf01be 0x131400482d90732 0x280a004ca391552) (w 0x21dc27980e7125e 0x46212bc8831566 0x202443b825989e6 0x190c5ba44c585b2)))) (q (q (q (w 0xb6426289b51406 0x15240c2858d04ae 0xb1212bc8830c12 0x29c08187a9136a) (w 0x182429f859d05b2 0x2154531888504ae 0x28e4004886f1106 0x95e03b84c6814f)) (q (w 0x19fc4b0891b12a6 0x50443584ab0dbe 0x131e49787be898b 0x131c2a8892f0f55) (w 0x163a263c02301c6 0xef443682bd064a 0x5d444d43bd8282 0x5d616c83bd10ae))) (q (q (w 0x29c0a084c5098e 0x2522004c0091472 0x30ea053cb9d16ca 0x2d943a543bd8afa) (w 0x114c56a44c7973a 0x1e1c3e38b1b0bea 0x21dc1de84c70262 0xef642983df1566)) (q (w 0x21544f8804f0d69 0x214c07983bd074e 0xef6004818507be 0x21da2cec0f31819) (w 0xa6c13785e30ada 0x220c2ce84c70afa 0x26d40ed44c790aa 0x131c1c3882d03b7))))) (q (q (q (q (w 0xe9c42a8a630062 0x61443783bd1472 0x9ac56443878012 0x171452682f90d6a) (w 0x214c079843713e2 0xb2c5ee426b87be 0x1f6455e83af03ee 0x9ac29c8469105e)) (q (w 0xbe659788648597 0x11e41a8836507e1 0x2bac36d86e50b32 0x254c08186a31226) (w 0xa1c0af43bd8282 0xd9418a85990e66 0x1f520afcb190a52 0xc5643288d50c9a))) (q (q (w 0x1b9423c84f507e1 0xef64a983bd1226 0x1e243e284f502bd 0xb641de885f10c2) (w 0xef614d86ee82bf 0xe1c0a08b2f0045 0x2ec41e9826b05b2 0x61451c83a70596)) (q (w 0x57c18a43f18012 0x1c54250415f85b2 0x2c17686df0bfe 0x934032805b06a2) (w 0xf4c21282830476 0xd7c2c4820913e2 0x2e7411b865f075e 0x188c0af859d0292)))) (w 0xfc4221843f149a 0xb6401883870282 0x6141d382cb04d6 0x2dc0091472))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,1053969321028599943),(3,1080944732324888602),(4,41210956502041063803992331512851988511),(6,127008023150734),(7,337599988720117791765793691190697895649306),(8,1053922586415644778),(9,174),(10,164713282907300581937537245383196120678425),(11,16108011703),(12,131956496031856),(17,1490998),(19,128649974784033),(20,7674485095843878289434),(21,1044962122311000233),(22,123709286367367),(23,13959880839),(24,16174669969),(25,8671010151720326799393),(26,626468691981908588719017566241),(28,1139547610627752038),(29,8265006138415519318049),(30,29319845718407726342856730),(31,2810100807299434834927172881997329784052637722),(32,37783396492972694656450592),(33,515043508537341656271311437958),(34,1908948),(35,14362787926),(36,69288159443515199456957103638206169105),(39,139104395567159),(40,6368939089060312379133258705018920),(41,1049459124130234482),(43,131956093378672),(44,164715609117155299606522977349097404751898),(45,344406966280491766088739095039266397618207),(47,8670956108524597166144),(48,9150643533480057020530),(49,132505581199499),(52,1053968766440915078),(53,9298167925029865488417),(54,5132046387853694033956232042569760),(55,247603725516224686323537100806),(56,72844864969728566370246689),(57,351609730984460211494754639894),(62,1139534413400637597),(63,1282428977981055134433472318025219496625831967),(64,80274080784414),(65,37783396492972694723559456),(66,62870636662092568835793031),(67,127007552839815),(68,1139543211574141042),(70,75264524664630714949877933),(71,1794187),(72,27808651550416138681237526),(74,1121520566727778418),(75,129207382007942),(76,139104395944109),(77,8302021227051413110817),(81,4464621025926280839200),(82,139103657795805),(83,76473450443706896271777906),(84,1139547609687883890),(85,284745856294081232413839851546),(86,14351814606019314769930),(87,5111707018196643172748769666269206),(88,127007083077774),(89,86749061111011032009195535),(90,72543850833281343355224119),(91,67797768039999964398932169738355474454),(92,1974417),(94,124824800856404757194203143),(96,26127463994133792572641112112475806934302799896598),(97,129207382008016),(98,27808651491857247890653213),(99,127008694263950),(100,435581536260639390488881671462789463490566),(101,34456525915544701768908806),(102,1393961288191071237026515345867653634431639574),(104,58035080966592741019230241),(105,93700753977060328970051606),(106,480498808978236240255278244715874861965334),(107,13023653535211940134920),(109,131955824656408),(110,16926990841650492131721241),(111,1823976541990764550),(112,139103321661585),(113,299616248301339463385859964953),(115,4464634536726974890016),(116,41210936123061253803760776063729524762),(117,76472675473257231524511897),(120,655982928687447190461191453792585667787646144423154368526),(121,139104395935945),(131,13651113095330942828587),(133,4125806661722910743014263376384913609589063714),(134,299616248522722925113529073690),(135,131951999467550),(136,986398280094269587),(137,71032878373012853006155840),(138,37782510941170765541015584),(139,563003284097794077),(140,2332739578539458082276755456147488),(142,1540340479806595097),(143,9664471073),(144,4766938253766190357717882698653718),(146,1116992773347090489),(147,792358098703735967643838373920),(148,5131994359914743256596150453985312),(149,4746383463504526401776000793239574),(152,981886983817388059),(155,93702598165047054264844328),(161,14942272559708702466054),(162,2332724718724998253256490438705158),(163,8855301933377975492641),(165,309514329630138468605683433504),(166,8043645209524696244251),(168,4442323119933164259420824033566753),(169,139102986346675),(170,1540294300586926102),(171,1008903634921177121),(172,29318849468124207614500886),(173,1058472919313989746),(174,1058472919582457970),(176,8519206292509740666384859980562462),(178,1058466323385000083),(179,39881261899389527615064919489227513878),(180,29318849450099363610312729),(181,1080987069428400270),(182,1058466323385147527),(183,193528073035808),(184,93695994163116321102151711),(185,1080990364205138054),(186,343040186599876430277006086485673624469535),(187,136904701427881),(188,307039356319764441765379637276),(189,1282437145754741668977888429077720854991986714),(191,626446022704158281875865084041),(193,307039356319764441215959359516),(198,9335174019114646044786),(199,1139544862251368668),(200,1013415478938574879),(201,123709823385745),(202,127008022642830),(203,118209245266055),(205,118210788769934),(206,118207701319704),(207,26296534919090934823247901),(208,3200327095783662961285102984577254770002280465),(209,86745039725303814443991066),(211,5030619481231008661753662960197696),(213,136129065280577995821271562776847566708758),(215,792356587177400500631468638240),(216,187),(217,72846488039964288179699744),(218,9335137991967364071457),(219,711654509541597217),(220,711652313672458273),(221,36574286156377732552253472),(223,1008911880251637793),(224,15168348274),(226,127008022667406),(228,1824012830304206920),(230,319901815645798034866075435696049063452686),(232,338961118836927814842548535442753462722586),(233,34759975013187610843996182),(234,15100747921),(235,13959225359),(236,4868318102953192130084776423186457),(237,8301899612819043877008),(238,1058466873409618054),(242,247605841542286926641138581510),(243,16174973104),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(249,14905419600110310195234),(250,95117554827398),(251,74962293205176722878677106),(253,1747451636638908488),(254,8117400657879807271056),(255,194620672491619),(259,1324114368224616454),(261,136904701657289),(262,129207314808974),(264,14430044313),(265,123708615549073),(266,34760011924705550136696863),(267,1139543212648259793),(272,16107044894),(273,4422040718792915483330936995831833),(275,14430036121),(276,224307486441571),(277,14351832620417824284678),(278,42041886290876859221802490538449584326),(279,950361788171845811),(281,37782510941170765541081120),(282,1139543212648169641),(283,1139527816330846322),(284,15503515783),(288,170159794802573447013674270624883251871770),(289,15772000427),(290,963870386419859479),(291,1058472916629209118),(292,1098996516981465202),(293,284753715308100463677694885914),(294,1053944578930204810),(296,284758249185828961997027688479),(297,792358098593123057195991621664),(298,284758249185828964745806757919),(299,1040433774275518479),(300,2535585958705792232934540560318496),(301,277331515939561726011110653986),(302,309521584070553929409513275418),(303,37782916774043986778521632),(304,1058470171944370350),(305,126456051884086),(307,1121528813870252205),(308,1769969634775760968),(309,76473450461720198423896178),(311,132506722246832),(312,14362001441),(313,4612122900030191558685),(314,8707921663066107158703),(316,72846304049974937956704399),(317,5801351036498143792124092439855135),(318,8486511185786645037089),(319,284745856257174233466464870422),(328,277328793864097631546246447120),(329,1761313),(330,157795555942456),(332,20106885871129541728826450433118822422),(334,337599988720117805064051561485206869958682),(335,19647258430245742634549270),(337,26127151957942036232364127042569452776330891624470),(338,136904633532440),(339,8892141388778314014750),(340,127243907144467348615258134),(341,1013393482733314071),(342,42041886266112918804089874116831273019),(343,2535585955985303265378411156332566),(345,1032479775902164654429017956383),(348,1053962173062168714),(351,6936866365004294647850986197549126),(352,139104395960477),(353,11289920813158069854226),(354,5111721883151140672952361902407702),(355,72544072540996196545478768),(356,132506654949577),(357,626472622171607642556448759922),(358,37361029557394780168056576227783341733437218488351),(359,1751918947952836614),(360,8338914727844826472562),(361,837769598330101906),(362,30829084315358019092299782),(363,8265123232001669980187),(364,14362820694),(366,126035128903319903525101618),(367,2312442301262406305528384630046738),(368,136905372631216),(369,6368961373795884011951493940174897),(370,114859759342597481028821024),(371,7869884441453393921042701894287377),(375,37783174906860529969782809),(376,8855225365589321105520),(377,864777999537676319),(378,1058472916428152946),(379,136904768463029),(380,579410948421452029559300153370),(381,299613227610234533879222730786),(385,129207314751630),(386,309514329630138465305336471574),(387,15053106169082507141192),(391,1135044011470176468),(392,11806479223652350337056),(393,1139543212648112304),(395,309521584070553912365539541018),(396,26297162157928486757777430),(405,129207314751503),(409,19647110820264355939172366),(410,15052993577442286829597),(411,71947000857817277339220382600986361878),(412,62476170258213150600646983293805625378),(414,7342241038334381260822),(415,1008905284121591904),(417,13873091075094204063800),(418,3449203),(419,66499000662538279307149450),(420,1139539913039601778),(421,596758131408097944531752960114),(426,9335151500564605853842),(427,1139547609218121885),(428,10551947455322220896270),(429,9335133493865563725938),(430,11806479192865622130720),(439,36574286079811590749044767),(440,1012672734756945604285275889698),(443,5718927555996428787726),(444,124528251687765580307496985),(445,8338914727845095194738),(446,626470506329994801637519245342),(447,1139544860908757149),(448,70424393622564383637299238),(449,299607786041985620508739362830),(450,1121528813869981841),(451,344406966280491766088739095039265927856159),(452,614090802119094960405025652766),(455,767549120744280908782603853851),(456,623997044324473749823011897524),(457,1254459670602641915910),(458,3200501320853966764643850474150350518963355670),(459,963203790936997240536834424849),(460,34759975013187610776698911),(461,14315123814493904920648),(462,136355147202680),(463,41210611604507597074152461537741357085),(465,1187983),(466,8634112154476527411223),(468,39881261899389527615105452986928988191),(469,47524647472957889377966116950988480543),(470,9335174000970690699378),(471,8043744285425212391538),(475,15503884487),(476,10589070662788521918486),(477,5801393134317497750423480742182943),(478,1085494517749375145),(479,26297162157928485549760538),(480,8892389109851388878962),(481,94909347827396959434924082),(482,1058466323384975474),(483,18136064199188913963876374),(484,134705946779861),(485,1085494517279621265),(486,8855491097759551512599),(490,131957100085276),(491,131956831862838),(493,1085496718316495063),(494,1139531116342476954),(496,1499200),(502,2535600816705977789725482202652727),(505,5030577378574623272927198748041247),(506,15532626928410053623816),(507,1058472920723120242),(509,1049465171377447046),(510,1017933924591100018),(512,990912328974418034),(513,1670888794243072032),(514,240188176272914176823452237855),(517,136905304703000),(519,123709018079374),(520,309514329630169990504271577119),(521,1585335794821455904),(524,132506990280849),(527,864778000075456545),(537,74960116241692341310070841),(538,14832763022),(539,15772475506),(541,581898015011903361951812608114),(542,27808651527870649867649046),(548,12618090910408098897945),(549,16108044518),(550,9298276029017134923869),(552,164715609117155299606523017881494051086362),(554,138554573144188),(555,128657893761120),(559,12470404365078758055954),(560,2892087),(561,12470512453668838203410),(562,1139531116678127770),(563,118211795902578),(564,9335137998015349252265),(565,120410819158130),(567,117112149532786),(568,120410953375858),(570,9335137998011993661554),(571,120410684416114),(572,6490985159134950370192605347315744),(573,9335169517714377384051),(574,127008022683795),(575,132504708784326),(578,792356585627693820369307140151),(580,8892366589104003563718),(581,4612172460519632371744),(583,11806461178467179749408),(584,26296202859673312393682958),(586,25234964581),(588,309504657079788835163043348512),(589,27505276271257128777539606),(590,3772978842397303845547784043626528),(591,4685796232327918397865252052459551),(592,188030649032774),(595,131956831944768),(596,299616248522718419313334919194),(597,6369300612286909530330409959120922),(599,2515308503280075556285756197109812),(600,1080969474289303585),(602,623992510224929416717212721184),(604,39881261899389527615105451885873848345),(607,11806461178465904492561),(608,13873000950870357991480),(610,2810231493508197148291308287473562170763247647),(612,8301872549982680375319),(613,554663031141132079786990239770),(614,19647258443765338347929626),(615,128658296733720),(617,1666451723256750181),(619,326709458124505064582457886336363513774111),(621,123709688594456),(624,32040223802813787805122575),(625,26297162157928485549760526),(637,8634116677871189737610),(638,1135012671697158205),(643,326709956585003475765550050731639445913631),(644,8338874179505261527154),(645,123709890977992),(649,121510733349021),(651,36573585126059736060846112),(653,15237528551280588808230),(654,39881261899389527615105454636196429855),(655,4464621025926280831008),(656,1017933926738837618),(657,188574365188152),(659,11806208973588706598929),(663,117570065252510226595323919),(664,1080972773025775758),(667,8670987639222433071242),(668,129208120270962),(669,15705358563),(670,15436898419),(671,15705333875),(672,8043645194136902647841),(673,97024377391585950821515286),(680,309521584070432314625576140826),(683,1085466478256726191),(684,309512515282083774287235506198),(685,15101018198),(686,128657960812568),(689,70126220951338424229871793),(691,136354542321688),(695,1670871199909281824),(696,15503794342),(698,103670001262959565684015136),(699,990912325082046578),(705,5030592243827404498684290466570266),(706,27506087995559712257204246),(707,5111706998551598572473753625100320),(709,11806208971389213605905),(711,26296202859679909463449626),(712,126035128862779262621941786),(713,118209982709784),(714,986406529988247702),(718,1139543211708727453),(719,1008911880251703329),(720,517286689366230118061172669833153459150879),(726,128658297323616),(733,127008761372838),(738,1053969321029198032),(740,120410080493710),(748,1121528813870096557),(754,123158188392481),(755,1139539363686391922),(759,55009703875194923723776014),(761,131957100593242),(763,193528878342176),(767,134154512908402),(768,129207784661162),(769,544759813427198308464242081834),(774,8486488680432690946162),(776,131956832157786),(779,13724918087124272185396),(780,14905527722240192970804),(781,4543710409148386094868209466605594),(782,139104933027954),(783,136905641074802),(784,711652309847171095),(785,139104664330354),(786,139104664068210),(791,11437526309087280939033),(792,1135030266030686301),(793,111829918476942290041921591),(800,115460667252850),(801,7896044219949998620695),(805,98967590625448),(811,9298167939323516395550),(813,539779337260333621221463228444),(814,1085496167688208582),(818,11843075425293813653526),(819,129204025663563),(820,11437499272096421175334),(822,1035945575596540038),(825,14315123789751604543522),(826,2312442300355490579888528234397714),(829,15089887040847405711394),(830,3449143),(831,3514655),(832,3547451),(833,37782916774058281973399612),(834,123616834470152191827386402),(835,792356585627693820366824071199),(836,127008425828554),(837,4612231017211802427484),(841,3449113),(843,3547417),(846,7932964726946336424000),(847,127558852731046),(848,8855477610053836783760),(851,9530122315),(852,3547423),(854,14647165183078376472610),(856,8043744286519219970071),(857,217710819360870),(858,9335043403177761505394),(859,3186983),(862,215511796105318),(863,32040223802813787805122570),(865,136352327991353),(869,10551929453568162258958),(870,8043618185727237677083),(871,127007150432391),(875,3547447),(876,3383611),(877,3416379),(886,3547457),(887,1085494517749383337),(888,1040451924875460755),(889,1925339),(890,127558852329607),(891,3219811),(893,1693419987324641335),(894,1139531115671011442),(896,1135039612953632910),(897,3318099),(898,711649014735487006),(900,3187027),(901,37783396492990289057120288),(903,309520072249192106574746091552),(906,3514711),(908,111829881506892948957519927),(911,3514715),(913,1121528813870399654),(914,9335106470618532126928),(919,1540278906819895327),(920,1080944184179867760),(922,1116972981198831736),(923,1058469622188466321),(925,9298212975316300472413),(929,277331515939561726010775109666),(930,26296202859679909463449614),(932,132505581207753),(933,837768498281513018),(935,76171477306278366437572808),(936,127007553306825),(937,3416435),(938,810742502202261534),(941,864790096045736000),(944,132506923524305),(947,66196141802114400741752854),(948,129207314366606),(952,11806208973589243494429),(954,3416445),(955,9335169526511208620205),(957,139103993348269),(959,36574249186331140179812377),(960,94905288935630121780789279),(961,8782716688776668839248514517295126),(963,8265123232005697019962),(968,10551974491763392094230),(974,1950137255880548374),(978,1008911879848075288),(979,708177872841491411418101317646),(983,128658297012282),(989,1540278906014588953),(993,37781108803955435071840278),(998,1139534415481421978),(1004,129207784300683),(1010,7084369466306188484638),(1024,981883686357368922),(1025,9335174029561348718773),(1027,819735405792378934),(1029,837749804301860922),(1031,864771402066083904),(1039,1008886590141939808),(1041,1085466478122352670),(1043,231455318769768),(1046,139104395993248),(1047,1085496717980590253),(1049,9298244509318174744777),(1051,1134987379708313724),(1056,8634058122825804423309),(1057,9335174030106943537182),(1059,9298240006267967209642),(1061,128658296782878),(1062,2535585955985303143781221217329166),(1064,114362498277521),(1069,9298140900131283918875),(1076,138553901154417),(1081,1117024664487215319),(1088,134705275699360),(1092,127007821275278),(1099,1171591),(1108,1139531116543623282),(1111,86446239585456102966550550),(1113,37783101264017565484982304),(1119,74961702814824861019668632),(1125,1035945575999668363),(1132,1139547610090717298),(1141,131956831895610),(1147,103371201177208933120139334),(1150,1540340479806816278),(1153,5131994359914374330721875517505558),(1154,777502511240898437642916806682),(1156,1121523315976298665),(1157,131956832206944),(1160,16108011694),(1161,3383583),(1163,2398346975798534291481),(1164,9150593972441799458873),(1165,10551947470165694996502),(1166,190773388542056),(1168,3449209),(1169,3088705),(1171,596758433233301089616807788576),(1173,1116991675178483832),(1175,1761433),(1178,16643981342),(1179,4464634536726169583648),(1180,542278794823679445675146977338),(1181,8486484160886587252763),(1182,2892063),(1184,1139534415481405600),(1185,4464580475937112916000),(1186,1139531664017686696),(1187,129207382008018),(1188,124806650757288),(1189,14228701326),(1190,14228791441),(1192,138554170458236),(1193,86441553801713007995387935),(1195,8855301932278463569979),(1196,128658296766492),(1197,9150404784419448447030),(1198,37783211921946417352228890),(1199,128658297274458),(1200,10551947470165694996494),(1201,86441775180659589822799886),(1202,1035951623716290721),(1203,896295497529737232),(1204,8043645190834743615543),(1205,123708346867854),(1206,282280554095039643588122443794),(1207,11437526296992653131814),(1210,1544798451580813362),(1211,10551974489564368805902),(1212,990912328974811250),(1215,309514328670813196232205615135),(1216,8633940996796946661425),(1217,1139543212648366288),(1218,1139547609016713330),(1219,1139543212648317130),(1220,19647258394216945615552526),(1224,1085494518957334697),(1225,126454441320478),(1226,8671005662968670716104),(1227,3514721),(1228,2892097),(1230,309519467786282299260091490318),(1231,1540278906819895321),(1232,1085496717913841799),(1233,3383643),(1234,1040418382992457758),(1235,2842939),(1236,2580767),(1237,707150362641645626),(1238,129207313866835),(1239,8265136760946588352608),(1240,15101231313),(1241,127008023118026),(1242,1843353),(1244,3383607),(1245,176479737380920),(1246,2629943),(1248,2810167),(1249,16926990787607296603275286),(1250,3449175),(1252,3210048738393644548118),(1253,3383639),(1255,2547999),(1256,11437499272096421175318),(1257,981871590654828571),(1259,132506252083360),(1260,9187564043223227007144),(1261,18136064257745605194104854),(1262,1139547610090455154),(1263,1585329197751197713),(1265,3416411),(1268,118211460276366),(1269,1135030815182258288),(1270,136355549855864),(1271,1053941280395296874),(1272,1085494517078286505),(1274,120960977617035),(1275,131957100101662),(1276,8486484121853924925523),(1278,8486340029205837258813),(1279,8043600154838469697559),(1281,9150422813657874776121),(1283,132505111175335),(1286,8486340030308973068315),(1288,1080987069159964814),(1289,16108044462),(1292,127007552815239),(1293,3383667),(1294,3039553),(1295,5050916748228279694518374927663136),(1296,37783211921949166198521888),(1298,118211057139847),(1299,1139547610493157490),(1300,13288718417),(1301,132506252296334),(1303,1139528917520367730),(1307,9298275992726473170974),(1308,183),(1310,1139531116342124698),(1313,11437373169657520111647),(1315,128658297061440),(1316,11843201538727830872090),(1318,16174973137),(1319,9150593972440189042721),(1320,9150449851754554531870),(1321,129207314727054),(1322,1035933474257379361),(1325,1666466560019808306),(1326,11806208974138932191257),(1327,86441553675610017862246425),(1328,1139544862318485724),(1329,9150449853955188408377),(1331,139103053766856),(1332,1139531116342493384),(1334,9298023790046486437952),(1335,139100838338653),(1336,94911671576630870917136428),(1338,11585073225236054728730),(1339,138554573111420),(1340,1103499570611110003),(1341,131956428595296),(1344,131957100642400),(1346,8486213926217247629345),(1348,123709890978001),(1349,129207314825370),(1350,1117027412125221016),(1351,159),(1352,1932094823784398922),(1353,9150666030035837517881),(1355,1728712),(1359,14430142663),(1361,1810632),(1362,1810641),(1363,37222846487516248754299395634682298512),(1364,16980517099),(1365,12885426206),(1367,136355146301553),(1369,1843415),(1370,8486367044206531452959),(1371,69521130730605173451858054),(1372,76473561092630749182853276),(1373,2040033),(1374,127008761045127),(1375,129207314743450),(1377,132506252296390),(1381,123617129618052973334986786),(1382,71032472414028946530689139),(1384,309521584070553915114050027549),(1385,129207314809030),(1386,127008023134231),(1388,15237528551280588808214),(1389,11437373169657520209951),(1390,1116998272919207993),(1391,12765561280206010277919),(1392,157786428899360),(1393,27808651527885493341773846),(1394,8154158991850325925910),(1395,8634085138376321482785),(1396,10551929440923711389721),(1397,27808651491856696322809878),(1399,309504657042854804172140847118),(1403,129207382007955),(1404,16174686353),(1405,1040455773166362759),(1406,4464634519132641361952),(1407,129207314808967),(1408,1121528813870252208),(1409,3579060207452397240342),(1410,132505110650929),(1411,931027632500442595833430671385),(1412,1135039612953886928),(1413,193),(1414,3579028655864109285390),(1417,8265123235304366096417),(1418,127008023134358),(1419,12765709902292852490266),(1420,29319845736432572427624479),(1422,1562812850090295378),(1423,11437526317883373985814),(1424,1035907086716248113),(1427,16926990841650492131721238),(1428,240188176272882659873069162527),(1429,3210102781589172961294),(1430,3579028655864109285398),(1431,3210048751038095417370),(1432,1008911880251736097),(1434,1121530463808970936),(1435,1085494517279613073),(1438,105563720744993),(1440,131957100331066),(1441,96718677800160054364004384),(1442,13556654151),(1445,235851083202582),(1447,14228734094),(1448,96768433111182),(1450,10551929453568162258970),(1452,4543735157975533664551676160458777),(1454,309512515282083774287235506190),(1455,15200680102428179562528),(1456,32947139632030936394186758),(1457,1139540463198052466),(1458,1139531664151781490),(1459,10551803340134145040398),(1460,9187564045425672847533),(1461,8356976741354039034996823241007136),(1462,188029843726358),(1463,12765561280205473407007),(1464,15772377289),(1465,131954281111616),(1467,215419400557778545337688121373),(1468,284752505349182113926925770781),(1469,284752505349182113926925770778),(1470,1932107468168159302),(1471,12765664862997775466522),(1472,131957100380224),(1473,9335137963375833579550),(1474,1302671),(1476,284753715308032908034016804895),(1477,11621840609843316252698),(1478,1450127),(1479,8892344067805116891281),(1482,1558366973212639306),(1487,1139544860841803964),(1488,11584848044704326213661),(1489,1950089428668399638),(1491,124259109585010),(1494,12802558351145194414111),(1496,128657491886278),(1498,72846488431799445993488416),(1499,123158188458017),(1501,1139534964968824946),(1502,8855419042361449373723),(1503,91819019985034),(1504,9298280541963685781712),(1505,188030649032726),(1506,34759827362673827502284822),(1508,34759827362673827502284825),(1509,777500097263769101223275757627),(1510,309519768837001462063827255318),(1511,9799065630),(1513,284744042757759830836367278102),(1514,8117553798412569755763),(1517,1135039063265132763),(1520,131957100298294),(1521,103674724075314191601696800),(1525,86749319824808418597928985),(1529,9335174029561348980936),(1530,71635385522569407101362208),(1531,120960977551387),(1532,16711950536),(1533,10552235715936553009183),(1534,940931148534666677368243314720),(1535,41209962552544998384327881357835845664),(1536,5030592236878516465518603496013856),(1542,139103053611165),(1551,1085494518957662409),(1555,132506990485703),(1579,1819510327235371014),(1580,29319845686869884500394006),(1594,9298244509318174605513),(1600,2039961),(1609,16711868616),(1611,2040023),(1616,11806479192865622065184),(1619,1139539913106366621),(1624,9335137998015416770772),(1634,5050916748228279694518374927654944),(1635,1135039612953878729),(1637,120410079993883),(1643,127558852821207),(1644,986399382491603098),(1647,139104597410001),(1652,12619041175976788246600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1965d883d3165d 0x10c4221852d1119 0x254c489872900ca 0xb64165805b10ae) (w 0x50451c83a704d6 0x16e0048185070e 0x1ea2032c41310ed 0x542c9414986f2)) (q (w 0x57e4048879022e 0x57c104cab310ed 0x220c442885514c6 0x156446e415f90de) (w 0x2b7458a80ef165a 0x10c4526892f08ce 0xb2e0a084370b8a 0x10dc16584430b89))) (q (q (w 0x10c456a8c588597 0x132c2e284f308a6 0xbb644d8141111a 0x2b74584829514bd) (w 0x149422184b7033a 0xb2c42b889905da 0x16c004843702be 0x89433a415f9472)) (q (w 0xdcc1da8adb0df6 0x185437686d71242 0x1ccc39685170276 0x194279805901ce) (w 0x202443c82d910ee 0x110c5d840599106 0xde44e587ba844b 0x8941e989b50f52)))) (q (q (q (w 0x298c21b80590886 0x21bc441888510aa 0x28e416c805b0012 0x56c140842c852b) (w 0xebc2ab86ee82b7 0xf442378ba700c2 0x7dc417815b07b2 0x56e29c8abd0fb2)) (q (w 0x11bc0308991075d 0x2af40fb815b149a 0x18629c882f0fb2 0x23a446e845110d9) (w 0x2d7458b891882b7 0x278c5b7844d02b6 0x1dc20389610d46 0xb2e0a0842d0852))) (q (q (w 0x254a0adc15b120d 0x504435844d0346 0x104c2c8872a85db 0xc560a0885f09e6) (w 0xc941c3c1030ab1 0x56c1b382ed062a 0x50416583d305f2 0x226c208888c8597)) (q (w 0x1efa165c2cb10ae 0xeec4898379136a 0x26d409242ed920e 0xbb401181030ab2) (w 0xbe61e98bb0824b 0x27144da87ab0f76 0x49442b89530d4a 0x28e416c805b0596))))) (q (q (q (q (w 0x240af8061052a 0xb2e18a8864824b 0x40c2ac83051231 0x5040ad83670596) (w 0x22340818b2c8597 0x10c422182cb10ae 0xa540a08061024a 0x16c004815f05b2)) (q (w 0x18e2004c0131472 0xa142b48ca11246 0x16e30485e10bba 0x24846508b050c71) (w 0x19443be87790dda 0x18241b3805b0b56 0x335c100838080b7 0xfbc19c40618b76))) (q (q (w 0x206446086fb0a5a 0x1ec2092c8cd064a 0x49422189b506f2 0x1d8c24783b506c6) (w 0x1b544dc89970dca 0x14fc03082d915b6 0xc942e385491552 0x217415e888b119a)) (q (w 0x161c00488751472 0x28e442e832510ea 0x496004888b119a 0xf4c2188b031181) (w 0x27c414d86ef04de 0x16745b288010afa 0x9ac16c86b107e6 0x21d40c2804f074e)))) (q (q (q (w 0x2451c885d1116 0x10c42e2415f824a 0x10dc11288c10a5a 0x2db4112426b87be) (w 0x1ac406688c1086e 0x272c4cb826b05b2 0x233c5a186e50dd6 0x28e442e812502be)) (q (w 0x230c43a888b119a 0xbca004c0091032 0x240c281258172 0x57e49782d88013) (w 0x2c3203ec1cf00f9 0xa2c356426b80ee 0x16343cd83330d66 0xd8c1b0808b00ee))) (q (q (w 0x43400984d70a0e 0x238c5de88ff1526 0x1524433887f1052 0x21da14aca390012) (w 0xb2e4418a630146 0x1aa44b0852f1235 0xaf4339810b0eb2 0x2c9c12b8332862b)) (q (w 0xd8418a83210b1e 0x152414780ab06c6 0xb6212bc2bd0282 0x160a18ac86b0732) (w 0x22c18a83df1452 0x131432482570f3e 0x16fc473883110d6 0xa5416581410026)))))) (q (q (q (q (q (w 0xc9401143159472 0xe0605187948673 0xb6408189df10bd 0x265c48d80ef032a) (w 0x1b9437580771226 0xe0414783b50666 0xe0616581410672 0x65401180ef17a5)) (q (w 0xe64051885e875f 0x22c19c83af05b2 0xb2c0a083150702 0xc5651c82950026) (w 0x2324460851f10b9 0x28e40048315119a 0x239c2df8256862b 0x95e43588831062))) (q (q (w 0x2b741c0c2ab164d 0x192412b879f01c2 0x21ac2628141057a 0x116439740e19106) (w 0x1b944e58ab305b2 0x64a12bc28f076a 0x24409884ed039e 0xb6422c8103077e)) (q (w 0x10b4063840707a6 0x1e2c222808b0426 0x2154531801304ae 0x24651c8315052a) (w 0xe02070c33901c1 0x95e01184b7057a 0x95c16c8b7b0045 0xa54048814101c2)))) (q (q (q (w 0x2742048c3151472 0x1b9455989b90d62 0x2174464828f076a 0xf4c3bf84da81c3) (w 0x22c063896b05b2 0xc9400980e10f26 0x24443a88cd10ba 0x2460048a39062a)) (q (w 0x1c5404588fd085d 0x137c36a8013080e 0x24640818bad13a2 0xb5c22c8a390046) (w 0x61401d8b13037e 0x24414981ad04e2 0x95e4da841e81c3 0xa3e3c581d50f51))) (q (q (w 0x95c222808b0051 0x116414781410026 0x6940d48271030a 0x6a607080910526) (w 0x6a42a081d50f61 0x61404881a501c2 0x38613581c48123 0x38c3d5839902bd)) (q (w 0x5344458a3910ae 0x2441f0415f90de 0x16fc01a88928353 0x22c279842b00d6) (w 0x95a135c1bf111a 0x4c203826b0426 0x8c5d6821516fe 0x57c14982710352))))) (q (q (q (q (w 0x5344378899112a 0x240c280911116 0x57e08184c88123 0x71427d800b0235) (w 0x160458005032a 0xce2005c091086d 0x245a0411b9472 0x24c16341958016)) (q (w 0x1414c8a1101de 0x235c47f818507be 0xb620d4c01310ce 0x235c54981a9001e) (w 0x2c51c80910012 0x2f82007c1950282 0x28c22b41a9864a 0x240078aaf0352))) (q (q (w 0xbc2007c00b1472 0x15c454641c58126 0x80428c89b50cc6 0x255c1b389c31202) (w 0xb64074810306be 0x2a4c00981c5018e 0x244004800710ce 0x3c0ca81411472)) (q (w 0x16fc002898081d3 0x6a403b83330026 0x160a08185018e 0x1b9403e89810769) (w 0x244c1ea88fb06be 0x67c2df8559053e 0x6a45f0810312a6 0x3a4557800505b2)))) (q (q (q (w 0x2c0ca8141001e 0x17ca002ca390012 0x2440048005086e 0x2c2df8892800b) (w 0x24002800f912a 0x235c2df8ae6800b 0x10a03ec1ad030a 0x10b40ea83d91082)) (q (w 0x1114109808b010e 0x61459e81990322 0x24002800b00fa 0x16004800f0026) (w 0x19fc004c0ad072d 0xb8c18e86df0ce6 0xb2a005c28b050e 0xdda007c87f1472))) (q (q (w 0x10e56680770862 0x4b410b8b8b0955 0x1f6c2898cd90186 0xaf416c810302b2) (w 0x220c43588db07b6 0x1420682c91472 0x1d9c3528bfa80fb 0xf6c16c81030552)) (q (w 0x30a043c40d10aa 0x163a048c21714ce 0x336415e8325025a 0x3a61b384fd10da) (w 0x3a4385851710d9 0x7742768a6701d3 0xb241ed82d90d9e 0x10c2744191881a))))))) (q (q (q (q (q (q (w 0x3a427680c303ba 0x6441ed809105b2 0x10341648a39010e 0x2f32021c07d000a) (w 0xb6403ec8dd0206 0x217c48c83db0122 0x1034164804310ee 0x732021ca39000a)) (q (w 0xc0c275807708a6 0x5643ed8513029e 0x13b434482d90206 0x4c367873503ba) (w 0x220c43588db057a 0xaa2043c08f081a 0xcac53340e98206 0x21b428a87c516ce))) (q (q (w 0x3a442a88670d16 0x14a4399872d0d52 0x1034276868905b2 0x65636780128323) (w 0x10340c881a983ba 0x2f344d787d08323 0x1a2416c810316ee 0xaf400986cf03ba)) (q (w 0x64443b885f1232 0x103451c8043010e 0xfdc0f54043800a 0x14e40ae8261157a) (w 0x14206808f0086 0x10c409680e08087 0x10344d984bb157e 0x2cb45a28b2e810f)))) (q (q (q (w 0xb640818767025a 0x28e442b81a7010e 0x1034021888d030a 0xbd44074087800a) (w 0x17c13085c90d9e 0x103404780870a72 0x1d42021c0050086 0x6a4043c50b1512)) (q (w 0x10e0028043081a 0x3861ec84410851 0x144c4a3848d17a9 0xa4c002840d01c2) (w 0x61402181bf1662 0x10340d440e1886e 0x61404d815d8a1e 0x10e002804301c2))) (q (q (w 0x1cba04dc52910ed 0xc9403040e188a6 0x2f3448341918046 0x3bc08483dd15ba) (w 0x7a4378847308fa 0x23c60f85bb15f6 0x158c2f1410990d6 0x29341e883b70af6)) (q (w 0x69e0a78a3d08da 0x14fc0d38abd0e69 0x315c0b841a9811e 0x4f44dc80bd01be) (w 0xaf41d980ab0dca 0xa1c018879e8427 0x1ca405b8528842b 0xe5c3528913138a))))) (q (q (q (q (w 0x85433d86730522 0x40c41888e70b8e 0x21ac18e8321120e 0x2ac09c8212842b) (w 0x21ac4188321042a 0x241c5e6890706ce 0x40c0ac87db0352 0x4c15e810905b2)) (q (w 0x152444188db10d6 0x140218a390a7e 0x18f41af8a6e8213 0x1cb43b6848f0136) (w 0x40c07487830dd2 0x264126849f05b2 0x2da04cc08f0a7e 0xb640818a4306e2))) (q (q (w 0x1b5c4cb83b5093e 0x1db43b585750dda 0x1824041863d01ce 0x298c0098099110a) (w 0x21e4404887710aa 0x140218a390a7e 0x2af440340998212 0x14fc1b287c5034e)) (q (w 0x6c5b3409b811e 0x244c0f980df0f22 0x1334372823d047e 0x42200dc12f0766) (w 0x40c09540e78236 0x33a208dc8d510ca 0x9a45d086ff0bd2 0x14b41f7841d02f2)))) (q (q (q (w 0x24844cb863f0a52 0x1bac30586d91396 0xec457e86e50dd2 0x13542a488610136) (w 0x14fc0c882d90c92 0x1dc039852c8137 0x40c07487450e5a 0xb6404d8073857a)) (q (w 0x49a04dc53f0322 0x69c51e86e514f2 0x1f4409689b90a2a 0xaf45bc861b15b6) (w 0x49e0c8818510be 0x39c093809b0025 0x28e404c819105b2 0x10c29f8109000a))) (q (q (w 0x104039886c8137 0x1cc03e885e80e7 0x64416c809b01ce 0x28e429f81090132) (w 0x16fc47f407d8086 0x15c398409991f2 0x264192811b0b7e 0x2d0450982d9157a)) (q (w 0x28e403e8be110e6 0x1404780430a7e 0x26e05c81be80fb 0x6b453d807d030a) (w 0x10c0c2807d15ce 0x1bc434e8adc80fb 0x215c44c808f00c2 0xdac565833480c3)))))) (q (q (q (q (q (w 0x1b6c3948a750a52 0x2cb4351891307d6 0x4bc5bc8791165e 0x2f411540e78206) (w 0xaf4294803d0e52 0xee421185e0807b 0xe5c14b826d09ca 0xf443c6807508da)) (q (w 0x6040be83e9038e 0x19cc01e84ed060e 0x23c1af836d1596 0xc7c193814f0206) (w 0x223c07387c901ca 0xfbc0a2403d901a 0x1cbc252813d003e 0x18e45aa86cb0a5a))) (q (q (w 0x1a8c39587110a02 0xaf416e870b0eca 0x2b7200fc6090206 0xdbc42b8899007a) (w 0x69c44d8609003e 0x18416c80e70f92 0xaf40098abd101e 0x23c29f83e110ae)) (q (w 0x21bc447880d000a 0x223402188931132 0x2dcc0c2809b00fa 0x7e021807d1126) (w 0x4bc0b4892f0f79 0xe9c4f880a6807b 0x1bb434340618a2a 0x144c29484bb0e66)))) (q (q (q (w 0x10c4017407589da 0x1cd40968b2d005f 0xd9c03a85770802 0xf43ed8061120e) (w 0xf7c2388b1501de 0x23c441818506f6 0x2caa01ec86b000a 0x7cc03d870308c6)) (q (w 0x6c27f829103ca 0x2b84190823d047e 0x67c1e382bb056e 0x4bc1b281590f22) (w 0xf8c4f8401b8206 0x15dc495873500eb 0x22428a8b65074e 0x8544c4407d811e))) (q (q (w 0x10b410080770922 0xf642bd843f0aca 0x241c1b3886b0206 0x8ec09683c6817b) (w 0x176c235828309ce 0xf8c50c8565149a 0x15dc39a8093041e 0xd9c00980bd0a26)) (q (w 0x6c3ed807d120e 0x171c01e82d90206 0x20c447384d5030a 0x21ac02188f91106) (w 0x28e404c8005011e 0x10c0c28a4f11b6 0x7bc290403d803e 0x14542bb89f503da))))) (q (q (q (q (w 0xf9403040bd88e2 0x54a030c37b017a 0x1e0c2ff87330bee 0x252412680ef0c4a) (w 0x27c41928089162a 0xdec1ef802308e2 0x25142ff40bd811e 0x114c276860713e2)) (q (w 0x128c294863d07a6 0x1c5c399876d094a 0x224081824d0f06 0xe9c021885514c6) (w 0xd52072c185000a 0x1bf4454862301b2 0x60a06cca67149a 0x12942968529092a))) (q (q (w 0x1c5c399876d0e5e 0x40c0cf824d0f06 0x39401183250112 0x19241d380bd05b2) (w 0x23c0c2804309aa 0xbc0f740bd800a 0x3bc096847d165a 0x2a8c5528c74805f)) (q (w 0x11c458a802f0802 0x14a2072c08f06f6 0x2d5206ac10301aa 0x139c049812d0772) (w 0x1cbc2bb84531016 0x221408b85750f8e 0x13b40818325011e 0x24c2bb883681cf)))) (q (q (q (w 0xa7c1dc84fd06ce 0x426081808f16aa 0x20dc0498a4d1431 0x139c1ae847708d6) (w 0x39c084812d0a86 0x13b40818325011e 0x39416c80d50026 0x10c05e8023064a)) (q (w 0x1400f803d1472 0x1f440778664817b 0x11c40308b1508f2 0x28e400f8005030a) (w 0xcfa072c0bd10ee 0x15dc5b2881f00ea 0xb640cf87d10a2a 0x61404483a701ca))) (q (q (w 0x21dc002808f003e 0x28e405e891910be 0x3bc30380d280eb 0x34e2388b150c7a) (w 0x1aec103821f0c7d 0x7409e813901be 0xb641c18b551486 0x244c4dc892101a6)) (q (w 0xd9c5a186e50dd2 0x217c48c807511ba 0x152405e8877103a 0x1400f803d1472) (w 0x14a4230830a80eb 0x100434f84ed0402 0x2c54077802f00a6 0xdec0118471064a)))))))) (q (q (q (q (q (q (q (w 0x10c5f040bd811e 0x39e51c807501cb 0x10c4066812908a9 0x15c39881c51432) (w 0x2d0428f882911c6 0x40c06a84ed1426 0x2f416c80e7064a 0xf451c808f0086)) (q (w 0x2a0403a8005003e 0x211201ec04300ea 0x6b40c281bf0062 0xf457381ad14f6) (w 0xf8401ec1850086 0x2a9413c843480eb 0xbc02984010d3e 0xdec1ef8471095a))) (q (q (w 0x16fc44a8013011e 0x1400f888d00ea 0x14e01e80431126 0x252c05ec0770bdd) (w 0x13b4533851107b2 0x1d6c31285fe81cf 0x2cbc1e989f1128a 0x22604484e7025a)) (q (w 0x203c52680771431 0x114c23b846b1656 0x39c0444109811e 0x10fc28940e790ae) (w 0x1dc3e483d3085a 0x272c0c58791094a 0x14a439987290d52 0x15dc536412789da)))) (q (q (q (w 0x1ca40498529101e 0x4b45aa89130772 0x424073812709ce 0x225402982d90206) (w 0x21bc00f80130b7e 0x215c44680431126 0x14047803d00ea 0x16fc0188146803f)) (q (w 0x223400f81bf0026 0x10c0c2803d1126 0x20b4440818e803f 0x179c4a0403d8a1a) (w 0xf4413b857080a7 0x1db4583407583ce 0x3a400986e90f06 0x1d12073c8830f52))) (q (q (w 0xaf4093cbc503ae 0x93456e82ab01ce 0x8c23d89b505b2 0x1404784431566) (w 0x39e51c801f0086 0x6ba095c0431682 0x16fc0e786e51302 0x274405a83d51372)) (q (w 0x284c1928abd16f2 0x4ac01181030132 0xf4073887305b2 0x28e4002808f0a7e) (w 0x2f0a01ec01f0086 0x2b74155850917c6 0x15dc053807d05b2 0x76c0118061136a))))) (q (q (q (q (w 0x14c2f38031077a 0xe9c02180050a1a 0x28e40c2801f007a 0x1f6045888880c3) (w 0xf642b88bbf0a61 0x26d42bb8ab309a2 0x1841ad807d03b6 0x143401e8053074e)) (q (w 0x28e400f8043030a 0x30201ec005011e 0x1db435287a90d2e 0x18f40748103136a) (w 0x20c30482d906ea 0x220c5318885093e 0x8c29f84d51012 0x7c002803d0086))) (q (q (w 0xde43df40539472 0xc245e689b9120e 0xaf44da8add0556 0x7c221802300a6) (w 0x392030ca39007a 0x2aba041c0611472 0x1152053ca93064a 0x40c02980a7179a)) (q (w 0x18443982d90106 0x10c01e8a390a7e 0x7bc0498a1880a7 0x72c2bb84d10382) (w 0xc429981db1566 0x110c41983a70a16 0x14c5f08031811e 0x10c00f8a39007a)))) (q (q (q (w 0xf52030c185000a 0x13f414f8b41025e 0x4b407084e68107 0xd9c372829f1396) (w 0x2d0404c84551686 0x40c05380830a1e 0xc40308ab305b2 0x140c2803d00a6)) (q (w 0xf651c801f0086 0xb6456e82ab024d 0xaf42218ab3136a 0x28e401e885710de) (w 0x10c4498b73003e 0x4240444053807a 0x14341d38b730206 0x2acc16c8893030a))) (q (q (w 0xc45b9406190ae 0xf4449805300c2 0x7c0218005030a 0x64c20f403d9472) (w 0x143c029c199136a 0x7c01e8185167a 0x1e1c26e4005800a 0x31200fc8750262)) (q (w 0x1eba01ec4f506ca 0xe72030c0051552 0x98c4324083800a 0x2aa40028a390113) (w 0x29e3a482108133 0x50407180c18f6e 0x12cc213865c818b 0xd4c10184e081c3)))))) (q (q (q (q (q (w 0x3964dc86d912de 0x19c073c0ed0301 0x303420a83d100ba 0x17403182b880bb) (w 0x1edc06280e100bb 0x504086835f01c6 0x15cc1fa86e880c7 0xe6c3398037097e)) (q (w 0x2ca44b38079015a 0x10bc218844707a6 0x1dc02e80770856 0x1ed446f882101e2) (w 0x38c1cc80630b86 0xd7c15e8325164e 0xd944ac836306c2 0xde4af8141021a))) (q (q (w 0x12fa02ec4070181 0x1b6433983930dca 0x20841a980ad01e2 0x170c2cc840911be) (w 0x3fc07d803700ba 0x2c9c16c836106c6 0x5041cc80e3021a 0x14041832512be)) (q (w 0x18404c82bd1552 0xde55480050b5a 0x10b4239809300d1 0x25645268a9f147a) (w 0x23c096812f08ca 0x24bc3db405d8026 0x46c16c805d01c6 0xd4a031c089064a)))) (q (q (q (w 0x19e36d8753020e 0x181c03387650c79 0xd7c4fe85150cc6 0x170c19282bd021a) (w 0x114c081890280cf 0x283451e82d90a2a 0x170c033812d00ba 0x28e4044832500c6)) (q (w 0xdc0418005030a 0x3c01bcaa900c2 0x50407180da801f 0xe6416c80a30c22) (w 0x184451c83d7064a 0x1400789ed1216 0x128416c400f806e 0x294c5128a6907a6))) (q (q (w 0x15c0e287310606 0xf0a030c40d011e 0x18418187170d02 0xc940518057038a) (w 0x244451c83d7057a 0x242c29e89ed11d6 0x3e01b8005001e 0x112a030cb5505b1)) (q (w 0x3e0028037001e 0x19ca01bc3a110d5 0x16843c040638456 0x1b9c36c89a30eea) (w 0x104a033c3670dca 0x12ac04cc6df132e 0x241c46681410742 0x332c32a40a39106))))) (q (q (q (q (w 0x1b9c36c877506a2 0x4b403040c18dca 0x13b40ee84e902da 0x1b6433f87730caa) (w 0xe8443582e30dbe 0x8ec060835d1942 0x10342d185a90b56 0x241c1b380130146)) (q (w 0x1429e88e71106 0x28e45ff40618b1a 0x202a051c60909e6 0x316047816502da) (w 0x30042ba89ad0945 0x298c42a82d90206 0x24e456887c681b7 0x215406d816d018a))) (q (q (w 0x28c43a840d1472 0x18444286090026 0x86c27040a3801e 0x1a044b0896f120a) (w 0xd8415e86a90dae 0x29a062c10d06c6 0x3143908b6f080e 0x39437240a78b1a)) (q (w 0x36e1928333076a 0x13c427782fb0c7d 0x36c06280a70eda 0x38c1b083630f7e) (w 0x21b415e8325021a 0x23a441a8a3902ea 0x1446788f310b6 0x28c00780610b1a)))) (q (q (q (w 0xc4419786be814f 0x2884430804d049e 0x1c3c2a8895d00ce 0x18240a084f3109a) (w 0x153c28d406786ce 0xc945a181bb0dca 0xd9c30488c510ba 0x140538a3900ce)) (q (w 0x28c00780610b1a 0x13f4096810c814f 0x7ac23981651516 0xc9403982d902da) (w 0x13b42454073811e 0x1a041a8812d09d2 0x256c1b386510efa 0x28e411d807310da))) (q (q (w 0x10342d185a90b56 0x18405180a70026 0x18600780050a7a 0x1544039c3a110bd) (w 0x3c46e88db05ae 0x28e030801310ee 0x3041ae83a11231 0x168c2d485ab0476)) (q (w 0xd9c00980a3081a 0x14f4030887711ba 0x1842030c00f000a 0x144f68a3900ce) (w 0x14f44758a7717b6 0x1842c6800f000a 0x4c0dd807280cf 0x2374304856b06ce))))))) (q (q (q (q (q (q (w 0x21dc46d88d311ae 0x3c002806100ce 0x14007895100c3 0x14030839c801f) (w 0x224192804080cf 0x1ebc00780671472 0xe72007c00500c2 0x241c00280619552)) (q (w 0x1ed2033c00513da 0xaac4e84073936a 0x28c1d0886c8147 0x2dac4da88851372) (w 0x171c4da87bf0662 0x19c55480130886 0x114c3e640a3801e 0x4b40a084a312be))) (q (q (w 0x2fac57480f71396 0xb64267844306f2 0x1ebc55980a7936a 0x28c033800f000a) (w 0x28e00280a312a2 0xe843dc84b910cd 0x112c3798911136a 0x38c00b83d68183)) (q (w 0x1ca00bc8eb0282 0x184400b80c10b82 0x14051844b0de6 0x25a00bc067001e) (w 0xbbc01b40678a1e 0x220c00b80130f7a 0xa8a01bc00f136a 0x2acc06182d90c86)))) (q (q (q (w 0x1aa43ba864f09da 0x15a431d876d0eca 0x26ec1da828504de 0x192450189270b56) (w 0x6144da84430c12 0x1ce00b8037001e 0x1cc4da86c30081 0xde00b800f006e)) (q (w 0x110c02d40738106 0x1401b80730f5e 0x1d0a007c017001e 0xe841eb40379052) (w 0x10448889ed064a 0x5c00789ed11d6 0x2aa4523400f800a 0x129c007889b000a))) (q (q (w 0xb6200bc005001e 0x1d2442b83d309c6 0x1dc66c8a3908fe 0x1da420687c908a6) (w 0x4b40a6812f1516 0x1452384a710de 0x1345b0405b801e 0xd4c58b864f01fe)) (q (w 0x1c7c3b981870312 0x1d5c50d86a90d02 0x1afa026c4f30eb2 0xd4c58b8055064e) (w 0x1b5c34089a30cd2 0xdb41b487330e52 0x14a427982bd062e 0x117402685ed0aa6))))) (q (q (q (q (w 0x28e442b82bd04ba 0x21bc447880d09e6 0x13644885c30c12 0x13b436c87730c9d) (w 0x215c15e860306a6 0x168c11d85ab1472 0x134445840d0b52 0x1824437853d00b6)) (q (w 0x3c5238899002e 0x19c3e4404d800a 0x21bc0a6812f1342 0x16e22c855a80ab) (w 0x226430487530bd6 0x16c58e84de80e7 0x62403b8a2b080e 0x5c30480730d46))) (q (q (w 0x13444680551132 0x3c00284a7148e 0x182441386a480e7 0x16c48e84de8107) (w 0x62403b8a2b080e 0x1824039854b0106 0x1544488899002e 0x129c523804d111a)) (q (w 0x257202dc00f000a 0x16a427684fd0476 0x268420680c300ce 0x110c02a805b1116) (w 0x129c523804d111a 0x226400b86490c12 0x1429e800f10de 0x5e101896e801f)))) (q (q (q (w 0x66a026c3130df9 0x16e2598055953e 0x3d403b82d90f52 0x61c0c48b5501de) (w 0x215412986e51226 0x1ea40b4801480e7 0x56441880910f2 0x1972041c9e907a1)) (q (w 0x25e29d8bbb153e 0x25a051c1970025 0x1e406440979552 0x13b421880c28183) (w 0x236a062c5290a5a 0x246c35182b31566 0x19fc0c440c986ce 0x26d4221814881b7))) (q (q (w 0x110c380874e81c3 0x2c7c16f830881c7 0x32c00b867281cb 0x4ec07280ff015a) (w 0x10ec4d84017827e 0x32e206820d0cda 0x3a62a385450ca1 0x11d4036829b0e95)) (q (w 0x132076c3a110aa 0x4c4206821704ea 0xe84039812d01da 0x220c00785b10eee) (w 0x1400987af11d6 0xc441b98016809b 0x5e37586d50762 0x1ce4cb8ab300c9)))))) (q (q (q (q (q (w 0x1ea4076c11d0859 0x1b2c4da844300ee 0x265c03982d900ca 0x21d400b867f0e2a) (w 0xe8442a880910f2 0x220c475887b0026 0x11dc049880a802f 0x5c0478a8b0ed2)) (q (w 0x5e00987af025a 0xdcc067867d01c9 0xa7c593843d0d4a 0x1ca42094065830e) (w 0x1dc02a40739226 0x12cc039818900ab 0x54279806501de 0x824441880910f2))) (q (q (w 0x2d5448980e0802b 0x215400a82d900b2 0x4c1d08a63002e 0x221444188eb10f6) (w 0x56002800f009a 0x16651086070491 0x5b427e81631272 0x23c44283c1078a)) (q (w 0x24f40624065881a 0x61403282d916aa 0x33e1c182d880cb 0x19c1a5807709fa) (w 0x21dc4d084431456 0x5443a840d00ca 0xe8442a8a63002e 0x1ebc009804d110a)))) (q (q (q (w 0x140c2888311d6 0x188c5304015801e 0x8d41898a4d181a 0x1844f640178536) (w 0x27c295404d920e 0x1b9c39583590a4e 0xd9427a804915c2 0x1b414d880080c3)) (q (w 0x50409886cd08ea 0x1e2403087c480cb 0x14007809680c3 0x3861508418812f) (w 0x18423a80170865 0x1634192891910ba 0x1e2200bc5b101c2 0x40437688050182))) (q (q (w 0x1ccc2a3810301fa 0x14b449b8b2d161a 0x94a030cbb50862 0x5c030885f1492) (w 0x28e42d8806501c2 0x143bb800f002a 0xa6200bc09705b2 0x257c04483a5064a)) (q (w 0x25c16c80170b5a 0x3c00a8a39030a 0x32c200bc013000a 0x1162d88b63008a) (w 0x2acc465841512c9 0x11422180f30a66 0x3c0028017014a 0x255c2e089fc802f))))) (q (q (q (q (w 0x66c5178a9e80c3 0x6241a78077056a 0x1b9407789130db2 0x18fa032c3b1053e) (w 0x20a060c8ed0ba2 0x170400381c502de 0x1b9439483b50182 0x244435289131242)) (q (w 0x3bc02a4007864a 0x8dc00381870312 0x504032835f00c2 0xa72003c3d7064a) (w 0x242c00382d90a3e 0xf5c007804d030a 0x1e00a8141000a 0x1a941af89210685))) (q (q (w 0xb640818b55053e 0xc9400380a51566 0x5c30883d70282 0x1400a804d1472) (w 0x178c2598a4c800f 0xed4142863f0ad2 0x1a9448989210dca 0x3bc02d4017864a)) (q (w 0x6143d3818700ee 0xe84436801710b6 0x23cc2e089010026 0x5c0ad82d8802f) (w 0x233c42d88dd007e 0x4c1d0886d064a 0xbb42ad4017809a 0x4c1d0801713d6)))) (q (q (q (w 0x1c47985c11202 0x150a003c005001e 0x309c2444017825a 0xd242d88091042e) (w 0x114c320403f881a 0x2d94481863d05a6 0x13b44ac876d0aee 0xe9406a819f0f06)) (q (w 0x2241bd832505b2 0x15629d81851472 0xe842d6837b014d 0x4c3bb824d00aa) (w 0x134047803f0a76 0x3c0038005002a 0xfc379844a807f 0x58a01fc007000a))) (q (q (w 0xf041e280558c1a 0x2d52030c08f030a 0x21b4192848f071e 0x1bb435486d71472) (w 0x21b2032c0c50e66 0xe8403b84fd0706 0x23744d08a2b00ce 0x4c03082d900ca)) (q (w 0x25442e0840d1202 0x134003803f11e6 0x1e00a800f000a 0x1dc0cd82270909) (w 0x267443580ef0dce 0xd9c51c80c90566 0x23340078015000e 0x105c3a18654807f))))))))) (q (q (q (q (q (q (q (q (w 0xc8418e8241049e 0x126c62c8aeb0eea 0x254c08186a30ab2 0xfc16c83a110d6) (w 0x236c22681410026 0xd9c3248831119a 0x16342e38015000e 0xacc3958412807f)) (q (w 0x1361b3832510ba 0xc2c030c54f1285 0xd9c1ae86e51372 0x19449789fe80cb) (w 0x1b9c159885d118a 0x1361b3804d06ba 0x1dc077805b0339 0x24645ae8559122e))) (q (q (w 0x13446082d710be 0x4c1b3803f0742 0x3c0028015000e 0x2d0c15986e6809b) (w 0x16b451c808900b7 0x14026839d12be 0x540038367001e 0x2c6420d825a809b)) (q (w 0x201427981150916 0xcbc192832d10ba 0x1ac4066406586ce 0x8cc40c88c310ba) (w 0x24641c3406580ca 0xe8403288c110be 0x1c009858d007e 0x13416c85c7002a)))) (q (q (q (w 0x28e428b8088807f 0xe744af85ad09e6 0x1c1b38005007e 0x245c2b3403f802a) (w 0xd9c466886b0282 0x1964da8adc809b 0x1942ac89b50489 0x272c0764065830a)) (q (w 0x26d437280770f62 0x19442e8b430706 0xe840268ab305b2 0x54003801306ce) (w 0xf5a01fc03f0886 0xd9c48583a100b6 0x184400a80070026 0x3c002803f13da))) (q (q (w 0xc940af8558809b 0x27b402683a107ae 0x14009803f0c22 0x1cd201fc007002a) (w 0x2a2c3b484770126 0xf0402a404d811e 0x2da02ac08f030a 0x16ac12786550cf6)) (q (w 0x1b9439485a71942 0xc7411d8775138a 0x1a8c35289130642 0x40c5aa829f078e) (w 0xe84435805505b2 0x1034009804d025a 0x239c418839d11b6 0x5c14f404d86ce))))) (q (q (q (q (w 0x15603b8768802f 0x7dc19284ed00b1 0xf140b6802312f2 0x1d9a02cc40d011e) (w 0xd4202dc187025a 0x1b241278003027a 0x3f408082c312da 0x1a04650805100b6)) (q (w 0x31439986ed0d52 0xcb448c8861100a 0x16341b3832f064a 0x4b402a4003881a) (w 0x217c5aa86cb00a3 0x1bac4898997018a 0xb64001835d0dca 0x1341b383a100b2))) (q (q (w 0x3c00a8007007e 0x5a001c013000a 0x2d0c19282d9074a 0x16b451c808906f6) (w 0x61402680030a76 0x540038367000a 0x1772001c00f007e 0xfec276826f17ea)) (q (w 0x268456180c30696 0x54002840d0886 0x614007803f000e 0x33c044404d8006) (w 0x24c03483fd05a2 0x38c009808f00ee 0xc026853b073a 0xd9c324800f000a)))) (q (q (q (w 0xe01f8015000e 0x13637589970189 0x242c1d083d71686 0x112c4888007002a) (w 0xfc002800313da 0xe0c0288b5480b3 0x1b944898ab305b2 0x1641d083d71686)) (q (w 0xc488844b13da 0x540038367007e 0x12bc31c4003800a 0xc7c1f5854d0a52) (w 0x2cbc59689210e52 0x40c35289130532 0x215c04b82d912a6 0x223c00780130742))) (q (q (w 0x14448889910de 0xc44d814d1116 0x1c022888c800f 0x1e001800f1136) (w 0x13cc18286a715d5 0x66c11387aa802b 0x44c00a80ef01ea 0xfc20282d8807f)) (q (w 0x13cc00983a110ae 0x18ba01fc88b10de 0x26d459787ab0aaa 0x215c4a986a50cfa) (w 0x4c55983a105b2 0x21bc003803f111a 0x222c00288911132 0x129c0078003029a)))))) (q (q (q (q (q (w 0xc5238003000a 0x9244074007800a 0x23c21d83c90cda 0xfe02f8769081a) (w 0xfc526894d02d5 0x17c0c2840d041a 0x1c0028003001e 0x83401f89b0808b)) (q (w 0x140c2804500be 0x291c0038003001e 0x2142001c0050006 0x22c05d8085156e) (w 0x242c00982a1088e 0x140c2859f037e 0xc0d682930332 0x2ad40ea8a84800f))) (q (q (w 0x11145c7400f830a 0xfe0cc841f0f72 0xfc0c281d505e5 0x1c00785c10026) (w 0xc0d28005030a 0x13743338654800f 0x1c09284a6801f 0xe0c280050006)) (q (w 0x2c0450382770561 0x2a8c35a400784ce 0x2c0400382310ae2 0x1e2bc8a2704ce) (w 0xfe190828d0769 0xb52022c5bf1049 0x4e4186821d03c2 0x12c00e82bd13a2)))) (q (q (q (w 0x343ce87328097 0x100427684930a52 0x2c54077808f005e 0x265c4ef400d88e2) (w 0x14636b8170805f 0x235202ccb710a25 0x120c22f4027804e 0x77202dc5f10bda)) (q (w 0x2d3c0b685bd0a22 0x6245aa807705b2 0x8ec1a986df0cfe 0x14f415e85a30b52) (w 0x10ec1f3405f881a 0x1961818a5307a2 0x19e22984ed0399 0x1ea419485230f75))) (q (q (w 0x14da041c2d91106 0x20404584770a7a 0x23c2068a8b0ed2 0x16c46138ad28103) (w 0x1cc2042c2170122 0x8bc46c4089957a 0x1124467408b93ba 0x23c1a340918f7e)) (q (w 0x21e2068087081a 0x4a049c2810025 0x1e0c00940978e6e 0x29e4848012814b) (w 0x4a060cb370025 0x5b4009402b8056 0x31655e80128187 0x4a064c3850025))))) (q (q (q (q (w 0x1c40094035806a 0x336234801280e3 0x4a067c1c50025 0x17c00940d5877a) (w 0x226044801280bf 0x4a03ac0750025 0x384009407d80fa 0x38614982708027)) (q (w 0x14e2071ca370c65 0x276a072c5350e32 0x17043fc40ed8402 0xc079c7f501e3) (w 0x50c0f940f79616 0xb6c102820306c6 0x208c334834d06a6 0x1b9403689b90db2))) (q (q (w 0x6fc01e82530f82 0x1f7c04280130fde 0x16c43f487f10fe6 0x1694203823b057a) (w 0x1ff43f3853d130e 0x2c2c0018a510fea 0xf607b85b105fa 0x6fc23a82a70831)) (q (w 0x16c43f487f1036e 0x11d4411806c81f7 0x13d41b2804880db 0x1e1403687c113a6) (w 0x3ec12986e70026 0x1f9c2c680850fde 0x16c458587e90fe2 0xc3fe80f7007a)))) (q (q (q (w 0xfb407040139616 0xd9c3f786571442 0x1341ae403d8ffe 0xc3f487e714a2) (w 0x2bfc0a840499616 0x6dc0df84470102 0x1fa43f8808f0092 0x8ca024cb0b0006)) (q (w 0x1fa43f887ef14a2 0x1f9c3ff80490136 0x170458580030ff2 0xc17e87f50026) (w 0x14b2009ca8f1616 0x272c15f40498366 0x145c57e86e5090e 0x18ba026c325091e))) (q (q (w 0x2aa4078406180c2 0x1843d1406d8fea 0x26e45598047136a 0x1ffc1b38b430dca) (w 0x1fd43f3801300da 0x2c2c0018a510fd2 0x2be40dc406185fa 0x264c3fc89d7136a)) (q (w 0x4c03081990fd2 0x4e5478b0b0006 0x1862218b85081d 0x4c58580031269) (w 0x1b6585827a8027 0x24ea040cb0b094d 0x163c3a2812d00aa 0x17c28a8bf680ab))))))) (q (q (q (q (q (q (w 0x17e29e877b081a 0x23144fc8395030d 0x40c3e9805f1276 0xbf40098c97008e) (w 0x17c1d48166810b 0x56404285c10fae 0x11c47582bd0206 0x17e17e8013192e)) (q (w 0x4a042c4bd0f69 0x225c5a7409b992e 0x103428a88a903ba 0x13b41af80a881e3) (w 0x184449d8ae3053e 0xad44c2845301e2 0x4c0cf80550fa6 0xa92078c10311d6))) (q (q (w 0x3c600980f10646 0xd7c3798bbd053d 0x2ef40e840a98152 0x1f5c054851501ef) (w 0x11c08188eb033e 0x102a054c01305fa 0x3c42e080a90646 0x3cc02f809b008e)) (q (w 0x20400982fd1216 0x9f42e084b080bf 0x2a3c585805f0153 0x2c2c03687e880bf) (w 0x3c654787e680db 0x2d5400e81e100c5 0x4a031c6cb02e2 0x17e02f80fb9576)))) (q (q (q (w 0xbbc042c085008d 0x4c17e88f300aa 0x2c2c25382bd00be 0x8ec300405581e6) (w 0x24041b3897f0a3a 0x14f402f80550b82 0x129c48588eb057a 0x2aa02ac0f31616)) (q (w 0x184449d84f31166 0x2c2c25383670b82 0x1545ed83a910d2 0x2c2c48584a701e6) (w 0x2a3c475853d00be 0x97c2e5814a80ab 0x23cc1b384f31166 0x2c2c05440fd8b82))) (q (q (w 0x4c55d8a8f00aa 0x40c07a808480ab 0x2b944bc408585fa 0x19a054c40d078a) (w 0x1da454584e900ee 0x1a1405b4067881a 0x1ca418e8ca11166 0x244c14f89c50dca)) (q (w 0x19c09681870d4a 0x237c04280a9008e 0xd9c17e85c11042 0x33c0618064810b) (w 0x23c042805702e6 0x29dc02a810f0026 0x24bc023408580be 0x76435187b916aa))))) (q (q (q (q (w 0x184407e81410566 0x43c53b8367010a 0x17c47580811216 0x32a040c05505fa) (w 0xd9c4c480771566 0x7bc21d802c810b 0x2145908019019e 0x25c0478bdb02be)) (q (w 0x2c2c25388eb0102 0x17c53b8055021e 0x19445fe80368033 0x93c33d875f0c2e) (w 0x3a465084f909ee 0x278c3ba86e5001e 0xc8418e81e30476 0x156424d86a31226))) (q (q (w 0x18440a0815f1236 0x43c53b83670032 0x163458588eb094e 0x15402f80130c6e) (w 0x3ca007ca8f0102 0x242c25381ad151e 0x4c55d800f1616 0x2d540968066801f)) (q (w 0xdcc03d806e8033 0x29742c5897705ca 0x4ec37686a90eea 0x3164399872b027e) (w 0xb607a84f30a56 0x11c08186f30589 0x2aa417e87e70136 0xc8c06e4037801e)))) (q (q (q (w 0x216c22c817a80ab 0xaf43ff88f3119e 0x2234157888a80bf 0x254c4d4878080df) (w 0x101c2d5868280f7 0x1ba040c5a90b4a 0x1ec2037c7e90206 0xaf4177807b1902)) (q (w 0xd3411d8080810b 0x195c3f784590132 0x1bc1b380850fe2 0x26c02386f300be) (w 0x2aa42c682fd1616 0xaf4009800f0a7a 0x3e41624037806e 0x17e17e80470f52))) (q (q (w 0x1c5c19180f91745 0xda048c0910f7e 0xf3c1704037951e 0x1d840328995171a) (w 0x15544e44065951e 0x1efa04bc1031386 0x216c04b83231902 0x2c2c44d87ff11e6)) (q (w 0x25e17e80470026 0x35a04dcc810025 0xb4209849d0142 0x40c04d87a90646) (w 0x21bc3f388750f16 0x2c2c404887910ee 0x48a016c2fd008e 0x244c34986cb013a)))))) (q (q (q (q (q (w 0x29740d586e50dd2 0x40c64087b112d2 0x230c460879306ce 0x26e44587ef1032) (w 0x325c023807300d9 0x52036c2fd0026 0x8ca039c99d00ee 0x91403987a30646)) (q (w 0x325c547806d1902 0x1eca036c01305fa 0x1fc416b8b591902 0x25c016809b00da) (w 0x2c2c54780b900ca 0xdc64b80471552 0x4e17e8013001e 0x4c016c0b90bc9))) (q (q (w 0x3e07d800f1616 0x4e19180f91799 0xde1d889bd15b5 0x1e8a032c1030f85) (w 0xe243f8406d936a 0x3c0218a8f00e7 0x2acc04bcb0b05fa 0x26d412289028137)) (q (w 0x2763fe80470a32 0x1ffc0718a1d1685 0x5743f78459013a 0x2763fe82fd008e) (w 0x21c4e984a90f81 0x1f943f387e9013a 0x2c2c00780430ffa 0x2a3c17e809b012e)))) (q (q (q (w 0x16602c8af6810f 0xf63fe8a370079 0x3ac0bf80d10175 0xd46068029025a) (w 0x1fbc22c803d0162 0x1fc401983a300b2 0x6640df859f1662 0x1ff43f2808701c2)) (q (w 0x10c3f487e705fa 0x582014cb0b001e 0x38c1b383ed068a 0x14a01ac7fd0ffe) (w 0x5743f780350a32 0xbf43fe87e501c2 0x1f9c0148b3d0fd2 0x21c585800f0086))) (q (q (w 0x26640244029951e 0x12602087fe806b 0x1ffc2d8803504a5 0xbf43fe87e50082) (w 0xdf201ac7f10fd2 0x442020c04f036a 0x10401e814f0796 0x2cc40388af90066)) (q (w 0x1f943f88035037e 0xce3f482fd0ffa 0x13c28c80cd06f9 0x29c201ac7fd0092) (w 0x1aec360813703e2 0x1b644b7802101be 0x1b9409a81331372 0xd943b8827f021a))))) (q (q (q (q (w 0x15242c680350f82 0x8615e87df0ffa 0x6e422780c1117d 0xd64da82930332) (w 0x1f9c3f480330042 0x10c17e87fd0fca 0x2a3c0148b0b001e 0x10c54782468043)) (q (w 0x86010800f1616 0x1eaa014c9c10615 0x320437980470446 0x8417e8b0b192e) (w 0x82019cb0b0fd2 0x2e24400403d992e 0x320401040418e96 0x2c2c11187a88087))) (q (q (w 0xfc0854049808e 0x1b944618819007f 0x26e41b181410ea6 0x274401b858f0da2) (w 0xb6c0218049057a 0x11c08181670082 0x15242c682fd007a 0x8405386490c6e)) (q (w 0x74a020c77b001e 0x325c6408047048a 0x1bcc02087e70fde 0x10617e80210066) (w 0x122029cc810f45 0x11c02189690732 0x14c17e8b0b007a 0x8402083230de6)))) (q (q (q (w 0x166c5a740418066 0x4c403b866106ae 0xdc2c7874506be 0x320402440718042) (w 0x1f3c606837e8093 0xc6c323857f0732 0x12415e815900e2 0xf402381030c56)) (q (w 0x3c01980410de6 0x329a03bc2fd0042 0x21d400f8459172a 0xaf452d8070803f) (w 0x2943908759003e 0x101c02381030a6a 0xf412185b50b4e 0xbf401986f30082))) (q (q (w 0x1c744e2815480e3 0x161200fc875003e 0x7c640896908b2 0x90c2d3840700e2) (w 0xf402381030b6a 0xbf458580210de6 0xbf40248020803f 0xd843a9810a8093)) (q (w 0x1b44461881906c6 0xaf44e88121006e 0x18dc2a4858d0092 0xf402381030c92) (w 0x5dc1e9821905fa 0x25d2038c00f0042 0x181c02488f7057a 0xf4c038831b0c8e)))))))) (q (q (q (w 0x7c4a4858102ee 0x3c01e804700ee 0x14d401982fd0042 0x14a00fc6f30082) (w 0x11643ab8715133e 0x1fbc64b804701ca 0x104379801f0fce 0x7e17e8021001e)) (q (w 0xf6418180930ac9 0x6540ee8a670afe 0xce010800f081a 0xb5c02a80430f65) (w 0x21dc15e8b0b111a 0x7e00f87f10066 0x260c4ec862b19bd 0x15e402785b1019a))) (q (q (w 0x2a3c0078021003e 0x2a3c640859e803f 0x7e00f80211616 0x2c2c43780e51115) (w 0x2aec00f4033801e 0xd9c1a6401f8042 0x1f9c01d80188083 0xeca00cc8771616)) (q (w 0x53c29584fd0ba6 0x244c03386e50e52 0x21bc00c87e70076 0x2cc200cc8771616) (w 0x2a3c01d404380b2 0x221443a82590077 0x1634585880910ee 0x12600f800f0a92))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136352328269855),(2,1117019714067316767),(3,626472924403044519169104150642),(4,7890565455356656166736593024065546),(5,10505725093935134790259932359498963096591505956874),(6,571996912770751058092400836639),(7,129208052826167),(8,1053922586415644778),(9,309519769648685224554079191065),(10,351612753667989165536545333270),(11,53339715418759613272375470605117677590),(12,2810213797662590388231452839502076674503557175),(13,85315159272417455037011896745006965187313896180146205),(15,1139539910824190007),(16,136355213951031),(17,1490998),(19,128657893703713),(20,1544765462204956694),(21,127558852821161),(22,132506185105441),(23,1932106369058725905),(24,2810231495170584115653409639808364786073452658),(25,916146661838887459332689494071),(26,74962293187205756420104225),(27,215421214094086426220741001247),(28,1139547610627752038),(29,1008911882129981473),(30,129207046193207),(31,18582182823835661894283655779390607644306715955634799454208032),(32,11585118263981107462186),(33,71032657030098368007921697),(34,15704399907),(35,14362787926),(36,581899526353645297332184891447),(37,51509917566327511716495674917269979151),(38,11053877410920335047891000441400446361432643526688),(39,139104395567159),(40,130870463116266168224366623),(43,131956093378672),(45,916177787546131378791088799762),(46,5132046387553455106687388921094171),(47,41875225666782609493293474889108742176),(48,132506251952287),(49,3457004807909685036328169793717562286308327455),(50,309511306134885213076501815325),(51,581898012834786701848747442207),(52,1053968766440915078),(53,9298167925029865488417),(54,123705661571096),(55,304929226118659872957430184508468146659360),(57,614090803299731630316943835166),(58,16175128788),(61,2535526531840143661293822783258655),(62,15503884433),(63,1282428977981055134433472318025219496625831967),(64,581900129045392941349270601788),(65,614082943879771398753428652087),(66,41376643243618872256968639806085267487),(68,8855477611149120323696),(69,76473745587089785239273586),(70,75264524664630714949877933),(71,1794187),(72,5111707007921105828482542215815218),(74,1121520566727778418),(76,1418702608608747552),(81,14429634695),(83,136904701657257),(85,284745856294081232413839851546),(86,14351814606019314769930),(87,5111707018196643172748769666269206),(88,127007083077774),(89,86749061111011032009195535),(90,72543850833281343355224119),(91,67797768039999964398932169738355474454),(92,1974417),(94,55011400998170455609442335),(98,15503999111),(99,127008694263950),(100,136905372786833),(103,131951194398832),(105,7626953603620931740164171552456759),(106,132506654998697),(108,76473450407672054086549618),(109,1932061834408574990),(112,704545),(114,916146661986501892092209881143),(115,66498779238543056822280332),(118,50474866843942231130456086),(120,12482723870),(123,338961118836927814845204875627904517799967),(134,299616248522722925113529073690),(135,131951999467550),(139,563003284097794077),(140,2332739578539458082276755456147488),(143,9664471073),(148,5131994359914743256596150453985312),(163,8855301933377975492641),(166,8043645209524696244251),(169,139102986346675),(171,1008903634921177121),(172,29318849468124207614500886),(183,193528073035808),(184,93695994163116321102151711),(198,9335174019114646044786),(199,1139544862251368668),(200,571996610391573586907226447931),(202,15503802503),(207,26296534919090934823247901),(208,3200327095783662961285102984577254770002280465),(209,86745039725303814443991066),(211,626470506182447896485069824147),(216,187),(223,1008911880251637793),(228,1824012830304206920),(236,4868318102953192130084776423186457),(238,1058466873409618054),(244,91819019944070),(250,95117554827398),(253,1747451636638908488),(254,8117400657879807271056),(255,194620672491619),(259,1324114368224616454),(261,136904701657289),(265,10505680474750054669412210551738883693013318754322),(272,16107044894),(274,1085496168158019782),(276,224307486441571),(277,14351832620417824284678),(278,42041886290876859221802490538449584326),(281,37782510941170765541081120),(284,15503515783),(288,170159794802573447013674270624883251871770),(289,15772000427),(290,963870386419859479),(293,284753715308100463677694885914),(296,284758249185828961997027688479),(298,284758249185828964745806757919),(300,2535585958705792232934540560318496),(303,37782916774043986778521632),(307,1121528813870252205),(313,4612122900030191558685),(319,284745856257174233466464870422),(342,42041886266112918804089874116831273019),(352,139104395960477),(358,37361029557394780168056576227783341733437218488351),(359,1751918947952836614),(363,8265123232001669980187),(369,6368961373795884011951493940174897),(371,7869884441453393921042701894287377),(375,37783174906860529969782809),(379,136904768463029),(380,128657491886151),(391,1135044011470176468),(396,26297162157928486757777430),(411,71947000857817277339220382600986361878),(414,7342241038334381260822),(418,3449203),(430,11806479192865622130720),(444,124528251687765580307496985),(456,623997044324473749823011897524),(459,963203790936997240536834424849),(460,34759975013187610776698911),(463,41210611604507597074152461537741357085),(465,1187983),(466,8634112154476527411223),(469,47524647472957889377966116950988480543),(470,9335174000970690699378),(486,8855491097759551512599),(490,131957100085276),(513,1670888794243072032),(539,15772475506),(549,16108044518),(554,138554573144188),(555,128657893761120),(588,309504657079788835163043348512),(602,623992510224929416717212721184),(608,13873000950870357991480),(617,1666451723256750181),(638,1135012671697158205),(649,121510733349021),(651,36573585126059736060846112),(669,15705358563),(671,15705333875),(686,128657960812568),(695,1670871199909281824),(696,15503794342),(699,990912325082046578),(712,126035128862779262621941786),(714,986406529988247702),(718,1139543211708727453),(726,128658297323616),(748,1121528813870096557),(754,123158188392481),(761,131957100593242),(767,134154512908402),(780,14905527722240192970804),(782,139104933027954),(783,136905641074802),(784,711652309847171095),(786,139104664068210),(792,1135030266030686301),(805,98967590625448),(811,9298167939323516395550),(813,539779337260333621221463228444),(820,11437499272096421175334),(825,14315123789751604543522),(830,3449143),(831,3514655),(832,3547451),(848,8855477610053836783760),(856,8043744286519219970071),(859,3186983),(862,215511796105318),(863,32040223802813787805122570),(869,10551929453568162258958),(876,3383611),(889,1925339),(890,127558852329607),(891,3219811),(898,711649014735487006),(900,3187027),(906,3514711),(908,111829881506892948957519927),(913,1121528813870399654),(914,9335106470618532126928),(919,1540278906819895327),(920,1080944184179867760),(925,9298212975316300472413),(937,3416435),(938,810742502202261534),(952,11806208973589243494429),(960,94905288935630121780789279),(968,10551974491763392094230),(978,1008911879848075288),(983,128658297012282),(989,1540278906014588953),(1025,9335174029561348718773),(1029,837749804301860922),(1031,864771402066083904),(1046,139104395993248),(1049,9298244509318174744777),(1057,9335174030106943537182),(1059,9298240006267967209642),(1061,128658296782878),(1062,2535585955985303143781221217329166),(1069,9298140900131283918875),(1111,86446239585456102966550550),(1113,37783101264017565484982304),(1147,103371201177208933120139334),(1161,3383583),(1163,2398346975798534291481),(1165,10551947470165694996502),(1168,3449209),(1178,16643981342),(1181,8486484160886587252763),(1186,1139531664017686696),(1192,138554170458236),(1193,86441553801713007995387935),(1199,128658297274458),(1201,86441775180659589822799886),(1216,8633940996796946661425),(1218,1139547609016713330),(1220,19647258394216945615552526),(1227,3514721),(1230,309519467786282299260091490318),(1234,1040418382992457758),(1235,2842939),(1237,707150362641645626),(1242,1843353),(1244,3383607),(1250,3449175),(1253,3383639),(1255,2547999),(1256,11437499272096421175318),(1260,9187564043223227007144),(1262,1139547610090455154),(1271,1053941280395296874),(1275,131957100101662),(1292,127007552815239),(1293,3383667),(1295,5050916748228279694518374927663136),(1299,1139547610493157490),(1308,183),(1313,11437373169657520111647),(1315,128658297061440),(1318,16174973137),(1320,9150449851754554531870),(1322,1035933474257379361),(1334,9298023790046486437952),(1338,11585073225236054728730),(1344,131957100642400),(1351,159),(1352,1932094823784398922),(1355,1728712),(1361,1810632),(1362,1810641),(1363,37222846487516248754299395634682298512),(1365,12885426206),(1372,76473561092630749182853276),(1373,2040033),(1388,15237528551280588808214),(1389,11437373169657520209951),(1391,12765561280206010277919),(1399,309504657042854804172140847118),(1406,4464634519132641361952),(1412,1135039612953886928),(1413,193),(1417,8265123235304366096417),(1430,3579028655864109285398),(1434,1121530463808970936),(1440,131957100331066),(1445,235851083202582),(1448,96768433111182),(1450,10551929453568162258970),(1455,15200680102428179562528),(1458,1139531664151781490),(1460,9187564045425672847533),(1470,1932107468168159302),(1472,131957100380224),(1473,9335137963375833579550),(1474,1302671),(1487,1139544860841803964),(1499,123158188458017),(1502,8855419042361449373723),(1504,9298280541963685781712),(1508,34759827362673827502284825),(1509,777500097263769101223275757627),(1510,309519768837001462063827255318),(1511,9799065630),(1521,103674724075314191601696800),(1529,9335174029561348980936),(1532,16711950536),(1542,139103053611165),(1600,2039961),(1609,16711868616),(1611,2040023),(1616,11806479192865622065184),(1634,5050916748228279694518374927654944),(1635,1135039612953878729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x92a029c06f1135 0x1563ff88cf10b6 0x1663f787df04b1 0x2d545de828900c5) (w 0x18c02c87f080c7 0x134c1ae8ca10642 0x19fc33e83450dca 0xd3436f86dd0db2)) (q (w 0x2c2c029805506ce 0x7c00785490b1a 0xbf40238049057a 0x8ec32582db151e) (w 0x7c0108847014e 0x233a02ac6f3001e 0x84a02cc7ff04aa 0x17c405b845b1166))) (q (q (w 0x1c5c3998759059a 0xdc19b831d0642 0x230c3f788190d62 0xaf417e80471192) (w 0x22cc2b7406386ce 0x1ec27980e50ff2 0x11c2a4858d00c6 0xd9c29a82bd05fa)) (q (w 0x1fc403d88c080e3 0x1634029805900e2 0x14d415e82fd008e 0x2c2c02a8a8f00e3) (w 0x101c024800f003e 0x15637982fd008e 0xd9c26c89a70699 0x92c0a087e90cae)))) (q (q (q (w 0x2a4203bc459057a 0x39412887570cae 0x1dc11d85a50a6a 0x1634589806b08b2) (w 0x12402a8a8f057a 0x1bcc00f8b0b080e 0x15617e8047001e 0x8464b8049008d)) (q (w 0x1a04020404985fa 0x39412887590fd2 0x1640388b1308b2 0x8ec02482bd151e) (w 0x1542d185a70a6a 0xbf45858c97008e 0x1bcc00780210b1a 0x8a2020c01f0b7a))) (q (q (w 0x230440c8063059a 0x11c46488c3119e 0x320402f404985fa 0x8464b86f3003e) (w 0x1fc432b8cc480ab 0x1bdc0ff8059010a 0x163458580530d7a 0x171c379801f0a92)) (q (w 0x1040108c97008e 0x15415e82fd001e 0x2c2c06485e5151e 0x1060108041001e) (w 0x11a02cc4f31989 0x53c3e4405f897a 0x2aac15e806704e6 0x2c2c437888d1136))))) (q (q (q (q (w 0x10340ca81f5003e 0x18e047800f0082 0x1f7200cc01f0031 0x19c081814f02b2) (w 0xd9c45940678ffe 0x1df2033c06704be 0xd9c0818655066e 0x19c46888dd0fe2)) (q (w 0x13b40318019057a 0x7d40ee804700ae 0x6542d58c97151e 0xbf4047840d0b4e) (w 0x7c010800f0b1a 0x14a00cc0410486 0x21bc01e8047151e 0x6400f82fd1616))) (q (q (w 0x325c08c804680a7 0x21dc442887509e6 0x15242c682fd1012 0x6400f8021001e) (w 0x233c1cc87fe80c7 0xdc18e804880cf 0xbf402382bd00f6 0x1164040404986ce)) (q (w 0xd9c02487ef0cae 0x104121854900ce 0x14c03882fd008e 0x6401e80630b1a) (w 0x2a3c585800f003e 0xcc27984028033 0x2c2c446889b1116 0xaf464080908067)))) (q (q (q (w 0x1ec40738630807b 0x2302024ccc500b2 0x4b450d80490e32 0x4c65080ab0dca) (w 0x154019803d06ce 0x9940238aa30a6a 0xffc526808d050a 0x2da42ec8c970862)) (q (w 0x6437982670b66 0x7c007802105fa 0x10c0fa40198082 0x10340478195151e) (w 0x64020800f1616 0x1c8410080508067 0x1fa41d18adf16a2 0x13cc22c81bf02ae))) (q (q (w 0x223444d888b151e 0x38400f8b0b10de 0x10412180330032 0xee585803a807b) (w 0x10e0de8c810f49 0x40c16b80ed16a1 0x6fc0ab87f10746 0xec12180e11616)) (q (w 0x10c46e8367151e 0x2c2c01e803b057a 0x64020801f0042 0x10dc0108abb0066) (w 0xc039400f801e 0x1a200cc2fd1616 0x112a00fc00f08e6 0x12c5aa4021801e)))))) (q (q (q (q (q (w 0xce0b881030d96 0xee0078b0b1701 0x27da01eca8f14a1 0x845858005151e) (w 0x82c6494005801e 0x1b9401f40418a7e 0x26e41b083630ea6 0xaf456d80370da2)) (q (w 0xc8c64087b6807f 0x2384412803f0087 0x18dc32485490b7e 0x2d040028041008e) (w 0x27dc17e80210076 0xe642f9403f801e 0xf546068bf28093 0xf3401f88d702b2))) (q (q (w 0x11c29f820b13ee 0x2d0415e80050082 0xbf400780210076 0x23c024404b951e) (w 0x3144fb803f016a 0x1402080470a7e 0xbf400780211682 0x2a0201fca8f0096)) (q (w 0x27dc00181ad1576 0xec01f8a8f1616 0x2dc25a403f801e 0x2fc38b87330426) (w 0x23540088337059a 0xc7402285bf11c2 0xaf41b380370642 0x23c02b80888023)))) (q (q (q (w 0x16fc2ae8010806f 0x1ec2f9808f006e 0x1041778047079a 0xbf44fb8003018a) (w 0x115401085490a7e 0x2e045a082bd007e 0x465478b0b001e 0x16fc46b8a8f028d)) (q (w 0x2aec001403f804e 0x2a3c585803f13ee 0x3c2008c00f0022 0x200a020cb0b0006) (w 0xbf44ee808b05d6 0x2d02024c011001e 0xc555404b801e 0x2a3c00c40519616))) (q (q (w 0x2c4606818e8033 0x16fc01340538746 0xc110800f0032 0xbc37540199616) (w 0xe2c4f7402f876a 0x289c1d68581071a 0x1e644c0802f0636 0x187458580530b7e)) (q (w 0x4400780490a76 0xecc2e98b2c805f 0x40c5aa89130dca 0x245c3db84bd008e) (w 0x16fc1ea812f06ca 0x3c02582fd005e 0x3c22b803b0032 0x126261807c805f))))) (q (q (q (q (w 0x440178a8f021d 0x187428a818e805f 0x1fe464b80f680a7 0x4400c802f151e) (w 0x14c00d87d680ab 0x20a4025805509aa 0x325c02388f511c6 0x1fe4585889511ae)) (q (w 0x64007802f151e 0x2c2c01f82fd0022 0x2a3c3ff401b801e 0x6c0078454805f) (w 0xd9c00b835c80a7 0xb9c0598396802f 0x1244c087991312 0x11458588e106ce))) (q (q (w 0x16fc64b80470206 0x6401d802100a6 0x11617e800f0096 0x1cec48988b316bd) (w 0x3c17e8b0b0756 0x5a02ac5bf06ce 0x15402287b70646 0x325c023801b0206)) (q (w 0x6401d80530b7e 0x6e17e800f0096 0x16fc00d8a8f1349 0x1a8200dc0210022) (w 0x1cc411c8a190092 0x11602b808f019e 0x2ef44a984f30345 0x12f402380450be6)))) (q (q (q (w 0xd9c010801905fa 0x23d401d804b00a6 0x11a00cc00f0036 0x76401b8017001a) (w 0x643dc832301ea 0xec025801105fa 0x88400d80530042 0xfc0078a810036)) (q (w 0x12006c00f1616 0x7ea002c00d1576 0x4a4167863f07de 0x140c24381351242) (w 0x2bf4374810509da 0x1dc413f8517021a 0x2fc0d387c106ca 0x1404780c50e0a))) (q (q (w 0x11c3f987df14a2 0x144007853f0322 0x10458580030ffa 0x10c417c400d85fa) (w 0x16745f1812911ee 0x6440238a51000a 0x1ff4028800f0a7e 0xbf40208b0b0006)) (q (w 0xc007884b001a 0x1fbc1cf87c11616 0x212c05c81bf001a 0x2c2c00182fd0fe2) (w 0x2a3c020800f000a 0x91456c8378801b 0x110c0c889b50f46 0x14fc00280511096))))))) (q (q (q (q (q (q (w 0x29440068041001e 0x2c2c00187fd05fa 0x440cc882c8023 0x36547800d000a) (w 0x4a43aa843101a9 0x46160804f16ca 0x2ae40e482db0c31 0x13b424385030872)) (q (w 0x181c4cb85290a5a 0xd943b88afd0dd6 0x2e43c280110f82 0x29443fe87f31096) (w 0x3c17e87e70fe2 0x14458580030c92 0xb4547800d000a 0x1d2008c0051616))) (q (q (w 0x251431285ff091a 0x110c39280d50eaa 0x2c2c001804f1096 0x140078011001a) (w 0x325c0c6400d951e 0x277404582e902a6 0x5e54788428023 0x2cd200cc03300bd)) (q (w 0x80431586690636 0x14fc053856113b2 0x1eda00dc579009e 0x2b6c07a8047097a) (w 0x8615e82fd13a2 0x258c023805d12bd 0x107404f807f0312 0x1b94294852d076a)))) (q (q (q (w 0x1b544dc867f132e 0x1ebc5858a470042 0x2e43cc882511c2 0x14ec01c85c30022) (w 0xbf4002800d001e 0x14006804f002e 0xe42d685c30086 0x340078b0b148e)) (q (w 0x3e401487ba8023 0x2df43d840178f52 0x5c00d8bc90daa 0xcec5cf8c97008e) (w 0xbdc59a83f90636 0x8041e989d90c56 0x14fc2b0855f0056 0x15e4027800f05fa))) (q (q (w 0x8b200bc005001a 0x40c24680d9067a 0x10c4526843f154a 0x2a3c00380470fce) (w 0x2c2c43b80b9192e 0x4400b861d05fa 0x53200dc005001a 0x10fc0818b2d01b2)) (q (w 0x325c00380470862 0xbf4585888d0172 0x4400b8a8f1706 0x3431b8005009e) (w 0x26142b88a96800f 0x2b6c52182b50402 0x11c2bc8a270636 0x196a010c2fd192e))))) (q (q (q (q (w 0xfac276841d09ce 0x14b409684530902 0x2d5439784a50a52 0x19fc38a899712a6) (w 0x40c0cf80210daa 0x19245478b83000e 0xab418d8637009e 0x6c17e8c97008e)) (q (w 0x15e400b8a27001e 0x1e00680050022 0x1e0038abb0019 0x1c6408abb176d) (w 0x212a003cb0b001a 0x2c2c001800d951e 0x7c2ca4011801e 0x257c051812d011e))) (q (q (w 0x1b643c0804714ea 0x1b94077884b074a 0xbf41ae8bcd151e 0x291c003895106ce) (w 0x3c3d782bd1616 0x244c00482e6802f 0x328405586e5027a 0x2641288e106ce)) (q (w 0x1b7c09e807901b5 0x1e6400482e30016 0x62004c8e1104a 0x1b7c36e867f0cfa) (w 0xaf417e8597069a 0x129402d400b8b86 0x943a989c5109a 0x1a8c3528001003a)))) (q (q (q (w 0x1adc3848397040e 0xa1c24c40018ce6 0x200cc367047a 0x2bba000c2bd0602) (w 0x3fc056822b00f2 0xc344e783968037 0x6433980010036 0x237c3da87970016)) (q (w 0xd9c00485c31042 0xc84191831d057a 0x1405c8017001a 0x2c2c52387af0022) (w 0x16b4007800712a2 0x170c52a4001801e 0x2c2c00080270b5a 0x2aec0084001801e))) (q (q (w 0x25418740018002 0x429d8007000a 0x2672004c011001e 0x93c14586bf00f2) (w 0x50415b83510482 0x257c39d80990f02 0x171c47087990012 0x1ebc003895106ce)) (q (w 0x2e40008b0b148e 0x246a000c005001e 0x1a8c3c0835d05fe 0x13cc2c880990dce) (w 0x170c004895f1276 0x1c4a883670002 0x2c2c0078a470f5e 0x2655d85ac8003)))))) (q (q (q (q (q (w 0x34008800f0002 0x47c0044001801e 0x3c00880b90002 0x13042b04001800a) (w 0x24843348201126a 0xd7437286e91372 0x14fc58580030002 0xc17e803d001e)) (q (w 0xc003802f1616 0x2602080511616 0x2e5858005005a 0x2c2c0018007005d) (w 0xf4c5e7842c801b 0xfbc276804d0aee 0x14a40238431083a 0x1f0431f80d30a5a))) (q (q (w 0x26e449089970fde 0x1ba43758233022e 0x1fcc3f8835d0dca 0x417e8a510ffa) (w 0xd9c0058b0b0006 0x2a3c0288041001a 0x2e5858005005a 0x70c58485690105)) (q (w 0x10b403080c707a6 0x3c3f38b850886 0x2c2c0018001000e 0x1b2006c0050016) (w 0xf4c1ef80470f76 0xc437282251396 0x29443f487ff06ba 0x14000800705fa)))) (q (q (q (w 0x3c0058b0b0006 0x26547800d0012 0x1454780350fd1 0x2c58580030002) (w 0x108427240038012 0xc642298b090013 0xf4c55187c9029e 0x9cc047820103d2)) (q (w 0x1c8c062855f0416 0x15e429f82bd00de 0x1fa4081888d1136 0x2e17e8c97008e) (w 0x15da006c2390de9 0x23c4078cc70a26 0x13cc05e80148023 0x68200acc97008e))) (q (q (w 0x29b43e48791025e 0x54445801109fa 0x22343c681030016 0x2c2c437889b0fd2) (w 0x2e42e3800f000e 0x3417e8c97008e 0x400280030af2 0x2623680088017)) (q (w 0x26ac405830f1612 0x15e42af84d5011e 0x3c29f820b1546 0x40028003000e) (w 0x21dc3f38103015e 0xbf464b8047000e 0x2d2c36a40118006 0x1c8c100810302e2))))) (q (q (q (q (w 0x15e429f855f07a6 0x53c0048a4c802b 0x1643f7808f0e0a 0x4400a87f10ffe) (w 0x2c0068c97008e 0x82c55185790abe 0x4001853f1782 0xbf40078005000e)) (q (w 0x1f1c2828a1e8013 0x4002888510ee 0x2c2c00384fd0006 0x1f740818158801b) (w 0x1e82008c8dd0ffe 0x331200ac0651902 0x543f887c10a0a 0x3415e80110026))) (q (q (w 0x325c02380070012 0xbf400080050006 0x7e455340098016 0xbf40fe83910682) (w 0xc0008007000a 0x1fc2008cb0b03be 0x265c5e5816f115e 0x1b9437589130db2)) (q (w 0x4427e800d0762 0x123459a86210636 0x187c24984c3092e 0x2c0048bc1149a) (w 0x2c2c64b80b9008e 0xc007800705fa 0x265478001000a 0x240028b0b0059)))) (q (w 0x244198bf88013 0x1400380010006 0x6c451c8023001e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h102 h103 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3981 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,(R u98 Z1837 98),(R Z2962 u123 123)⟩,⟨⟨(R u103 Z330 103),Z4062,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u95 Z1172 95),(R u34 Z2122 34),Z3339⟩,⟨⟨Z530,Z4164,Z530,Z530⟩,Z1349,Z2343,Z3651⟩,⟨Z722,Z1538,Z2682,Z3895⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),(R u103 Z1985 103),Z2995⟩,⟨⟨Z372,Z4085,Z372,Z372⟩,Z1218,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3460⟩,⟨(R Z588 u44 44),Z1399,(R Z2380 u102 102),Z3741⟩,⟨Z781,(R u127 (R u95 Z1597 95) 127),Z2745,Z3918⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4023 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1046 u23 23),(R u103 Z2044 103),(R u108 Z3111 108)⟩,⟨⟨(R u1 Z411 1),Z4124,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R u108 Z2262 108),Z3524⟩,⟨Z634,Z1441,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z807,(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2811 55) 63),Z3940⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4042,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2088,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4143,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1296 18),Z2320,Z3596⟩,⟨Z664,Z1501,(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1790 103),(R (R Z2909 u119 119) u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,Z1872,Z2966⟩,⟨⟨(R u103 Z335 103),Z4068,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1197,(R u34 Z2135 34),Z3385⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),Z2355,Z3697⟩,⟨(R (R Z748 u31 31) u47 47),Z1542,(R Z2697 u114 114),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,Z995,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3003⟩,⟨⟨Z387,Z4097,Z387,Z387⟩,Z1225,(R u108 Z2198 108),Z3467⟩,⟨(R u108 Z611 108),Z1404,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3758⟩,⟨Z785,Z1606,(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4028 u23 23),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1065,Z2054,Z3177⟩,⟨⟨(R u1 Z421 1),Z4129,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,(R u108 Z2268 108),Z3559⟩,⟨Z645,Z1452,Z2594,Z3818⟩,⟨Z815,(R u34 Z1719 34),(R u55 Z2860 55),Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4047,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),Z2094,(R Z3229 u128 128)⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨Z690,Z1507,Z2647,Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2922,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3989,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z963,(R u103 Z1894 103),Z2972⟩,⟨⟨(R u103 Z344 103),Z4073,(R u103 Z344 103),(R u103 Z344 103)⟩,(R Z1205 u23 23),(R u98 Z2151 98),Z3432⟩,⟨Z551,(R u95 Z1372 95),Z2361,Z3718⟩,⟨(R u95 Z758 95),Z1548,(R u55 Z2703 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z2011,(R Z3015 u114 114)⟩,⟨⟨Z399,Z4115,Z399,Z399⟩,Z1229,(R u108 Z2252 108),Z3493⟩,⟨Z622,Z1413,(R u108 Z2479 108),Z3763⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),Z2781,Z3930⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4032 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R Z2063 u102 102),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,(R u108 Z2273 108),Z3574⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),(R u55 Z2606 55),Z3833⟩,⟨Z819,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R u55 Z2866 55),Z3952⟩⟩,⟨⟨⟨Z275,Z4051,Z275,Z275⟩,Z1156,Z2102,Z3321⟩,⟨⟨Z513,Z4156,Z513,Z513⟩,(R u82 Z1325 82),Z2331,Z3632⟩,⟨Z705,Z1513,Z2664,Z3868⟩,⟨(R u18 Z890 18),(R u34 Z1812 34),(R (R Z2938 u59 59) u61 61),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,(R u34 Z1910 34),Z2990⟩,⟨⟨Z353,Z4077,Z353,Z353⟩,Z1214,(R u98 Z2160 98),Z3445⟩,⟨Z558,(R Z1391 u123 123),Z2371,Z3733⟩,⟨Z777,(R u127 (R u95 Z1589 95) 127),(R u55 Z2716 55),Z3913⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4017 u23 23),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1021,Z2029,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨Z403,Z4120,Z403,Z403⟩,Z1242,(R u108 Z2257 108),Z3500⟩,⟨Z630,Z1433,Z2525,Z3773⟩,⟨Z794,(R u95 Z1635 95),(R (R Z2802 u102 102) u114 114),Z3936⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1088 18),Z2076,Z3221⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1287,(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z657,(R u95 Z1484 95),Z2624,Z3841⟩,⟨Z823,(R u103 Z1778 103),Z2901,Z3958⟩⟩,⟨⟨⟨Z302,Z4057,Z302,Z302⟩,Z1161,(R Z2112 u97 97),Z3327⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,(R u82 Z1334 82),Z2337,Z3639⟩,⟨Z718,Z1530,Z2678,Z3876⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z1827 98) 108),Z2958,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3982 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z926,(R u108 (R u98 Z1839 98) 108),(R Z2963 u125 125)⟩,⟨⟨Z331,Z4063,Z331,Z331⟩,(R Z1178 u119 119),(R u34 Z2125 34),Z3341⟩,⟨⟨Z531,Z4165,Z531,Z531⟩,Z1355,Z2344,Z3654⟩,⟨Z723,Z1539,Z2690,Z3896⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z982 18),(R u103 Z1988 103),Z2997⟩,⟨⟨Z378,Z4091,Z378,Z378⟩,Z1222,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3462⟩,⟨(R Z590 u44 44),Z1400,(R Z2381 u102 102),Z3745⟩,⟨Z782,(R u127 (R u95 Z1598 95) 127),(R (R Z2747 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4024 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,(R u103 Z2045 103),Z3112⟩,⟨⟨(R u1 Z414 1),Z4125,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1259,(R u108 Z2265 108),Z3525⟩,⟨Z637,Z1443,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z810,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2817 55) 63),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2089,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4145,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z665,Z1502,(R Z2643 u119 119),Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1791 103),(R (R Z2910 u119 119) u128 128),(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R Z1875 u39 39),Z2968⟩,⟨⟨(R u103 Z336 103),Z4069,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1199,(R u34 Z2137 34),Z3399⟩,⟨Z543,(R (R Z1366 u31 31) u59 59),Z2356,Z3704⟩,⟨(R (R Z749 u31 31) u47 47),Z1545,(R Z2699 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3004⟩,⟨⟨Z388,Z4099,Z388,Z388⟩,Z1226,(R u108 Z2205 108),Z3488⟩,⟨Z612,Z1406,(R (R Z2459 u47 47) u64 64),Z3759⟩,⟨Z786,Z1617,Z2753,Z3925⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4029 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,Z2055,Z3194⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,(R u108 Z2269 108),Z3560⟩,⟨Z648,Z1453,(R u55 Z2595 55),Z3820⟩,⟨Z816,(R u34 Z1720 34),(R u55 Z2862 55),Z3947⟩⟩,⟨⟨⟨Z244,Z4048,Z244,Z244⟩,(R u82 Z1120 82),Z2096,Z3317⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z694,Z1508,Z2652,Z3863⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z3967⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z964,Z1898,Z2977⟩,⟨⟨(R u103 Z345 103),Z4074,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1210,(R u108 (R u98 Z2154 98) 108),Z3434⟩,⟨Z554,(R u95 Z1378 95),Z2362,Z3719⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1583 95) 127),(R u55 Z2704 55),Z3908⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,(R u82 Z1008 82),Z2025,(R Z3016 u114 114)⟩,⟨⟨Z400,Z4116,Z400,Z400⟩,Z1234,(R u108 Z2253 108),Z3495⟩,⟨Z624,Z1424,(R (R Z2485 u111 111) u128 128),Z3764⟩,⟨Z791,(R (R Z1630 u31 31) u64 64),Z2783,Z3931⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4033 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),Z2064,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,(R u108 Z2275 108),Z3575⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),(R u55 Z2607 55),Z3835⟩,⟨Z820,Z1746,(R u55 Z2869 55),Z3955⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R u95 Z1157 95),Z2103,Z3323⟩,⟨⟨Z517,Z4157,Z517,Z517⟩,(R u82 Z1328 82),Z2332,Z3633⟩,⟨Z711,Z1515,Z2667,Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z2946,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),(R u34 Z1911 34),Z2991⟩,⟨⟨Z354,Z4078,Z354,Z354⟩,Z1215,(R u98 Z2163 98),Z3452⟩,⟨Z559,Z1394,Z2374,Z3735⟩,⟨Z778,(R u127 (R u95 Z1592 95) 127),Z2732,Z3914⟩⟩,⟨⟨⟨Z172,(R Z4018 u23 23),Z172,Z172⟩,Z1023,Z2031,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z404,Z4121,Z404,Z404⟩,Z1247,(R u108 Z2258 108),Z3505⟩,⟨Z631,Z1436,(R (R Z2537 u97 97) u114 114),Z3774⟩,⟨Z795,(R u95 Z1637 95),(R (R Z2804 u102 102) u114 114),Z3937⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4039,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),Z2080,Z3222⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z658,(R u95 Z1485 95),Z2630,Z3847⟩,⟨Z824,(R u103 Z1779 103),Z2904,Z3959⟩⟩,⟨⟨⟨Z305,Z4059,Z305,Z305⟩,(R u95 Z1163 95),(R Z2114 u97 97),Z3328⟩,⟨⟨Z524,Z4161,Z524,Z524⟩,Z1337,Z2339,Z3641⟩,⟨Z719,Z1533,Z2679,Z3878⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,(R u108 (R u98 Z1840 98) 108),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z332,Z4064,Z332,Z332⟩,Z1182,(R u34 Z2126 34),Z3359⟩,⟨⟨Z532,Z4166,Z532,Z532⟩,(R Z1362 u31 31),Z2345,Z3666⟩,⟨Z724,Z1540,Z2691,Z3897⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),(R u103 Z1991 103),Z2998⟩,⟨⟨Z380,Z4093,Z380,Z380⟩,Z1223,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3463⟩,⟨(R u108 Z604 108),Z1401,Z2435,Z3746⟩,⟨Z783,(R u127 (R u95 Z1599 95) 127),(R (R Z2748 u119 119) u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z194,(R Z4025 u23 23),Z194,Z194⟩,Z1059,(R u103 Z2046 103),(R u108 Z3113 108)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1260,(R u108 Z2266 108),Z3546⟩,⟨Z638,Z1445,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z813,(R u34 (R u1 Z1669 1) 34),(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4045,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2091,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R u18 Z1303 18),(R Z2324 u111 111),Z3614⟩,⟨Z670,Z1503,(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,(R Z2911 u128 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3987,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,(R u103 Z1892 103),Z2969⟩,⟨⟨(R u103 Z341 103),Z4070,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1200,(R u108 (R u98 Z2145 98) 108),Z3412⟩,⟨Z547,(R (R Z1367 u31 31) u59 59),Z2358,Z3706⟩,⟨(R (R Z750 u31 31) u47 47),Z1546,Z2700,Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3010⟩,⟨⟨Z393,Z4101,Z393,Z393⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z618,Z1407,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3760⟩,⟨Z787,(R Z1627 u31 31),Z2773,Z3926⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4030 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1074,Z2056,Z3196⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1274,(R u108 Z2270 108),Z3561⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),(R u55 Z2600 55),Z3821⟩,⟨Z817,(R u34 (R Z1729 u2 2) 34),(R u55 Z2863 55),Z3950⟩⟩,⟨⟨⟨Z247,Z4049,Z247,Z247⟩,(R u82 Z1121 82),Z2097,Z3318⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,(R u82 Z1322 82),Z2329,Z3619⟩,⟨Z695,Z1509,Z2655,Z3864⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3995,(R u1 Z89 1),(R u1 Z89 1)⟩,Z966,(R (R Z1903 u97 97) u102 102),Z2978⟩,⟨⟨(R u103 Z346 103),Z4075,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1211,(R u108 (R u98 Z2157 98) 108),Z3437⟩,⟨Z556,(R u95 Z1379 95),Z2365,Z3722⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1586 95) 127),(R u55 Z2712 55),Z3909⟩⟩,⟨⟨⟨Z159,Z4015,Z159,Z159⟩,(R u82 Z1009 82),Z2026,(R Z3017 u114 114)⟩,⟨⟨Z401,Z4118,Z401,Z401⟩,Z1235,(R u108 Z2254 108),Z3496⟩,⟨Z626,Z1429,Z2488,Z3765⟩,⟨Z792,(R (R Z1631 u31 31) u64 64),Z2788,Z3934⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4034,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),Z2067,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1283,Z2276,Z3578⟩,⟨Z654,(R u95 Z1474 95),(R u55 Z2613 55),Z3837⟩,⟨Z821,(R Z1769 u39 39),Z2897,Z3956⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4055,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1158,Z2106,Z3324⟩,⟨⟨Z518,Z4158,Z518,Z518⟩,(R u82 Z1329 82),Z2333,Z3635⟩,⟨Z714,Z1516,Z2668,Z3874⟩,⟨(R u82 Z902 82),(R Z1824 u44 44),Z2947,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3999,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),(R u34 Z1916 34),Z2992⟩,⟨⟨Z360,Z4081,Z360,Z360⟩,Z1216,Z2170,Z3456⟩,⟨Z564,Z1395,(R Z2376 u102 102),Z3737⟩,⟨Z779,(R u127 (R u95 Z1594 95) 127),Z2733,Z3915⟩⟩,⟨⟨⟨Z184,(R Z4019 u23 23),Z184,Z184⟩,Z1032,(R u103 Z2042 103),(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨Z405,Z4122,Z405,Z405⟩,Z1248,(R u108 Z2259 108),Z3510⟩,⟨Z632,Z1437,(R (R Z2538 u97 97) u114 114),Z3793⟩,⟨Z796,(R Z1658 u128 128),(R (R Z2805 u102 102) u114 114),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4040,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),Z2083,Z3223⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3593⟩,⟨Z659,(R u95 Z1487 95),Z2636,Z3848⟩,⟨Z827,Z1780,(R (R Z2906 u119 119) u128 128),Z3960⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4060,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R u95 Z1166 95),(R Z2115 u97 97),Z3333⟩,⟨⟨Z525,Z4162,Z525,Z525⟩,Z1341,Z2341,Z3642⟩,⟨Z720,Z1535,Z2680,Z3879⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z940 u23 23),Z1852,Z2965⟩,⟨⟨(R u103 Z333 103),Z4065,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1196,(R u34 Z2134 34),Z3384⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,(R (R Z1363 u31 31) u59 59),Z2354,Z3670⟩,⟨(R (R Z747 u31 31) u47 47),Z1541,Z2692,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R u103 Z1997 103),Z3001⟩,⟨⟨Z383,Z4095,Z383,Z383⟩,Z1224,(R (R Z2196 u47 47) u59 59),Z3465⟩,⟨Z605,Z1403,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3756⟩,⟨Z784,(R u95 Z1600 95),(R (R Z2750 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4026 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1064,(R u103 Z2047 103),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,(R u108 Z2267 108),Z3553⟩,⟨Z643,Z1447,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨Z814,(R u34 Z1714 34),Z2859,Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2093,(R Z3228 u125 125)⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u18 Z1305 18),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z671,Z1504,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),Z2912,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u103 Z1893 103),Z2971⟩,⟨⟨(R u103 Z342 103),Z4071,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1202,(R u98 Z2148 98),Z3417⟩,⟨Z548,(R u95 Z1368 95),Z2359,Z3716⟩,⟨(R u95 Z753 95),Z1547,(R u55 Z2701 55),Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R Z3013 u114 114)⟩,⟨⟨Z395,Z4114,Z395,Z395⟩,Z1228,(R u108 Z2250 108),Z3491⟩,⟨Z621,Z1412,(R (R Z2461 u44 44) u64 64),Z3762⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),Z2776,Z3929⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4031 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),Z2057,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,(R u108 Z2271 108),Z3572⟩,⟨Z651,(R (R Z1470 u31 31) u61 61),(R u55 Z2601 55),Z3823⟩,⟨Z818,(R u98 Z1736 98),(R u55 Z2865 55),Z3951⟩⟩,⟨⟨⟨Z262,Z4050,Z262,Z262⟩,Z1126,Z2100,Z3319⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u82 Z1323 82),Z2330,Z3620⟩,⟨Z700,Z1510,Z2656,Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u34 Z1906 34),Z2989⟩,⟨⟨Z347,Z4076,Z347,Z347⟩,Z1212,(R u108 (R u98 Z2158 98) 108),Z3439⟩,⟨Z557,(R u95 Z1384 95),Z2367,Z3724⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1588 95) 127),(R u55 Z2713 55),Z3912⟩⟩,⟨⟨⟨Z160,Z4016,Z160,Z160⟩,(R u82 Z1011 82),Z2028,Z3071⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,Z1236,(R u108 Z2256 108),Z3498⟩,⟨Z628,Z1432,Z2511,Z3767⟩,⟨Z793,(R u95 Z1633 95),Z2794,Z3935⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4035,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1087 18),Z2070,Z3220⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1286,Z2283,Z3579⟩,⟨Z656,(R u95 Z1476 95),Z2623,Z3840⟩,⟨Z822,(R u103 Z1777 103),Z2898,Z3957⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,(R u95 Z1160 95),Z2109,Z3325⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,(R u82 Z1332 82),Z2335,Z3637⟩,⟨Z717,Z1529,Z2670,Z3875⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),Z2948,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4000,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),(R u34 Z1917 34),Z2994⟩,⟨⟨Z363,Z4083,Z363,Z363⟩,Z1217,Z2185,Z3458⟩,⟨Z565,Z1398,(R Z2377 u102 102),Z3739⟩,⟨Z780,(R u127 (R u95 Z1595 95) 127),Z2736,Z3916⟩⟩,⟨⟨⟨Z185,(R Z4020 u23 23),Z185,Z185⟩,Z1043,(R u103 Z2043 103),(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,Z1251,(R u108 Z2261 108),Z3521⟩,⟨Z633,Z1438,(R (R Z2539 u97 97) u114 114),Z3794⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2808 55) 63),Z3939⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4041,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2086,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z663,Z1500,(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z828,(R u103 Z1789 103),(R (R Z2907 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨Z328,Z4061,Z328,Z328⟩,(R u95 Z1169 95),Z2117,Z3337⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,Z1344,Z2342,Z3644⟩,⟨Z721,Z1536,Z2681,Z3881⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u98 Z1836 98) 108),(R (R Z2961 u123 123) u125 125),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
