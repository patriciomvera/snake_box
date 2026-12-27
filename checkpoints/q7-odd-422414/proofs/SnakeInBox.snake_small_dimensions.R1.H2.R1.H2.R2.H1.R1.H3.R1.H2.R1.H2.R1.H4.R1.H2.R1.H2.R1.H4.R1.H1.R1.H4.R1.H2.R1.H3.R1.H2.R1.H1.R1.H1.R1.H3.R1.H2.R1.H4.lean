import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2538904 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 133057014022256) (lf 155659) (lf 155659)) (lf 1433647) (lf 66526426865689) (lf 3440961)) (node (lf 81605370651179753903570950) (lf 16644513960) (lf 827491) (lf 3473785)) (node (lf 118208171532435) (lf 8560262142083443769480) (lf 16175177933) (lf 117658348077086)) (node (lf 53330676293657) (lf 132506252353743) (lf 1941725) (lf 827456))) (node (node (lf 11208302727) (lf 35737416622097) (lf 6241869851) (lf 3490127)) (node (lf 113811198828687) (lf 1679561) (lf 131407143526599) (lf 117657408552976)) (node (lf 84628054252200188107210760) (lf 7315628109) (lf 1657386792527921200) (lf 1335363)) (node (lf 1384611) (lf 63228026216531) (lf 3547567) (lf 117661569302606))) (node (node (lf 1812062219) (lf 16308953267) (lf 15101321431) (lf 3473761)) (node (lf 7674638256168252833928) (lf 98531217821732469624815622) (lf 136904835915977) (lf 14362001432)) (node (lf 1288047087694594062) (lf 1504245711217672206) (lf 134706483585203) (lf 100067235512366)) (node (lf 127005875364007) (lf 14832804051) (lf 3473695) (lf 131955757547606))) (node (node (lf 24740957921293) (lf 101717107859607) (lf 123710025179297) (lf 3309933)) (node (lf 46731190542357) (lf 5436416071) (lf 131407546245323) (lf 13825064988)) (node (lf 35736342749213) (lf 53331750412361) (lf 1693419988130136120) (lf 113261912113206)) (node (lf 15637815465) (lf 122609976631495) (lf 3359023) (lf 136354475212896)))) (node (node (node (lf 1335431) (lf 1360113478899384334) (lf 123709622509781) (lf 3547567)) (node (lf 87420906365063) (lf 12013887643) (lf 1876195) (lf 3244411)) (node (lf 118209782210711) (lf 50033081278475) (lf 16175194319) (lf 15369224222)) (node (lf 15033704606) (lf 123709085556881) (lf 3162371) (lf 16107044928))) (node (node (lf 13355835527) (lf 62126769446953) (lf 12765561280206010400794) (lf 3342675)) (node (lf 7600842271574514024582) (lf 1876173) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 50029859676187) (lf 13758980237) (lf 132506789224625) (lf 14362632278)) (node (lf 30239724216359) (lf 133605092925651) (lf 3326217) (lf 15369617486))) (node (node (lf 9597722763) (lf 3825639475) (lf 14967038111) (lf 3162467)) (node (lf 3422740499) (lf 127008023060679) (lf 136905372803241) (lf 1875992)) (node (lf 88521357615247) (lf 122609573945543) (lf 134156727763122) (lf 117659421818926)) (node (lf 8486322024707362447522) (lf 14564368533) (lf 3260709) (lf 827482))) (node (node (lf 25839664226315) (lf 101167352135830) (lf 123709622460577) (lf 3441009)) (node (lf 30238247673875) (lf 7047094345) (lf 131407411962027) (lf 1875996)) (node (lf 53328528793625) (lf 62127843434513) (lf 136905574121688) (lf 12214640694)) (node (lf 8560118009301034123400) (lf 999917878962176198) (lf 3522863) (lf 16107044965)))) (node (node (node (lf 89070240874630) (lf 1071953480082866342) (lf 136903762043081) (lf 3342661)) (node (lf 113810124972175) (lf 175926222913568) (lf 1892455) (lf 9663873040)) (node (lf 963870386419851410) (lf 129206509461643) (lf 16040943791) (lf 133051511095326)) (node (lf 417827) (lf 132505178546321) (lf 3260675) (lf 14362001475))) (node (node (lf 7305658333200028598407) (lf 132503030849681) (lf 53332555816989) (lf 3490135)) (node (lf 114908697059465) (lf 47834058006599) (lf 66528037642343) (lf 229400)) (node (lf 10671579283) (lf 14832738445) (lf 1085498367650955440) (lf 15436374118)) (node (lf 88859811120682653817520134) (lf 133055135768722) (lf 3162391) (lf 133054732320846))) (node (node (lf 10403045515) (lf 7852171285) (lf 1585320401323098192) (lf 3359079)) (node (lf 12013723795) (lf 118211393151111) (lf 8855486620552901755048) (lf 16241279000)) (node (lf 122606218043535) (lf 8191291231262545068174) (lf 16712114419) (lf 15369355310)) (node (lf 1384489) (lf 1540279456911474710) (lf 3211559) (lf 16107044954))) (node (node (lf 43433863553039) (lf 35737953558553) (lf 1013431976446263456) (lf 3539313)) (node (lf 30238247673863) (lf 14027399367) (lf 1071986469458493610) (lf 16241279004)) (node (lf 18143888220177) (lf 62128917192721) (lf 1121530463204868280) (lf 131953610063926)) (node (lf 15772016811) (lf 999917328870719638) (lf 3359031) (lf 16644874360)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 1117012018962530504) (lf 3342667)) (node (lf 113811198697611) (lf 680003) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 48930482233367) (lf 1679437) (lf 8855513644349823500462) (lf 12214255651)) (node (lf 1466531) (lf 8855446076609772716176) (lf 3350935) (lf 15704342595))) (node (node (lf 92918464454791) (lf 131953275027600) (lf 53332555702301) (lf 3539291)) (node (lf 7674566190327676371080) (lf 56630151012359) (lf 108807751488355205353373736) (lf 12214255640)) (node (lf 10478164982626875817996) (lf 44535523106831) (lf 7718330451) (lf 16107462768)) (node (lf 100616656707719) (lf 7852466261) (lf 3522845) (lf 14362124374))) (node (node (lf 13624369291) (lf 1396146674501730326) (lf 123710025212121) (lf 3539303)) (node (lf 14161436819) (lf 1035941177416278150) (lf 7315742819) (lf 11677319196)) (node (lf 999886538786652302) (lf 8781650092016033906830) (lf 1117027414004498644) (lf 133052584837166)) (node (lf 11342766217) (lf 119311441748167) (lf 3195179) (lf 126458870415456))) (node (node (lf 25840603750407) (lf 66524816023577) (lf 133606435250403) (lf 3252619)) (node (lf 30238650327047) (lf 15638077641) (lf 13429720636300764741676) (lf 100066161770526)) (node (lf 53328528777233) (lf 114912858316945) (lf 207815348928602) (lf 13825065024)) (node (lf 3288703019) (lf 53332287348761) (lf 3522871) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355548954736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189316623) (lf 66526963769417) (lf 3473729)) (node (lf 87420906365067) (lf 1466539) (lf 860261) (lf 3539321)) (node (lf 118209782145171) (lf 1663051) (lf 1080994218402152652) (lf 10603937822)) (node (lf 53330676293649) (lf 123709085573265) (lf 16376496348) (lf 1876032))) (node (node (lf 13355786375) (lf 62126769446959) (lf 6107586635) (lf 3539279)) (node (lf 7600770206283894702214) (lf 1745097) (lf 131407143526567) (lf 9664413712)) (node (lf 1269787) (lf 14027432139) (lf 1657386792527724592) (lf 13825064995)) (node (lf 1876137) (lf 50033618214931) (lf 3383707) (lf 13825163342))) (node (node (lf 2885804043) (lf 133602945163411) (lf 15101321423) (lf 3490145)) (node (lf 1812111379) (lf 118211393167559) (lf 136904835915945) (lf 737304)) (node (lf 1288047087694561294) (lf 114912858300615) (lf 133605898215603) (lf 11677466670)) (node (lf 127005338427527) (lf 16443416787) (lf 3490079) (lf 133055269191766))) (node (node (lf 13691363466) (lf 100617327796375) (lf 123709890961617) (lf 3342701)) (node (lf 1736853) (lf 5973286983) (lf 130307900334283) (lf 14362001436)) (node (lf 53328528793629) (lf 62127843434569) (lf 1693419987324829752) (lf 117659958689846)) (node (lf 12416524425) (lf 122609976631447) (lf 3440943) (lf 15436914790)))) (node (node (node (lf 1204363) (lf 1360112928808026126) (lf 136903762043093) (lf 3178821)) (node (lf 96216999387271) (lf 11946770586) (lf 1908965) (lf 3342715)) (node (lf 118209782145159) (lf 99740291233316286277107722) (lf 16175194287) (lf 126454441230366)) (node (lf 15033704592) (lf 132505178579089) (lf 3187075) (lf 16241279040))) (node (node (lf 11208417415) (lf 62126769446929) (lf 1810525) (lf 3359063)) (node (lf 1187857) (lf 1876181) (lf 1071984270166769830) (lf 131951059927056)) (node (lf 50029725442067) (lf 14832771277) (lf 1085498367919587536) (lf 737315)) (node (lf 30239724199943) (lf 133604958691475) (lf 3244303) (lf 126457662455886))) (node (node (lf 10403029131) (lf 3557187605) (lf 14966972575) (lf 3228003)) (node (lf 3422773267) (lf 118210990497927) (lf 132506789159081) (lf 15435874328)) (node (lf 88521357582479) (lf 122609439694991) (lf 133605831098546) (lf 11677679662)) (node (lf 8486285992611741450374) (lf 16443482325) (lf 3309861) (lf 1876058))) (node (node (lf 25839664226311) (lf 101167352037526) (lf 1013431976714764496) (lf 3457393)) (node (lf 17044108140551) (lf 5436416009) (lf 129207851638955) (lf 15435874332)) (node (lf 35736342749201) (lf 62128917192781) (lf 136905574121656) (lf 15369420854)) (node (lf 1400875) (lf 999917878962176150) (lf 3277107) (lf 16108003440)))) (node (node (node (lf 1105927) (lf 1071953480082866318) (lf 136904298930389) (lf 3162439)) (node (lf 113811198713999) (lf 1441187618644951072) (lf 57731273252903) (lf 9663905808)) (node (lf 963870385950048390) (lf 128656686547147) (lf 16040911055) (lf 136350046027806)) (node (lf 811043) (lf 132506252353681) (lf 3285391) (lf 737347))) (node (node (lf 1122313) (lf 132503030800529) (lf 51133398294557) (lf 3539287)) (node (lf 97317584773263) (lf 56630687899719) (lf 62129454243913) (lf 10603446296)) (node (lf 10671579275) (lf 15906480269) (lf 1085497268139327664) (lf 15704342563)) (node (lf 100617059377319) (lf 1744981) (lf 3424537) (lf 136353267253326))) (node (node (lf 11476787339) (lf 1499191) (lf 1585320401323098144) (lf 3424615)) (node (lf 14161207443) (lf 127007486173319) (lf 9150634525732254580904) (lf 16643981336)) (node (lf 999887088878043286) (lf 8781587041621250719886) (lf 136905641320661) (lf 126455514972206)) (node (lf 3825606697) (lf 1540279456911376406) (lf 3309863) (lf 16241279066))) (node (node (lf 25840603750411) (lf 66524816023607) (lf 1013430876934635680) (lf 3178869)) (node (lf 47830433718279) (lf 14564270279) (lf 1062978719843958954) (lf 16643981340)) (node (lf 35736342732825) (lf 101553310987325458780586000) (lf 942187) (lf 133053121708086)) (node (lf 129204361715851) (lf 1777753) (lf 3424567) (lf 128658296356966)))) (node (node (node (lf 2617434119) (lf 35737416622125) (lf 1117015867454554312) (lf 3359055)) (node (lf 96217938911367) (lf 811075) (lf 1612345298024710182) (lf 9664200720)) (node (lf 48932092846089) (lf 6241755211) (lf 1974385) (lf 12215148598)) (node (lf 1859747) (lf 1728595) (lf 3449251) (lf 16107044931))) (node (node (lf 110512261177481) (lf 1466419) (lf 15101305045) (lf 3318163)) (node (lf 7674638247921714299016) (lf 56630687883271) (lf 136905372803303) (lf 524312)) (node (lf 1302559) (lf 1504246261309063238) (lf 7718199347) (lf 16241279011)) (node (lf 127005875314855) (lf 7852499029) (lf 3359007) (lf 15369683030))) (node (node (lf 13624500363) (lf 1396146124410372118) (lf 123710025212113) (lf 3228009)) (node (lf 7748434236364146507923) (lf 1035945575462789254) (lf 7315742795) (lf 12214255644)) (node (lf 1318945) (lf 1712209) (lf 2039929) (lf 136351119769646)) (node (lf 15637749927) (lf 119311441748119) (lf 3244331) (lf 128657893703776))) (node (node (lf 43432789794823) (lf 136901614297257) (lf 1053968771944571042) (lf 3375481)) (node (lf 47832447049751) (lf 15638143177) (lf 16175177963) (lf 10603724830)) (node (lf 53330676293661) (lf 123709085573321) (lf 16443613405) (lf 14362001472)) (node (lf 3020251149) (lf 66526426882121) (lf 3350935) (lf 131957099724906))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 66526963769369) (lf 3506497)) (node (lf 96216999387275) (lf 1466523) (lf 893029) (lf 3187075)) (node (lf 100615985488007) (lf 50033081294923) (lf 16175194347) (lf 123155906297886)) (node (lf 123705863954577) (lf 132505178595473) (lf 1958111) (lf 15435874368))) (node (node (lf 10134610055) (lf 62125695688721) (lf 6107586587) (lf 3244369)) (node (lf 7600842271574581174410) (lf 1876169) (lf 1071984270166999238) (lf 123154966773776)) (node (lf 17044376608787) (lf 14832738507) (lf 1657386792259289136) (lf 13825761358)) (node (lf 15302197410) (lf 63227757748243) (lf 3178761) (lf 123159127523406))) (node (node (lf 2885902347) (lf 16308920467) (lf 15101321375) (lf 3514795)) (node (lf 3422724115) (lf 127007486189767) (lf 128108608430249) (lf 15033171992)) (node (lf 1288046537603203086) (lf 122609573945547) (lf 134156727894226) (lf 11677491246)) (node (lf 127005875298439) (lf 14832836821) (lf 3522847) (lf 136353804124246))) (node (node (lf 13691388045) (lf 828762948696850582) (lf 123709890961569) (lf 3285391)) (node (lf 1237015) (lf 7047028807) (lf 130307900334251) (lf 737308)) (node (lf 18144022437905) (lf 62128917192783) (lf 136905641238745) (lf 12214550582)) (node (lf 15637881001) (lf 118211661586583) (lf 3457327) (lf 15704342629)))) (node (node (node (lf 1335435) (lf 131403519221931) (lf 123709622509769) (lf 3227973)) (node (lf 113809185431687) (lf 175926222979120) (lf 1941733) (lf 3416479)) (node (lf 819742003734659206) (lf 129206509478091) (lf 16040943847) (lf 128653464518686)) (node (lf 319523) (lf 132506252353737) (lf 3195139) (lf 16643981376))) (node (node (lf 13355901063) (lf 97318524493969) (lf 53332555817045) (lf 3424599)) (node (lf 82209907429036952849072140) (lf 125358554317000) (lf 1071983720075411622) (lf 133050571571216)) (node (lf 50029859659795) (lf 15906513101) (lf 1085498367919587504) (lf 1335386)) (node (lf 56628540203047) (lf 133605092909203) (lf 3457297) (lf 128656685744206))) (node (node (lf 11476770955) (lf 7852171315) (lf 1008928926440472734) (lf 3309923)) (node (lf 5570453523) (lf 127007083520135) (lf 136904835670185) (lf 15704342552)) (node (lf 87421577519247) (lf 122609439662223) (lf 2007157) (lf 123156980039726)) (node (lf 8486322021408760414342) (lf 1761367) (lf 3326245) (lf 15435874394))) (node (node (lf 25840603766799) (lf 100617260679318) (lf 1013431976714764448) (lf 3482023)) (node (lf 30238650343447) (lf 7047159881) (lf 1071986469458690250) (lf 15704342556)) (node (lf 53328528793617) (lf 53331750395921) (lf 136905573990584) (lf 126456051843126)) (node (lf 10994736873683535806474) (lf 972895731106496662) (lf 3309875) (lf 16241279077)))) (node (node (node (lf 4764803079) (lf 1071953480082833550) (lf 136904298930377) (lf 3211591)) (node (lf 96217938911371) (lf 581699) (lf 1612345848116297798) (lf 86871082516496)) (node (lf 963870386419851398) (lf 113263389532298) (lf 16040911023) (lf 11677319203)) (node (lf 1368227) (lf 8265082710607389065360) (lf 3293443) (lf 15033172035))) (node (node (lf 9740205152083120300038) (lf 97318457376912) (lf 51133398229021) (lf 3359067)) (node (lf 114910844690577) (lf 56630687948871) (lf 66527500755017) (lf 1335320)) (node (lf 86871821664394) (lf 1695823) (lf 1990771) (lf 15704809578)) (node (lf 96218610196615) (lf 5973385299) (lf 3522841) (lf 14362034262))) (node (node (lf 13624270987) (lf 1396146674501828646) (lf 1585320401323032608) (lf 3457383)) (node (lf 12013756563) (lf 127008023044231) (lf 9150666052578913616040) (lf 10603446300)) (node (lf 999887088878043278) (lf 8781650092566125297806) (lf 16443662549) (lf 128654538260526)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3326247) (lf 16643981402))) (node (node (lf 43432789794827) (lf 66524279136281) (lf 1859683) (lf 3309941)) (node (lf 47832447000599) (lf 15638012103) (lf 1071985919098699946) (lf 10940039198)) (node (lf 53328528777241) (lf 123709085573325) (lf 942171) (lf 136351656640566)) (node (lf 15771984011) (lf 66526426882133) (lf 3473719) (lf 131956831289446)))) (node (node (node (lf 4765048839) (lf 62125695688749) (lf 6241869907) (lf 3440975)) (node (lf 113810124955783) (lf 696397) (lf 131407277777123) (lf 9664225296)) (node (lf 84626873552489231146975240) (lf 6241787981) (lf 62129454063665) (lf 524323)) (node (lf 434221) (lf 50033618231379) (lf 3482023) (lf 16241279043))) (node (node (lf 109962438189190) (lf 11289920812058490978322) (lf 15101305037) (lf 3375457)) (node (lf 7674638256168252850316) (lf 98530627489893313900199942) (lf 132506789404873) (lf 548888)) (node (lf 17044242358287) (lf 1504246261309063182) (lf 134706483716307) (lf 16241680498)) (node (lf 127004935774343) (lf 7852433429) (lf 3408159) (lf 126458199326806))) (node (node (lf 7453250302387237781643) (lf 101717107957927) (lf 123710025212065) (lf 3178861)) (node (lf 15944596496403) (lf 1035945575865442438) (lf 7181262891) (lf 524316)) (node (lf 18144022470681) (lf 53331750412365) (lf 1693419988130267224) (lf 12214337590)) (node (lf 12416589993) (lf 122610110881991) (lf 3309867) (lf 131956428636256))) (node (node (lf 43433863536647) (lf 12416630952) (lf 1089997568963535010) (lf 3424633)) (node (lf 84023517438318590189256710) (lf 14564270217) (lf 132507057873101) (lf 10603749406)) (node (lf 35736342700049) (lf 132505178595529) (lf 2007277) (lf 737344)) (node (lf 7315234859) (lf 66526426882073) (lf 3375425) (lf 133056611369066))))) (node (node (node (node (lf 1204359) (lf 1360113478899417102) (lf 66526426767385) (lf 3522881)) (node (lf 113809185431691) (lf 1400987) (lf 958565) (lf 3219847)) (node (lf 118208171532423) (lf 58829979639883) (lf 16175194343) (lf 10604027934)) (node (lf 10805821584) (lf 132506252353741) (lf 1949918) (lf 15704342592))) (node (node (lf 11208351879) (lf 62126769446957) (lf 6107521051) (lf 3227987)) (node (lf 7600842271574581174406) (lf 1745101) (lf 1071984270166999206) (lf 126453501706256)) (node (lf 17044376608779) (lf 15906480331) (lf 132507057856721) (lf 14362001443)) (node (lf 1368103) (lf 102158438020455122562727954) (lf 3260681) (lf 13825253454))) (node (node (lf 5033517067) (lf 1089971177395601554) (lf 14967038159) (lf 3539297)) (node (lf 1812127763) (lf 113812943986823) (lf 136905372803273) (lf 827416)) (node (lf 88521357615255) (lf 114912858300559) (lf 134156727894194) (lf 113261375242286)) (node (lf 6715398561535624495238) (lf 16443449557) (lf 3178789) (lf 15033172058))) (node (node (lf 1171471) (lf 101167352135846) (lf 123709890896033) (lf 3375473)) (node (lf 17044108140563) (lf 5973352521) (lf 130307900137643) (lf 15033171996)) (node (lf 35736342749209) (lf 53331750412305) (lf 136904835801273) (lf 123157516910646)) (node (lf 15637749897) (lf 122609976533143) (lf 3506479) (lf 15705350250)))) (node (node (node (lf 1335443) (lf 792729753094504590) (lf 136904298930391) (lf 3293509)) (node (lf 96217938927759) (lf 175926222979104) (lf 2007269) (lf 3383707)) (node (lf 963857191810515078) (lf 129206375243915) (lf 16040943823) (lf 131951999451166)) (node (lf 352291) (lf 123709085524113) (lf 3227907) (lf 13825065027))) (node (node (lf 13356032135) (lf 132503030849705) (lf 53332555817037) (lf 3473751)) (node (lf 82209907429036952849072136) (lf 1630279) (lf 1908841) (lf 136349106503696)) (node (lf 50029859659787) (lf 15906611405) (lf 1085498367919390896) (lf 15033720928)) (node (lf 88858040197222780681601030) (lf 117661972979858) (lf 3522833) (lf 131955220676686))) (node (node (lf 13624254603) (lf 7852204085) (lf 1843297) (lf 3342691)) (node (lf 10403111059) (lf 127008023109831) (lf 9150666052579048063144) (lf 16107044888)) (node (lf 122606218076303) (lf 8781650092566125297862) (lf 13724904574675183108148) (lf 11677769774)) (node (lf 8486322024707295297670) (lf 1540279456911474758) (lf 3162407) (lf 15704342618))) (node (node (lf 43432789811215) (lf 1515577) (lf 1013431976714698912) (lf 3506545)) (node (lf 47830836387863) (lf 5973286921) (lf 1071986469458690218) (lf 16107044892)) (node (lf 53330676293663) (lf 62128917192777) (lf 136904768684216) (lf 128655075131446)) (node (lf 11745452171) (lf 999917878962077846) (lf 3326259) (lf 16242221170)))) (node (node (node (lf 1543626759) (lf 1071952929991475342) (lf 1008925627905638600) (lf 3293511)) (node (lf 113810124955787) (lf 614467) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 31338296188951) (lf 128656552321162) (lf 16040714415) (lf 11678277678)) (node (lf 1400995) (lf 8855378520966094717072) (lf 3326211) (lf 15435874371))) (node (node (lf 9740205152083657170950) (lf 131953275027624) (lf 53332555767837) (lf 3391835)) (node (lf 6493974569610265067656) (lf 47834057990151) (lf 66528037642313) (lf 11677319192)) (node (lf 10478164982626875818004) (lf 44535523139655) (lf 7852679219) (lf 16107044899)) (node (lf 127005338443943) (lf 6241853525) (lf 3391773) (lf 123159664394326))) (node (node (lf 11476885643) (lf 1396146674501828630) (lf 1585320401054597152) (lf 3506535)) (node (lf 14161240211) (lf 963883583378350214) (lf 1925227) (lf 1335324)) (node (lf 999887088878010510) (lf 8781650092566125265038) (lf 16712114389) (lf 131953073193006)) (node (lf 12416524455) (lf 122610110882003) (lf 3162411) (lf 15369764960))) (node (node (lf 43433863536651) (lf 66524816023605) (lf 106994141370980030466244642) (lf 3342709)) (node (lf 30238650327059) (lf 14564335817) (lf 1941613) (lf 95668115193886)) (node (lf 35736342732817) (lf 132505178595533) (lf 876635) (lf 548928)) (node (lf 1053937981793255562) (lf 66526963769431) (lf 3506487) (lf 133056342933606)))) (node (node (node (lf 9597689991) (lf 35737416622121) (lf 6241869899) (lf 3457359)) (node (lf 113811198697607) (lf 11953940565911115726914) (lf 128108608413863) (lf 113259361976336)) (node (lf 84628054252200188107210772) (lf 7315529805) (lf 1657386792527921232) (lf 1335360)) (node (lf 10773348927599370633250) (lf 63227757764691) (lf 3514795) (lf 16643981379))) (node (node (lf 1138699) (lf 12282388627) (lf 123160135106764) (lf 3440993)) (node (lf 7674638256168252850312) (lf 98531217785703672605851654) (lf 132506789404841) (lf 13825064984)) (node (lf 1288047087694594070) (lf 1504246261309030414) (lf 134706483716275) (lf 16644333688)) (node (lf 100617059360903) (lf 14564368595) (lf 3440927) (lf 128657222615126))) (node (node (lf 15944059559947) (lf 101717107957911) (lf 123710025179345) (lf 3244397)) (node (lf 29139004497941) (lf 1646665) (lf 131407546245347) (lf 548892)) (node (lf 18144022470673) (lf 62127843434573) (lf 1693419988130267192) (lf 12214362166)) (node (lf 11879653513) (lf 119311441649815) (lf 3326251) (lf 133055940280416))) (node (node (lf 43433863667727) (lf 16644513974) (lf 1089999767986790562) (lf 3449251)) (node (lf 100615985488019) (lf 15638012041) (lf 15906726093) (lf 113260301500446)) (node (lf 53328528744465) (lf 114912858284177) (lf 2007261) (lf 15033172032)) (node (lf 7315267629) (lf 66526963769429) (lf 3408193) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0a403c48509f1 0x1a6a404c2250456 0x202640486970446 0xab2405c3650675) (w 0xbc41aa480d85ee 0x2024292480f86b2 0x204e34786509023 0x1a3c2dd48158bfa)) (q (w 0x4fc40cc5fd102f 0x207633f85e29037 0x207e3ec84b10fc1 0x12c4410c4050d95) (w 0x209634785fc9047 0x200c3ee84050d9d 0x181e2d08606904f 0x20863fc88210fb1))) (q (q (w 0x170c149859f0c09 0x20ae33f867c9053 0x20be2af882d8c02 0x19fc33448318526) (w 0x11e425248338cfa 0x20de34785e0906b 0x19f441cc67f0c7d 0x158441ec4571077)) (q (w 0x21060b78456907f 0x18f2421c4b10ab9 0x1a3c33d4845902e 0x2126347863c908f) (w 0x1254425c8130cf5 0x1a9a426c4b11086 0x1952427c7f506e2 0x75c13448518b3a)))) (q (q (q (w 0x178242ac26d10a7 0x211c2f84857904a 0x216620286c0908f 0xd5a42dc1db09a9) (w 0xc8c406485d804a 0x199a430c35710bf 0xdfc15648638d1e 0x16842e2437986f2)) (q (w 0x183433c865e86ff 0x85a432c29f09f2 0x6b4102486783e2 0x21ae120826890d3) (w 0x1b12436c53d09d9 0x88c149486f87fa 0x1f4421886ee90e3 0x179433685c090e7))) (q (q (w 0x2186430835890eb 0x1a92408c4b11021 0x4243bc16f02d6 0x1f3243cc199048a) (w 0x55a43dc7b5059e 0x4240ac487d830a 0x2206139825490ff 0x220e17882f707dd)) (q (w 0x221628f88630ca1 0x221e109805509e1 0xa3a444c8750281 0x17842d1888b8bfa) (w 0x5a407681428b47 0x223627d852a8bc3 0x1522306c6790c19 0x20640a1488f8aa2))))) (q (q (q (q (w 0x11c2449c2911123 0x131c2b448958702 0x22663228642912f 0x227622a889b8c0a) (w 0x11c244fc66d0c3d 0x191431048a1871a 0x17ca451c5e70c43 0x211422a459b8b36)) (q (w 0x18d63478634914b 0xa42396c72d0021 0x1c7c008489d913a 0x1cbe39780108e3f) (w 0x10f421d837b0559 0xd3a453c46d08e2 0x10ec15648a9859e 0x2843d148ab887a))) (q (q (w 0x25c3d148ad8e96 0x16742f248af8e5a 0x22c630182090bcb 0x22ce3bc85170e85) (w 0x17c245ac3750559 0x211c12c48b78d1e 0x22ee41685609173 0x96445ec8b70bf9)) (q (w 0x23062cf85f6917f 0x160a461c5c304b2 0x18b2462c48d091e 0x23262df88c78cfe) (w 0x1a3c31548cb87a6 0x16fa467c67b119b 0x168433848d18b36 0x230412d48d38a4a)))) (q (q (q (w 0x168431948c18b86 0x1c6e38d801091ab 0x1f122d0c5a10bd1 0x235e3bd876304e6) (w 0x170a46cc8cd0c79 0x76c0d248db8b3e 0x2096412862a91bb 0x1d9c3bf82730fc1)) (q (w 0x4cc04b815491bf 0x8242cf85e691c3 0x164c2f5459f8b86 0x6922c9c5c9047a) (w 0xa7a2e1c7bb0e52 0x16642e645c98c16 0x15442b64599833e 0x1ca622085868b9b))) (q (q (w 0x1224471c48f0a8d 0x239e029828a91cb 0x1c7a474c89b0521 0x66413648eb812e) (w 0x4c439648ed832a 0x7c410848ef8266 0x23ae475877891e3 0x562479c1f109e1)) (q (w 0x161a47ac0a10896 0x15442a348f78a2e 0x23ee23c84ee91f3 0x161a47ec8b10521) (w 0x1a3c30d48ff8886 0x22aa481c63d1203 0x1a3431b4905871a 0x1c24482870e8c6f)))))) (q (q (q (q (q (w 0x241e2a88568920b 0x14ba484c89f0b81 0x12fc255490b8a02 0x23541e9490d836e) (w 0x20742f948d58bf2 0x207646581428be7 0x12aa487c6f70e92 0x1262488c1c10a2a)) (q (w 0x20a40a149138962 0x245e38b8010922b 0x42476c8ed0021 0x4a43e347258e4a) (w 0x123c2a249198dce 0x7bc109491b8912 0x82443a8142923b 0x24860ca81ca923f))) (q (q (w 0x14bc29682f909a5 0x122c247856a9247 0xbdc17d8530924b 0xbdc1918398924f) (w 0x19aa1ccc35706b2 0xfdc3ad49298b3a 0xb4c1ab492b8e92 0x24be1108292925b)) (q (w 0x2da498c323062d 0x8d2026c04d00a6 0x6b43e6493383ba 0x82a49bc765126b) (w 0x1a142c445f38be6 0x67c00185c71273 0x24f6257855e9277 0x24fe47780890d45)))) (q (q (q (w 0xa424a0c4050ac1 0x9c436049438bfa 0x81c42b8290928b 0x162c2c48002928f) (w 0x162e17882da8b13 0x252608280ff0021 0x252e12c88470ac5 0x162e1ac858b06a9)) (q (w 0x253613882730da5 0x1d0a0e4c1950391 0xab24a7c74104e6 0x9d42b0495186fa) (w 0x250613a894092a7 0x11f24aac1ad0935 0x55a23ec19b0912 0x16742fa4957813a))) (q (q (w 0x14c02a84f492b3 0xa4c45e888092b7 0x257e139829292bb 0x13ba4b0c4b10ac5) (w 0x218c30d496389f6 0x16762ce860290c7 0x84a4b2c54d0b05 0x1674335496783e2)) (q (w 0x160a4b4c2930b3b 0x9d4360496b89f6 0x25be13986fa92db 0x95a4b8c2710d89) (w 0x25d61478973917a 0x1a924bbc4f712c9 0x84a4bcc70500da 0x256432a497b83aa))))) (q (q (q (q (w 0x25660d682548cab 0x11aa4bec4af0929 0x14c43c4497f8702 0x1d5c11086aa9303) (w 0x261610082231307 0x199a4c1c8091305 0x9d43c64987919a 0xfac17982d89313)) (q (w 0xb0c1f7498b87e2 0x19fc329498d881a 0x144c1678358931f 0x22a628988a89323) (w 0xfc245cc8b90abd 0xab24c9c02b005e 0xb0c1a74995878a 0x1de404e88ea932f))) (q (q (w 0x14bc0f084d291d7 0x103415649998a56 0xb441f8499b8812 0x267e20a82ac933b) (w 0x2686279850d08f9 0x15824d1c3c10559 0x195412c49a587fa 0x79426846558932)) (q (w 0x22d24d3c5690ada 0x2841ac48b586f6 0x234c2f449a98a2e 0x234e0eb89208bd3) (w 0x26b613689ab84d2 0x149235ac6b50021 0x24e430549af8cd2 0x11ea49cc29f0006)))) (q (q (q (w 0x424d8c5150a22 0xe3415641a18342 0x26d604181549367 0x9b24dbc4750a8d) (w 0x217c23649b98482 0x904145485f88de 0x26f61e385829377 0x26fe3a082710d6d)) (q (w 0x15a24e0c1ad0d95 0x6140aa49c3899a 0x122423d49c58106 0x68c01d82ac88f7) (w 0x27264748452938f 0x54a4e5c37108ad 0x191433749cd888a 0x9b40eb81a48cdf))) (q (q (w 0xfba4e7c24104d2 0x2044157875b081e 0x19b430d866b067e 0xa4c2fe86030d1e) (w 0x1d4c3ab898306d2 0x143c28685050e8e 0x26fc07a87490b0e 0x5644e780670e82)) (q (w 0x15d42bb87590eaa 0x1a5c35b87430e96 0x11144e6815b030a 0x273607287170ea2) (w 0x1b640bb89bf12e9 0x8ec12087410e86 0x7d44e2828b0d2e 0x15dc3aa85750eb2))))))) (q (q (q (q (q (q (w 0x114a4e6c9cd088a 0x10442b449d187f2 0x7942b649d3899a 0x164c0cf49d58ad2) (w 0x275e12685370b27 0x276619583310175 0xf4247dc50d11f5 0x114a4edc13f1192)) (q (w 0x277e09f89dd908a 0x152a4f0c0ef027d 0xc2449c49e38482 0x23440a149e5860a) (w 0x27540d249e784ae 0x27ae45d828e93d3 0x1514257854d0ab9 0x236422b49ed894a))) (q (q (w 0x183431249ef87a6 0x217a1b9c373053e 0xe7449c460d8b0a 0x12bc29846258746) (w 0x9e414985630432 0x267e209899e90bf 0x115a4d9c3871365 0x27c60a08845908a)) (q (w 0x12c4202883d0ac5 0x2f400f803c907b 0x25ec10b401f8182 0x190a4bdc517007b) (w 0x9042a3466f8cde 0x12cc1b7851e93e7 0x89c13b819e93eb 0x27de148828f0452)))) (q (q (q (w 0xebc4fcc57d0a89 0x161427782d70546 0x237425649fb88f2 0x16143a88717094a) (w 0x155415648dd88f2 0x27ec1f082c90a8a 0x13d4188830f11ba 0x2c23c85850ea2)) (q (w 0x152246ec1f5061f 0x5a435b49fb8476 0x115c481833a93fb 0x280621886d893ff) (w 0x1a3c31e8a0388a6 0x152411d82570be2 0x1d341f983c702d2 0x2816076844107da))) (q (q (w 0x27ee12b854d13f5 0x191433d85f70ac2 0xf4c31586310d1e 0x28143a482b507fa) (w 0x2c37b810d01da 0x1adc13a88dd0ea6 0x27ec4a04a058e82 0x1a3c322867b0bee)) (q (w 0x3d41e9862b0c62 0x1d243a682b507fa 0x281413a8449088a 0x1d0446e87530d6e) (w 0x2346468825693f7 0x237416c89fb0e8d 0x9bc12b49fb8e96 0x195c24a84af0ad6))))) (q (q (q (q (w 0xf4c31886450bee 0x1ada502c23b0e82 0xad45028a0781ea 0x27a41f9840b0e92) (w 0x154c2a2854908ea 0x1d4c3a087510e2e 0x282627d8756940b 0x20e6316883908a5)) (q (w 0x1d1c50289fb0eb5 0x19c1a949fb91ba 0x16144f7890f06b6 0x1d3422387490896) (w 0xdfc4f0490f8886 0x1b6422b81290c8e 0x1614043835306b6 0x5a43a584470e92))) (q (q (w 0x112c37b84430e9a 0x4fc21283d09417 0x182434785c50c56 0x3ec506c6470c7a) (w 0x283c4e58a08941f 0x1adc0b48a0b0d2e 0x1c5c2a989e907e6 0x110c3a6874b0ea2)) (q (w 0x111c3a4844b0dee 0xe1441e87569417 0x1614043835306b6 0x1bdc221874d02d2) (w 0x23242f040878896 0xd4c312806707a2 0x3ec2c2835b06da 0xdb4507845686db)))) (q (q (q (w 0xacc15d80870d2e 0x1d1413a8169121e 0x1d2c01f874f0e2a 0x1bdc07d84430e9a) (w 0x1adc22387490896 0x1d4c505875b1256 0xb6c221874d088e 0x23743a089fb088e)) (q (w 0xace422813e810f 0xaee2a9840b13d1 0x4fa1b6c3650a3d 0x12c450448cb9196) (w 0x26ea46ec657092a 0x15542a2490f83ea 0x115a504c47913f7 0x9042a44a0b86c2))) (q (q (w 0x284e20284529423 0x285632684770929 0x90450bc5550a91 0x27ea043c0871433) (w 0xa2a043c08709c6 0x286e43c854b09ca 0x4450d80d5142d 0xf4a043c717010e)) (q (w 0x1adc32283fd0c62 0x1d045078a02942f 0x1d2c37b81690482 0x28445024a038896) (w 0x1d3435b8a030e8e 0x1d244f483f3133e 0x1c5c2a982bb0a92 0xa2a15dc2a70ea2)))))) (q (q (q (q (q (w 0x278c12084e5026a 0x1ada501c007000a 0x283c2294a0581de 0x1d0450089fd141f) (w 0x1bdc3a6892b1406 0x112c22187490e96 0x27f437b4a03888e 0x11043a68a1b8892)) (q (w 0x287e20286b6943b 0xd94229866f0a3d 0x13ec3ab8a010962 0x1d3450e8a1f09ee) (w 0x28763a384410e96 0x28864dc81b90349 0x1ada308c611053d 0x25245104117822e))) (q (q (w 0x143a88717089a 0xf4a4a4c741089e 0x23743228631140e 0x15542a28475056a) (w 0x114a503c7470e92 0x281c4a44a2193fa 0xf4a4a4c75b1256 0xff435b4a07940a)) (q (w 0x237423a89fa9447 0x28643a080fb142e 0x25243a684450dee 0x1d1c50e8749056a) (w 0x21c15d875b1406 0x161a043ca090ea6 0x9e43a142bb8a1e 0x125442585629293)))) (q (q (q (w 0x280e3a987570962 0x12522f8c8490be1 0x149c2b44849910a 0x151426f8586910b) (w 0x3d40c089ee9413 0x28661fc86b6942f 0x282250ec6450c61 0x7d443c4a098aaa)) (q (w 0x11ac0c28396944b 0x2822513c50508da 0x13842c34087810e 0x210c419851e89c3) (w 0x28263a987570962 0x191c514c607051d 0x28b60ad81549457 0xfaa2fcc6090bf1))) (q (q (w 0xd3a517c3e9005a 0x2822518c3550052 0x1142504c75706ca 0x11ba519c51f0cde) (w 0x147c09f835b02b6 0x1a3c33f86670b7e 0x96a316c62b0c5a 0xb641f44a358bf2)) (q (w 0xfcc1f44a37945e 0xd3c51882da9473 0x28ee13d856e9463 0xab251ec3650a45) (w 0x1d440438a3f89fe 0x2906207846a810f 0x2482521c751147d 0x291613382690056))))) (q (q (q (q (w 0x269a523c2410e81 0xab41df8a498786 0x292e043875109fe 0xad428f8987079d) (w 0x45c22b498786ca 0x18bc320856307a2 0x147c335866d0d02 0x1d1c2878a3106b6)) (q (w 0xea43a4892b130e 0x1d6c25884ff055a 0x13dc3a887571496 0x1d343a980870736) (w 0x292e2828586822f 0x4fa08bc4e1022e 0x143c51844e181f6 0xcbc196846a949b))) (q (q (w 0x2922528c2ad149f 0x13fc524c2ad133e 0x294e3a88087022e 0xf0c1e0888508d5) (w 0x294c27e82ad133e 0x294e08b80870ea2 0x182a52ac2790d6d 0x182e14f86490d0a)) (q (w 0x3bc094862d079d 0x1adc36c82b507fa 0x143c51387470dee 0x1d242c387570962) (w 0xea41df83c10e96 0x13dc3a884ff055a 0x1d6c08b80870736 0xf3a08bc75314a6)))) (q (q (q (w 0x292c08b462d9446 0x1d441d48a3e822f 0x18ec33a4a27810e 0x294e14f854f0c1e) (w 0x15742b1836b049e 0x199c33d89f50a3e 0x273c3a049f58962 0x18ac1e880e501f6)) (q (w 0x112c37b89f50d1e 0x24ac25889870e8e 0xefc1e189a70eb6 0x1d2427f82ad0766) (w 0x1d3c38b8745144e 0xe6c27b85350ea2 0x1d5c08b8753010e 0x273e2588494930f))) (q (q (w 0x11dc1af83630c15 0x191433388dd0a3e 0x1d1431586310d1e 0x13dc26b874f0e2a) (w 0xecc3ad862d0962 0x1d4427f82ad1492 0x1d5c043839b0a6a 0x1d242218747056a)) (q (w 0x45c4c3874d0882 0x15ba08bc4fb0ea6 0x182e26184a703ae 0x18b626181bb094d) (w 0x154415683bf13d1 0x14342c3463189fe 0x21a4c3c11711bb 0x18c638b87510c62)))))))) (q (q (q (q (q (q (q (w 0x12944fac2d31449 0x12b2513c50d08f2 0x27d651381db13ea 0x289e253802f05ad) (w 0xb4c2564a49894a 0xc4400881bd14af 0x11e44fa84f494b3 0x11e40d28a590a1a)) (q (w 0x18bc1e749f58a1a 0x12b433582af0cda 0x12bc26a81db0a3e 0x27d43a383651492) (w 0xf0c3a4892b0a8e 0x1c5c52183ab0752 0x21c1cd84f70ea2 0x1d5c08b850d08f2))) (q (q (w 0x216c256466b8c62 0x289427a485b894a 0xea41ec8a5093eb 0x290e043875107c2) (w 0xc542a3828309e9 0x1c1d782a70786 0x261c22182d7000a 0x18c442d80871486)) (q (w 0x1d4408b84790a1a 0x21e27d866b0e9a 0x9043a189bf051d 0x190c0ba86450c0a) (w 0x152421584510db2 0xd9404385510b06 0x1adc1f987570e8e 0xa2a08bc50f146e)))) (q (q (q (w 0x15442c14631819e 0x45e08b85868cd7 0x1d3420782bb146d 0x3b41594117822e) (w 0xfcc0b181290d6e 0x1d442a889a70db2 0x1d042a88a108567 0x1d1c3a583650566)) (q (w 0x1124223874d0dee 0x45e3ab81170882 0x143c45a830d1461 0x18ec50a42b3855a) (w 0xc31285950966 0xf4c18483a3002e 0x18ac405833f079e 0x191434786570c36))) (q (q (w 0xad422886430c7a 0x76c268401786ca 0x1d3400b87468967 0x10f41f98a4d0e96) (w 0x269c21583250656 0x1c543a285510cd6 0x1d4c26b85350e9e 0x1d243a882ad0632)) (q (w 0x5e0438757022e 0x114208bc3f3140d 0x13c2312c3d311b2 0x19ac2a483250506) (w 0x21c00b85850aa2 0xa7a00bc751055a 0x11d42a249878c1e 0x107c4054a078a9a))))) (q (q (q (q (w 0x19fc31e861d08a2 0xd9432886530d1e 0x19fc0ff89ae8ca7 0x282432e867d09f2) (w 0x19242a686850aba 0x1d1423a84770a8a 0x135c29a874f0e2a 0x1d5c1b287530962)) (q (w 0x1976215858289f3 0x1534347863d08a2 0x12c424a884d0ca2 0x26be3ab83650ea6) (w 0x1144421842b12c9 0x28da4b2c63d0cf6 0x285600b82bb0836 0x1d0c13c8173051d))) (q (q (w 0x19f433f86010db2 0x28dc1f9855d0d6e 0x22ac2c1854d0576 0x12c43a88087142a) (w 0x1d4c3ab80170eb6 0xad427c89ae942b 0x24ac15d8a438e8e 0x1d6c18c8753010e)) (q (w 0x56c3064a518e92 0x253c27984ef051e 0x152c4f186010506 0x213433e84750cfe) (w 0x1d0c25887510aba 0x20442ce82908c1b 0xe240ad8a599012 0xfcc235846d06b6)))) (q (q (q (w 0xad42a687430c1a 0xacc45587470b06 0x28543a48a510e9a 0x1d441568753010e) (w 0xace3ab80170eb6 0xffc306c1ff10c9 0x259428f85250806 0x12c43a787450cce)) (q (w 0x28564a7828e92cb 0x191407286051372 0x4a40b18643027e 0x280436c874308a2) (w 0x12c427c8497034e 0x259434786510b76 0x1d5c3a984d706ca 0x1d1c3a58319143e))) (q (q (w 0x1124223874d0dee 0x152227cc75b0882 0x280451049658506 0x157433e867f0c7e) (w 0x1bdc27889650a9a 0x1614258844b061a 0xc643a9892b1486 0x13e43a4875b0eae)) (q (w 0x152c14184ee8cfb 0x27da4b2c84d08ea 0x17f436c874302c2 0x11dc24a86510d1e) (w 0x183c31d85cb0c9a 0x25941fd83f5053e 0xad445585830a9a 0x110c22287470dee)))))) (q (q (q (q (q (w 0x1c543a2867d0e9a 0xc6426b85350e9e 0x1d4c3ab875b0962 0xacc27c87490b0a) (w 0x21c3a882ad002e 0xa7e52580178e96 0xcac29584c90349 0x1152159c5050cd6)) (q (w 0x5b4037833d1206 0x1c5c15944f986ce 0x5c3a882ad010e 0x183e09486d88567) (w 0x187c22a841f0679 0x1704347866d0c7a 0x1bc30781410b76 0x16ee22486f702da))) (q (q (w 0x6c1d1839d13c9 0x126c19d83cf096a 0x195c30d862b092a 0x190c31e86450d1e) (w 0xe8e15a84510c4a 0x16ec3a4892b1402 0x13b43a6869708ea 0xc8c4d9838b0e8e)) (q (w 0x1d6c4cc835b06ee 0x1c543a2829f0566 0xab43a980870e9e 0x5e00b85050ea2) (w 0x187c33685c10281 0x5e00b874a853f 0x1c5c33583c513d1 0x5c2a980870ea2)))) (q (q (q (w 0x16ee07d82568567 0x266230dc555002d 0x28543a1461f8a0a 0x21c1e285828c57) (w 0x26ba328c61b002e 0x160c21d874d1256 0x14142a284750eb6 0x143c3a38749056a)) (q (w 0x21c2878a370ea6 0x194430d82b3002e 0x28ac229461b8b0e 0x13b402d83148ca3) (w 0x288c426467d89de 0x213652a87428d1f 0x25963a989cf0ead 0x15544f4c43b0b05))) (q (q (w 0x151423a89ae93ef 0xe8a4d7c753056a 0x1d3c38a87450cba 0x26641ad874b0cbb) (w 0x27a43a6892b135e 0x1d6c3a987510e8e 0x151423a87490b0a 0x58c5078a46935f)) (q (w 0x24ac2c1842b0db2 0x110c3a586f70e9a 0x186c2a489af0896 0x1d2404380170566) (w 0xfb24d7c0170aaa 0x259409f82af01ca 0x191430486570b8a 0x58c22a86430c8e))))) (q (q (q (q (w 0x183c21583c50db2 0x17163ab83650b06 0x191430282410c55 0x160c21584550c86) (w 0x17144cc835b13fa 0x1bdc3ad87510a92 0x1d2c33e84750aaa 0x1124223874d0e8e)) (q (w 0x186c2c289af0882 0x21c00b82a70566 0xace1ad8524802f 0x25fa2e2c8ab0b05) (w 0xd6c22b461b8886 0x190e16783e88c57 0x23ec322c2830a95 0x5e00b808708f2))) (q (q (w 0x125a25dc4bb0a55 0x1440ab497f834e 0x17124d7c58502a6 0x1d4404380170a7a) (w 0x9b40eb81ca941f 0x233c1e741cb84d2 0x253c5118563142b 0x12c400380d30396)) (q (w 0xf0c2a0875b075e 0xad445585c50cd6 0x21c3a887170e92 0x1d5c3a980170736) (w 0x72e28787470a0a 0xab238bc27913d5 0x5c0e583a9087a 0x1bc0a0494f8ea2)))) (q (q (q (w 0x1d442a085c49443 0x290e157833e9447 0x1d0a528c2710525 0x56c335875b14b2) (w 0x11ac236835b0712 0x14143ab85850ea6 0x1b640b9871694ab 0x103c3ad86b70e86)) (q (w 0x151c2a68a5507e6 0xea4156894f1446 0x5c04387510396 0x112c2c341cb941e) (w 0x283e0378696929f 0x71a23dc19b08f5 0x6540e741c7832a 0x15662478558839f))) (q (q (w 0x91a23fc19b08fd 0x65c0fb42478332 0x7360ca81cc83ef 0x133a281c48d0a05) (w 0x122c26844cf8916 0x135624584d489a3 0x22a2269c48b09a5 0x112c4d448a9888e)) (q (w 0x26c60cd89b09353 0x153a511c4411481 0xa54160454f890e 0xc2e14b830a8583) (w 0x12e20f6c18f03d9 0x64411e44b98906 0x6be0c681ae847b 0x6c21d3c299074d))))))) (q (q (q (q (q (q (w 0xa5415f41b1831a 0xaf614a82bc857f 0x26720c9c19308ed 0x11044c64477888e) (w 0x267622289c4931b 0x2732453c443114d 0x121c4eb49c58266 0x275e14b89e4939b)) (q (w 0xe8a4f2c3f9142d 0x165400143a387ee 0x165e2cb80028b2b 0xa2c6c58d0005) (w 0x1644001458f8b1e 0x16462e3819e8007 0x15e20cfc5cb033d 0x1a2c2bc45c78d12))) (q (q (w 0x16de34685b68af3 0x16b22d9c67f0b65 0x18242d745ad8cda 0x16d630485b48b5f) (w 0x19222dcc6090b71 0x1a1430945cb8d0a 0x16c634285b08c13 0x175a2e7c6850b9d)) (q (w 0x1a1c2ec45d78d0a 0x1636343858c8bb3 0x189a309c6790c95 0x19e432d46278cf2) (w 0x163e33c858e8c93 0xa2d3c6650b4d 0x18ec30b40038cca 0x165631d85948c2f)))) (q (q (q (w 0x16a231dc63b130d 0x17ec2ea45a98bf6 0x177e2fd85de8bab 0x165a2f7c5fb0bdd) (w 0x65400845978bf6 0x66e0cd8010832b 0x420cbc1970021 0x1c8400841998332)) (q (w 0x192e37a80108bf7 0x4232dc7310021 0x1ce400846658e7a 0x19e636b80108cdb) (w 0x4233fc73f0021 0x240d240118e6a 0x3600681a48013 0x64a007c00f0349))) (q (q (w 0x11fa0c9c4810536 0x12244d841a58912 0x12060c889cc88ff 0x1d4415683c30b89) (w 0x1712342c017010e 0x161a343c0870ea2 0xfd431d46898396 0xe24408468b87f6)) (q (w 0xad4347468d86b6 0x11043a484430e8e 0x210a347c7530eae 0x19340c946d7942a) (w 0x1d5c36b868b0d1e 0x1d1c15a87450e9e 0x1d4c22087490886 0xc8c2a889990eb6))))) (q (q (q (q (w 0x1a1c2a6853d09da 0x21c26b85350ea2 0x1a140e583190736 0x23740e5c689002e) (w 0x12b40ed800e8d0b 0xa9c1d7800705ae 0x11042218a49062a 0x1434276805b0d0a)) (q (w 0x5c0e5847911f6 0x1d2a0e5c751010e 0x72c342c7550aee 0x1a1e2bb87548397) (w 0xb62010c0211241 0x9c13646898052 0x3400481988d1f 0x1bd6197852e8daf))) (q (q (w 0x26b2390c8d304d9 0xa2a398c00701a6 0x2c06b873583ee 0x1cf630382908e73) (w 0x1cfe148859d0a45 0xf42469c5950bd9 0x158a4c3c561119e 0x4a427049b19056)) (q (w 0x28562808998939b 0x285e2a383c30a95 0xc5a520c5130b0d 0x29561ab834f00aa) (w 0x66a4f4c50313d1 0x148a52cc10501fe 0xeba52dc3691252 0x14c0fb4a5d81a6)))) (q (q (q (w 0x20b6416856294bf 0x8642578a618526 0x161a531c52f0a56 0x2448b4a658a0e) (w 0x1522533c00d001e 0x6ec1404a698736 0xcf2535c9b904d2 0x1bc1b4829f853e)) (q (w 0x29be09489e094db 0x9a24dbc23b136d 0xf42538c24301fe 0xb5448b4a738736) (w 0x29de0ea826694eb 0x261a53cc0ef13b5 0x15d43a5498781ea 0x20641474a7b8eb2))) (q (q (w 0x29fe42d875294fb 0x147a540c0f507a1 0x9c0ca4a8389ee 0x261e13a8986950b) (w 0xac615b82b113ad 0x18ca543c4fb0cf9 0x2240ab4a899452 0xabc15a8a7e9517)) (q (w 0x110c15d4a7f8ea2 0x2a3e2818582951b 0x2a46149859d0a49 0xfc2398c0d90e61) (w 0x15642c14a938052 0x26641ad865c8ab3 0x11d423c853d0ea6 0x5c043875b0ea2)))))) (q (q (q (q (q (w 0x1d44533465d8a0a 0x2664195896a94cf 0x2a5628284790a7a 0x1d4c23c850d14fd) (w 0x5c1cd83cf056a 0x7d453a885a952f 0x1d4447d84790a1a 0x29d600b83ad010e)) (q (w 0x1d4c258884d0ac5 0x20ac54b874914ea 0x114431e863f119a 0x2a663ad875706ca) (w 0x266429584bf14cd 0x1d4433e84ed0646 0x25aa54dc505010e 0x2a6c29e8a951346))) (q (q (w 0x21c00b8a011532 0x1d1c3a885770eaa 0x1d342ba87590e96 0x1d6c3a68a1f0e96) (w 0x2a76153841a9533 0x15644dec3c51379 0x2a860c0828e953f 0xb2428384bd0949)) (q (w 0x2a96150867c9547 0x14aa50dca1b0b0d 0x14b2553c2f505e2 0x20d2554c52f05f2) (w 0x213414948358a1a 0x2ab623c84ec9557 0x93c2a74aaf8a1a 0xea42a24ab18ac6)))) (q (q (q (w 0x2ac42ae4ab38aaa 0x2ad619480b89563 0x106a446c5051119 0xfc41e38ab785e6) (w 0x183255cc1030a92 0x12c428f85250642 0x2aee16483e88c1b 0xfa255ec89b08a5)) (q (w 0x5c164883505f6 0x2b06181833c957f 0x129a561c54d0a8d 0x25d2562c4ad05ea) (w 0x132c5334ac781f6 0xd943ab8ac9911a 0x21b44b54acb86b6 0x24e2436c50509f6))) (q (q (w 0x132c2954acd80ea 0x2b461d18752959f 0x2b2c33e88dd08ea 0x1d3c28284fb1402) (w 0x1d2c19a87150e8a 0x20ec5584ad38542 0x15d420e839d08a2 0x18fc500845095ab)) (q (w 0x19cc56a83cf118e 0x194c24a81930b96 0x23743a982b50962 0x5c569875706ca) (w 0x15dc3aa85750eb2 0x197454d46538e96 0x1d6c19a8ad30cbb 0x15d43ac892b0e92))))) (q (q (q (q (w 0x19ce3a585770eaa 0x18fc19d841f08a1 0xf3c31788c7113e 0x15dc46e875495a7) (w 0xad43a94ad58e96 0x1d5c1b28ad315aa 0x1d6c329839b0ce6 0x194e3a5892b0e92)) (q (w 0x280423a847915a1 0x1c543a2874f0cfa 0x19ce2c2874b066a 0x6f448b8a25061d) (w 0x152c562824514ce 0xc3e00b858508f2 0xad42588a071091 0x1d5c18787531412))) (q (q (w 0x2b2c33984f709f6 0x2a6a187c0170542 0x13ec4b5853d154a 0xa8c00783ae8ce7) (w 0x11e441a8a7f098a 0x2b4c15782b50ea6 0xe6c339875706ca 0x1d443298585061e)) (q (w 0x24ac3a4875b066a 0x15dc3aa85750eb2 0xc9433e430f8e96 0x10fa329c479155a) (w 0x1974424c2a10546 0x19763a5844f066a 0x18f44668849152d 0x19743ab836508a2)))) (q (q (q (w 0x1d643aa830f0856 0x24ac3a585750aee 0xfba187c44f0e92 0x91c145465d85aa) (w 0x281e1508a9c9257 0x2ac2504caa707d1 0x198c33b8807053a 0x7fc0e9824f0b32)) (q (w 0x20ac29288430ac6 0x28cc320863f1252 0x287c127c4b108a2 0xbdc17d888c853b) (w 0x198e43c828a8b33 0x141427d85991411 0x1d0413a82569413 0x2ac2519c23b0482))) (q (q (w 0x18ec33486751056 0x93c217842d0c1a 0xd94306ca1f0962 0xb7c50487530eae) (w 0x1d143a78017157e 0x1d643aa874b0e2a 0x19ce28286729413 0x1c543a78a01049d)) (q (w 0x287c1b285770aea 0x19cc3ab8a750ea6 0x1d543ad830f1412 0x1d2c2ba87590aee) (w 0x1314533424f866a 0x1d4a50fc2c9106a 0x183616f8a1f0c1a 0x19cc3ab8365049e))))))))) (q (q (q (q (q (q (q (q (w 0x1c543a2874f1412 0x1d64187875b066a 0x1d2c2bb87550aea 0x21345078914849f) (w 0xfb410c823301ca 0x2aa45338a1b0e86 0x19cc00b8599154e 0x19ce3ad833509f6)) (q (w 0xd94306844f1531 0x112437b86730eae 0x1d143a7824f0b0a 0x1d543ad83350e2a) (w 0x1d2c2ba87590aee 0x2a54156424f861e 0x1d4400b8a9b0752 0x1d4a306c84909f6))) (q (q (w 0x1d3c53a829d853a 0x1d643aa875b0e2a 0xa72339c7570856 0x1c543a78673143e) (w 0x18343ab842b0eb6 0xd9422787590eaa 0x113c19a860d0eae 0x15d43ac85770eaa)) (q (w 0x93e127830f0e96 0x11ba14ec0d504d1 0x2c1d7430f9366 0xad41e7460d862a) (w 0x1c5606c87388ce7 0xad43aa88350ea5 0x1bc19e833f060e 0xe3c17c82f10d2e)))) (q (q (q (w 0x1024236473986b6 0x245a187c441061e 0xfac1f783ad0596 0x28262cc88a0909b) (w 0x223433e84bd08f9 0xf42507c4fb0a0a 0x28243434a05940a 0x1d3453d81cb0e96)) (q (w 0x9041334a1b849e 0x19c43038aaa94eb 0x1d0c408880902ee 0xbc441a86970ea6) (w 0x1b641ad82f9071e 0x6ba53fc7570396 0x175411480f501e6 0x193c14983d30932))) (q (q (w 0x64c30388cd1026 0x158c50186830cf6 0x1d4c258817304f2 0xad43a180f38eae) (w 0x1d2435b88350ea6 0xfcc20682f305f6 0x15dc3aa8a7f08e2 0x1d2c36c85350eb6)) (q (w 0x93c3a68a7b0396 0x9bc43541af9436 0xa4c3a080e50bab 0x4a40b089cd027e) (w 0x1964303837f0e86 0x1d4c36c82b5092a 0x194c257821908ea 0x2234239852f0cfa))))) (q (q (q (q (w 0x15dc3aa859909f6 0x72c1508335071a 0x11043a4858514f6 0x6bc3a584450dee) (w 0x72a327c24f0e9a 0x199c40847398e72 0x1ce441a89010ea6 0xd6c17c838f05e2)) (q (w 0x11d456147398396 0x19ec51984951086 0x18bc46685f910a2 0x12c415a81170c66) (w 0x1adc41a80ef0ea6 0x72c1f982f305f6 0x1ce639c84729407 0x15142a38245075d))) (q (q (w 0x11e4519c57b1437 0xff40794a7f8ca6 0xad436c87430d6e 0x161453f80f38ea6) (w 0x280c39c83350546 0x1d6c22286f70eaa 0x193c3ab874b0aee 0x72c0d784410e92)) (q (w 0x93c3a68a7b0a6a 0x15dc5648754835f 0x29ec0e5838d0e96 0x3ca327c24f0e9a) (w 0x14d43ad84d7106a 0x72c17882f90c9e 0x3ce127874d14f6 0x16fc23c882b13d9)))) (q (q (q (w 0xabc15a89e10ea6 0xf441e9839b084a 0x1d540d7815b14f6 0x3bc3ad83fd0aee) (w 0xdfc307813e8e73 0x1adc07787390c66 0x11ac2c284450dee 0x1d2c2bb875501e6)) (q (w 0x6bc0ad824f0e9a 0x2714083891681e7 0x170449488108c1f 0x183c37b806f0286) (w 0x1d541d688350ea6 0x15dc34b83e901ca 0xbe41c782f11106 0x1104235874b06b6))) (q (q (w 0x72c3ad80f30e92 0x56c53d824f0e9a 0x3ce3278757035e 0x24a42b089770a45) (w 0xa4c30086031056 0x1d0c404836904f2 0x1ce60ad81850d2e 0x233433d89490ac5)) (q (w 0x1bdc25882b5022e 0x193c3ab83f30e72 0x10343a4875b035e 0x29ec0e580f30d6e) (w 0x1a1208bc24f0e9a 0xbec08b8753106a 0x29ec0e580f305e6 0x298a079c24f0e9a)))))) (q (q (q (q (q (w 0x1d4a08bc4fb0a0a 0x24a42c388110a1a 0x260c1b482930c06 0x56c1fe81170eae) (w 0x15dc3aa846708ba 0x61434b80f30e96 0x1adc3ad874304f2 0x45e127874d035e)) (q (w 0x1d2442681010c1d 0x29ec0e589c5022e 0x1d2c0d7846508ba 0x45e127874d01e6) (w 0xad43a9850d14fd 0x27842df88c707a6 0xf3435b83fd01de 0x72c151875b066a))) (q (q (w 0x1d540d7815b14f6 0x45c37b81290aee 0x1d34079874b0db2 0x29f409f445d849e) (w 0x183e13c80ed08cb 0x147c33081ff100d 0xc1419b863b0a4a 0xe6c23a842912ca)) (q (w 0x15341dc85490a8e 0x19c4341855f0ac6 0x90451486390cb2 0x1d3c13c860f0e82) (w 0x10ac0ad82df0e8a 0x1bdc36c81290d6e 0x2b243ab84b1022e 0x287c3a981af08ce)))) (q (q (q (w 0x15dc3aa845d0e92 0x1d34079874b0396 0x1d0c3ad8a7b049e 0x45e137828e81e7) (w 0xfba0d7c1070cb9 0x14042c141ff8596 0xfbc0338a42849f 0xd74566430582b2)) (q (w 0x104420582ac86bb 0x12941798a488773 0xf14195880c88bb 0x18e64d18a368c1f) (w 0xa3a327c4fd0a55 0x8fc13646619122 0x14b40ee856e8d2f 0x1ce627d85050992))) (q (q (w 0x22323a7c0f50e81 0x22343ab47559366 0x1292406c35b06ca 0x26cc327481187ba) (w 0x11741ec80168c9f 0x20d423c850d05e6 0x21c329866a909b 0x161a043c50d0982)) (q (w 0x3b409f48918a32 0xa841538416922f 0x259644c84569293 0xa3c137886b137d) (w 0x114c32386070e86 0xf6c21586d902ea 0x13fc00b86b70cd6 0x1d343a883b90822))))) (q (q (q (q (w 0x1b6653d80f307e6 0x18bc23a88510929 0xad406c83cf0a8e 0x1d4c1cd83bf075e) (w 0x12bc17d8087002e 0x1d242a883f3066a 0x1adc120874e810f 0x1074312839b0a92)) (q (w 0x1d4c15a83f315a6 0xcd4043884d101a 0x29ec07985510e9a 0x1a1c3a586d90e92) (w 0x10fc33540878e96 0x15444ea8a668c4b 0x3cc53d80870db3 0xab4280866a810f))) (q (q (w 0x1d461208a448e9f 0x29ec0e584150db1 0x1342043c08701e6 0xb3c25240f383c2) (w 0x2440aa46d98a26 0xd3c1798a308ea7 0x21c15d8746901b 0xb4442e83ee909b)) (q (w 0x21ae1fc8a8090bb 0x156615684ff0ab1 0xc4427a805306a9 0x20ec22949778a1e) (w 0x268e07d81429077 0x2652342c84d0d09 0x143c343484d864a 0x26560728a728d0f)))) (q (q (q (w 0xfaa4dfc31106a9 0xaf24e2c3ad0206 0xd3a15ec497003a 0xddc4a849e1861a) (w 0x265e1be899692a3 0x29324f6c3ad07d5 0xab2501c2a1061a 0x287e27d8599137a)) (q (w 0xa2a518c2c314a9 0x18ec33a4a43848a 0x15242708a46949b 0x2814523c39b084a) (w 0x2334323837f0aa2 0x1582539c4530c7a 0x15343a080e50baa 0x109452384e1027e))) (q (q (w 0x112c37b84470e92 0x281404387470e96 0x23344158a730eb6 0x191c31e863f06fe) (w 0x112c37b874908a6 0x1d1c2238a7b0e96 0x111c3a48a19010e 0x1d3434280870e8e)) (q (w 0x1a1422586f713fa 0x17563a680870e8e 0x1a1628f866f08ad 0x295a4fec3f708ad) (w 0xb4c2554a05838a 0x111c2c34a19838a 0xfbc0698642948f 0x216a52bc2cf088e))))))) (q (q (q (q (q (q (w 0x1252539c4a505f6 0x28043a542bd857a 0x149224ac74d0baa 0xdc44e585d58cde) (w 0x1d361d083d08cdf 0x272e16183ad07d1 0x962500c0ff02a5 0x22ac2ac4a7b81ea)) (q (w 0xbcc2cc8a548ab3 0x23fc3a34a7f8542 0x1d1c3438495010e 0x22aa043c74b010e) (w 0x1256238846f082a 0x279a343c4ff0b05 0x142453f4a8181da 0x2a561ba899e94ff))) (q (q (w 0x14042c185650a55 0x2a6623c885a952f 0x65254dc8df0abd 0x11ea54ec02b01a6) (w 0x2aae0f882150386 0x1dba556c4310db5 0x101435c4abf8aee 0x1dd41fe86b89587)) (q (w 0x2b2e13c87749593 0x13d2566c1f10515 0xefc4304ad188f2 0x11de23b82d107de) (w 0xa2a3a0c9670e81 0x9e43284ad383ea 0x215c1034651880a 0x4b4097859495ab)))) (q (q (q (w 0x242e1c5890a825b 0x67e10d821f033d 0x1c6a56bc1610521 0x243b5800f001a) (w 0xf1c1df85448e37 0x2b6e045821495b3 0x2b6256ec0ef0d71 0xefc1d74adf88f2)) (q (w 0x25ec0e6821695c3 0x2076077881c95c7 0xd5a572c1b7094d 0xefc52e4ae78142) (w 0x13bc193831494bb 0x240c19e4ae989ea 0x29365268ab09207 0x11ba38dc76b0e35))) (q (q (w 0x12c45304ab18706 0x212c24c4a618446 0xbfc00f484b8ac6 0xab200fc0c103ce) (w 0x143456f845d05f6 0x6dc10842ff88f2 0x2bb6005811295d7 0x8f2577c1290281)) (q (w 0xd42578c24d0bda 0x822579c2d1011a 0x2a741f74af5834e 0x69c4a54af787d2) (w 0x2be625284ad095e 0xe522f4c5e90411 0x98c1454afb8646 0x22fe45f829295fb))))) (q (q (q (q (w 0xd5a57fc0d10331 0x26a64d489319262 0x84a580c82b0abd 0x7041354b038a16) (w 0x65c0ca8216960b 0x22fe13888be960f 0x2c2608381010e59 0x129425681db038d)) (q (w 0x2c360c086c29617 0x1b124b8c9710ecd 0x144c4964b0f82e6 0x2c461648b0a925b) (w 0x12aa589c10102a5 0x40435a4b1585f6 0xb3c2564b178d82 0x2c6e16482ac9633))) (q (q (w 0x1fc258ec2850a8d 0x88c45f4b1f924a 0x122c36c87e29643 0x88c52846d98912) (w 0x215e42b820494a3 0x2c8e17d82f507dd 0x2c962fe88b704a9 0x9f2593c0710411)) (q (w 0x12b2594c56d13aa 0x28c2595c0270052 0x2bb2518c2a11106 0x6b43ec4aed800a) (w 0x2cbe45b8258965b 0x2c52598c09d1259 0x125258ac513058a 0xbcc16d4a95952a)))) (q (q (q (w 0x17c030893a9667 0x4ac06e813680bf 0x4ae2a889f280c3 0x160c192828309e5) (w 0xee450d493b89fe 0x2b642a885471276 0x68c13e8b1e9277 0x1b5a49dc55b1276)) (q (w 0x24ec4ea85690916 0x15442a3854501b2 0x13bc19384f49277 0x1c403f8694864f) (w 0x1bfc036869e963f 0xad419f4b1f963e 0x2cde1b48524966b 0x1d9a342c3650d09))) (q (q (w 0x240c22b4b2d965a 0x88c48a490386ca 0x2cee15a881c9673 0x1dfc37d816d0d35) (w 0x25664ac8086967b 0x15aa59fc0ed1229 0x3ec4f34b4183ba 0x2d161b2833c9687)) (q (w 0x1bea5a3c17b0da9 0x19925a4c77900fe 0x19963f7800d0012 0x84c10880511509) (w 0x255e2258956950b 0x1c24004800d0c95 0x1c7a5a5c709001e 0x7bc0048b4d801e)))))) (q (q (q (q (q (w 0x345a64b4f8f06 0x1c7a5a6c7830012 0x142c1084b518136 0x2d4604a8b5096a7) (w 0x248241dc83b0ac1 0x24860ab89570142 0x2d5609881330e3d 0xb5a5abc2d30061)) (q (w 0x11e42564b59958a 0x1e1415a877a96b7 0x2d7e23c84a696bb 0x2d860ee81d70421) (w 0x83a5b1c3c1075d 0x1eba5b2c1dd03ae 0x151a5b3c36706e2 0x10143614b6988fe))) (q (q (w 0x26cc2984b6b8faa 0x2dbe1b8883c96db 0x2dba5b8c507124d 0x240419e4b6f82fe) (w 0x2dd627d852c96e7 0x262a5bbc3070679 0x4c45894b79875a 0x6fc1364b138892)) (q (w 0x2df62888ae896f7 0x424041808911d9 0x2e0628684aa96ff 0x2e0e282850708f5) (w 0x2df241cc8390e99 0x14444334b7d83e2 0x2e160f884f490cf 0x4325c3c1f116c1)))) (q (q (q (w 0x852517c3eb145e 0x2b6a595cb2b0386 0xe3c1564adb836a 0xac10a4b898712) (w 0x99c57f8585004a 0xbec2594b8b84d6 0x1aca259c56b0ada 0xa9c1ca4b8d880a)) (q (w 0x2e461b28454971f 0x14825c9c7091155 0x2e5e1118b958962 0x1c0a5ccc2331695) (w 0xda5cdc7110aea 0x115c19f82ef002a 0x1c3200ac367015e 0x141c26940378aee))) (q (q (w 0x1c0a177c52f0a66 0x15cc3884037806e 0x2e7e0ee8532973b 0x10544e1856f0af6) (w 0x146c38488ab120a 0x15445ce457b8992 0x1ce44ea870d120b 0x6b42fc8a7a9387)) (q (w 0x1bdc38586470e02 0x142c28384530772 0x14cc29881810a02 0x77437d86b30df2) (w 0x10ac264826f04f6 0x183c1f9857b0e0a 0x24142b5457b8e12 0x183c446870d0af6))))) (q (q (q (q (w 0x15ee26487091386 0x2234307c5730e19 0x24164d9846a8def 0x226422984310e05) (w 0x1b540c0828f0c0a 0x15ac13786fb0d66 0x183a53dc3f30992 0x1bda5cec71109f6)) (q (w 0x181444c845706b6 0x14b4282860e8def 0x1b540bd82910432 0x183c5a386f68c1f) (w 0x154438883f3173a 0x183e37d84c914f6 0x2e642c281870929 0xe1c2808533152e))) (q (q (w 0x1c243078705133e 0x2d2c4e1857b0992 0x149e29385828af7 0x2b82307c3910559) (w 0x5d435946f78772 0xbcc41a49c38daa 0x13fc5574a7b85f6 0xc444fa4b47861a)) (q (w 0x285c28683ab0c96 0x14344fa43ab88f2 0xeac4fd49f588f2 0xb4c1628b47055a) (w 0xeba1d5c4790e12 0x192a4fdc2d7000e 0x27ea5a3c2d5075a 0x152c50b8b47154a)))) (q (q (q (w 0x1434273805b0506 0x822273c3ab08f2 0x18344fc48a39146 0x13bc1d582a30592) (w 0x11e428684e7064e 0x1455982d68c1b 0xc9c30682ad062a 0x11e4286870909ce)) (q (w 0x27d450b44e78756 0x7d427a460d88f2 0x11e428684e713eb 0xb543068a3e93f3) (w 0x18362738aaf0e12 0x147c1b1835f1499 0x18bc46689290cf6 0xe6c35983fd079e))) (q (q (w 0x13ec2aa870f0a8a 0x29242578a3f0766 0x1bf4384860d0e02 0x11e428685350e0e) (w 0x1c4c1d586ff055e 0xd8e2738aaf09ee 0xe6c35983fd130d 0x6ec37c82450a96)) (q (w 0x286c2a684791696 0x2b1438089f90c96 0xd8c15182c9059a 0xb3623c850d0e26) (w 0x143449d862d1695 0x2d2a166c2cd08f2 0x11e428684ad03b6 0xd4a166c2cd106a)))))))) (q (q (q (q (q (q (q (w 0x14c21a8c3510b0a 0xbe426a43538a12 0xeae1fb886e86c7 0xeac36983f90fc1) (w 0xf3e42c87b68757 0xbe426885291605 0xa8c153839689a3 0xeac1e787c489cf)) (q (w 0xf3e02982108757 0x221a294c5110b0d 0xf3c10a460d83e6 0x18b61668710879f) (w 0x23b2383c0f50d65 0x42443f81330262 0xa8418b880e8e13 0x21660ae8916901f))) (q (q (w 0x21be1f482f50add 0xaac24584170ad1 0x161a152c2a5091e 0x177c30c48878a2a) (w 0x1c122efc30b03da 0x21de43b86950306 0x1d8248bc99b08e1 0x2b743b1498780fe)) (q (w 0x29361b2845693f3 0x11ba44ec17b1139 0xf6c52e4aa5830a 0x23ce28888f287b7) (w 0x21fa25dc5070975 0x111c4c8487f8892 0x21de43b8b3c9323 0x190a52ec44b1661)))) (q (q (q (w 0x141c4864643888e 0x278628789e0921b 0x2bca4cbc447132d 0x3c36b4aaf888e) (w 0x14de29b8af08daf 0x2dd256ec51515d5 0x144c58c4aeb8a0a 0x2bce0858b7a95e3)) (q (w 0x29ba42ec44710b9 0xbdc53f4a6f82ba 0x1836288860c94ff 0x2b8a437c41110dd) (w 0x111c5184ae38a2e 0x248622589209463 0x193a259c9250965 0x11fc555464f8a0a))) (q (q (w 0x26a622589a89557 0xc12581c50b0b0d 0x1405343058892 0x1c08a40a5814a) (w 0x14244cb40a78222 0x45622389ca8223 0x194a384c4490e11 0xa8450746538a1a)) (q (w 0x19460c08650932f 0x26a24e5c50d1531 0x111c23b49a98142 0x283e02c831688ef) (w 0x289a549c0251525 0x1262513c83508f2 0x69c10a4499856a 0x2c6619183149533))))) (q (q (q (q (w 0xaa4598c48d0cf9 0x14b25a3c489167b 0xfba5bac48b091a 0x941354b7b85b2) (w 0x2e760ba86dc9733 0x2e862538ac509a9 0xa7607f829d1401 0x1e925d1c4a30a8d)) (q (w 0x21f25d2c6a506d2 0x12c4402487d811e 0x3c5834ba78fee 0x34007867e960f) (w 0x12b25d4c7f10012 0xc442c54b5996b2 0x33c09a458b800a 0x2eb619980629757))) (q (q (w 0x29d25d7c3fd0d65 0x66a3a8c75103aa 0x1224004800d001e 0x2ece00781949763) (w 0xda43d84bb5801a 0x2b243b14bb78d5a 0x2eee258855e9773 0x17a5dec51711fd)) (q (w 0x4e409b80dd01be 0x49c092859680bf 0x2efe04582168273 0xc0c4d0c9a109e1) (w 0x29d401582689783 0x1b5c1344bc38482 0x2e625e2c02b0372 0xb1c1a84b99804e)))) (q (q (q (w 0x2f1e28884f4858f 0x2f26433851112b5 0x9a25e5c2250d29 0x6ec36b4bcd8206) (w 0x1bfa5e7c26904d6 0xb343864bd1856a 0xff407a894a97a7 0x144c47f494b84ea)) (q (w 0x2f565b08bb091ff 0x2c5a5ebc27b1761 0xa3258bc3cd020e 0x3c35a4bd99162) (w 0x1b2400486c9001a 0x1c5638a854897b7 0x42595c5851655 0x1f9c007800d0012))) (q (q (w 0x3c004819697bb 0x2f8622387a297bf 0x3c00680090e49 0x6b43b04be38f52) (w 0x15442b54be58f56 0x1e9418387c697cf 0x258e282896297d3 0x1b025f5c0710f61)) (q (w 0x19525f6c0fb01da 0x243974655835a 0x1a425f7c00d001e 0x27e20bcc17902ea) (w 0x3b436549f997da 0x2ddc3b04bed835a 0x1f5c5f74b778ede 0x199600786648faf)))))) (q (q (q (q (q (w 0x2bba5f7c1ad123d 0x6b43fc459f8b3e 0x1fc1a04bf18eea 0x2fd607d825897e7) (w 0x25a61118969172d 0x26da5fbc1d5042d 0x157c44084970a9a 0x26de415859b131e)) (q (w 0xa3a5fcc2230521 0x1e925fdc27102ce 0x1fc48f4bfd80fe 0x2ce60b08b3897ff) (w 0x3006110806d1229 0x15a22f7c5ef0ced 0x1e2233bc48f0916 0x8da4c2c9851012))) (q (q (w 0x77c11b4c0383ba 0x294205ec0bd0172 0xfaa0efc27112e6 0x13a40fb423781a2) (w 0x9e45504c0588fe 0x8540458878980f 0x10c0f64c09879e 0x303639883ae9817)) (q (w 0x822607c22d0b85 0x282a605c2051816 0x640d84a0b8806 0x1c02608c205040e) (w 0xc844324c1393f2 0x21960f982128643 0x1b0248ec0851239 0x8bc2e14c158ca2)))) (q (q (q (w 0x13f418684f0982f 0x110c1c184709833 0x30761158b369837 0xeba60fc1730d81) (w 0x2fea610c54b142e 0x3e42c4497392e6 0x309625f8aea9847 0x2a82613c54d1279)) (q (w 0x131c5b64c299032 0x30b65b485869857 0x2a0a617c3651079 0x1534235858306b6) (w 0x112c3d04a8387e6 0x126c17284b89863 0x20ac49e42e5892e 0x24f607b8c228973))) (q (q (w 0x114244ac4431129 0x6b45934c238806 0x30ce28082ac964f 0x24ea61ac55712a1) (w 0x8641044c3788f2 0x1e403985949873 0x13ec282852e9877 0x30fe455846c987b)) (q (w 0x31065c081a50951 0x2d62621c875040d 0xe2c3074b5988f2 0x20dc57a826a8c1f) (w 0xa4444985fd01ca 0x2e2e1e78b8a95eb 0x17345f382fb01e5 0x12f41c8853081e7))))) (q (q (q (q (w 0x12f626582ac8723 0x257a469c8d30479 0x654136495f8442 0x1b5c0078009001a) (w 0x50c43a820a988b 0x1c6c264877090eb 0xa5414c83d4988f 0x80c10a80869893)) (q (w 0x80e10c8067034e 0x32e0c880cb11a5 0x1382625c06d0d45 0x276a468c0fb11a2) (w 0x2644bd49db883a 0x313e0368892989b 0x2efa628c2b512a9 0x150c49d4bbf83e2))) (q (q (w 0x315604f821698a7 0x1aaa62bc221189d 0x2d9e5b3869f06ca 0x12aa4efc12913bd) (w 0x17c412b4c598986 0x31761fc86ba98b7 0x317e13880f512e9 0x1be2630c0f503bd)) (q (w 0x2b2c35c4987930e 0x262435d4acb929a 0x27e4383494d929a 0x1fc0a14707879a) (w 0x852631c0ef1313 0x2f7a632c22d0366 0x154450d4bdf801a 0x273421889dc98cf)))) (q (q (q (w 0x3c006813493bb 0x15d42bb87fc98d3 0x31b62ba871098d7 0x1b5a637c59d0a41) (w 0x9340654c718466 0x277e21889de98e7 0x82a63ac5770fb5 0x1fbc33245a38b46)) (q (w 0x13ba63bc5730ccb 0x31e62c28bb117be 0x31ee3d185770f59 0x251a63ec4311391) (w 0x1a6263fc22100e2 0x2002640c6af04e6 0x88c51e4c838ae6 0x32160ca8266947b))) (q (q (w 0x1a6a643c009001a 0x2312644c77900e2 0x322e15482ab087e 0x1fea646c5730fcd) (w 0x17545c84c8f8ae6 0x4a43e845d586ca 0x226c4384c918dde 0x1fea64acb911927)) (q (w 0xa2a64bc7d10aee 0x184264ccbdf18d2 0x1e6221bc439086e 0x2bba64dc7930aee) (w 0x228c59a4c9d86fe 0x30f43d648a3835a 0x120c2ae47ad8f5e 0x7542964487890e))))))) (q (q (q (q (q (q (w 0x30f45548afa966b 0x2bee2c284fb09e2 0x69c64fc26f04d5 0x1d92650c2090526) (w 0x29d2651c7b501f6 0x22f45fa4ca58376 0x31e627d8c78917b 0x2834229842113b5)) (q (w 0x28361c28c3c93b7 0x2f0c653c19b1841 0x10c43784ca98482 0x1f3c2b987d29957) (w 0x1c09a4cad98d6 0x15d43e14caf800a 0x1b5c64c4cb18f6a 0x321e36b8c869933))) (q (q (w 0x242a642c1991909 0x17cc12d490b8b0a 0x32ce22587028be7 0x16145744cb58f46) (w 0xd861b08c2295d3 0x1d9224cc1ad0931 0x25f42b74abf957e 0x308e5d88ae892fb)) (q (w 0x32de148889b1721 0x112c5ef800d1845 0x1d8413987b29847 0x1c6c1398ba89973) (w 0x2fc0248bac9977 0x19b2024c52f0182 0x2eb60068009001e 0x8265ec17b0dc1)))) (q (q (q (w 0x8ec12d402183b2 0x28965128326997f 0x1b721cfc39f1271 0x10c436e4cc182c6) (w 0x16c62d885c89987 0x29b2662c1e117bd 0x3082536c3070252 0x2bba663c6d7001e)) (q (w 0x1f52664c431114a 0x1f32665c7ff0aee 0x1c3a666c7f30aee 0x1b5c6104bcb9796) (w 0x321e0078c86999f 0x33463d782250d3d 0x52669c3651991 0x326200ac4370b52))) (q (q (w 0x16a65d88585167a 0x16145748b3d17bd 0x33243514b3d9762 0x58c4ee4cd58d26) (w 0x112c6368cb293bb 0x1b3c0c0878898db 0x33660b78cc099af 0x336e36185750da1)) (q (w 0x20462c288110c15 0x276e07783f913b5 0x1bec35d8cd90ef6 0x333a66ec4470efa) (w 0x1cb2667c00f1762 0x337e007800d0012 0x1b0c670c5770d99 0x1ed42bb87be99c7))))) (q (q (q (q (w 0x270e66c89c299cb 0x2eb2673c0ef0f79 0xad43fa4bad8fd6 0x1afc20287b299d3) (w 0x334e03f8cd299d7 0x260266fc7cb19bd 0x26062c2835b06ca 0x33b63c585750ef9)) (q (w 0x122677ccc90ef9 0x1a6c119898103ce 0xd6c1b283670f12 0x6245a68cef0b0a) (w 0x1de45a48cd90dba 0x1262278cdd0df6 0x1a4a66cc5750f61 0x5e60bc86b102fe))) (q (q (w 0x284266ec5750f15 0x233466e89b9132a 0x115c41f863d0a9a 0x1e344c08b9d0ef6) (w 0x9ec0ee81d703ca 0x1df4225877904de 0x11243bd86bb07f2 0x243a4c0cb4d0092)) (q (w 0x1e1c5e18ca916aa 0x29c43be84490aee 0x1244c0877d19ba 0x260625887848093) (w 0x2bba4cac06d0285 0xd944134cdd80fe 0x113c229845519d6 0x1e8c03886a299df)))) (q (q (q (w 0x33ce36b88f899e3 0x173456c84cd082d 0x944dc4cf597ce 0x2cee03f8b3a99ef) (w 0x66a67cc2bb1959 0x129267dc1030216 0xd9c5b94cfd8916 0x245d94cff8c7a)) (q (w 0x277c3704bb3801a 0x340643983650f46 0x340e37589df0f99 0x200c3ea8cd30de5) (w 0x2adc1f84cd38f66 0x15442594ab787d6 0x19be112866e8967 0x81a682c1e1094d))) (q (q (w 0xfe43e048899112 0x4240ab4d078d9e 0x1c43d94b7f96fe 0x2fac3564d098d5e) (w 0x283e1928a0e97d7 0x2b424c2c2011309 0x94c3834ad18a1a 0x2b9e2258ae68e0f)) (q (w 0x30621c8c5070721 0x145c62a4c198a1e 0x2046261881098ab 0x26a2327c2a90c9d) (w 0x143451349a98a2e 0x162e287858a944f 0x2e2a5eac47f17a9 0x11245bf4b8b8b0a)))))) (q (q (q (q (q (w 0x248e5ba892296ff 0x30aa38ac2450e29 0x12141904c2b8546 0x12160b58c568643) (w 0x29b2600c16b1801 0x5c402f415f82be 0x29b628b8ae680bf 0x2efa43ec44510f9)) (q (w 0x15544f44ae78a22 0x277e0b189de93d3 0x2e3a5dfc1631991 0x3fc0cb4b8f8546) (w 0x2e543ea4c57820a 0x2e644764cc98fa2 0x54c0ab8051053a 0x12bc299429d8212))) (q (q (w 0x2f465e8870a9a17 0x343640285750fa9 0x2684277850f0629 0x344608289569a1f) (w 0xf4c3a682b50f99 0x19942ba8cde8e9b 0x345662487909a27 0x345e3df83fd0d99)) (q (w 0x346624782ab1435 0x20ce5ca88331085 0x346e0d9851111e1 0x34763de83fd0d95) (w 0x157268fc51109dd 0x20ac057855f0236 0x2cdc33886690b5e 0x25fa08dc4b106d2)))) (q (q (q (w 0x2aec15645af9026 0x291653b8a4492ff 0x1acc34a811b0dfd 0x2f2c38787130e16) (w 0x8fc5e6411b963e 0x2196042886494ef 0xeb44e282431571 0x2aee13c8a609573)) (q (w 0x196c38f866d0d6a 0x2f2e0c480be8cb7 0x158a5e6c17f0d35 0x181c41588711302) (w 0x260622b86470c7e 0x26e2690c1810d69 0x26b24d5c2411356 0x349611f8d238206))) (q (q (w 0x243c693c47b1841 0x20e621888389a53 0x29d2695c08f0315 0x14463481b316ca) (w 0x31a612081ef0516 0x1dec3c588390ef9 0x34a61208d289a5b 0x42438f86dd1a5a)) (q (w 0x34b60728b5501fe 0x34be3c385770ef9 0x101436e89df0ef9 0x34b437d80e50d76) (w 0x33b2696c6bb080a 0x1aec5ce8d2d1356 0x2d5466086fa9a5b 0x19bc13c86909983))))) (q (q (q (q (w 0x2602337c4b114c2 0x19bc365884f04f2 0x1b4441c86c28cdf 0x2c694484f8d82) (w 0x9e442786b09a53 0x20e43e6484f94c2 0x213c3fb87bd0dd6 0x20e607281091a52)) (q (w 0x20e40ac80830cdd 0x1ac241ccd2d010e 0x1acc427c6c313be 0x39453082791a63) (w 0x340e681870a9a67 0x336a699c0e51a66 0x34de5308d3584f2 0x1eac2b989770fe5))) (q (q (w 0x9e44c0835b06ca 0x11f469b86cb0fee 0x21c41c8d331356 0x340437f45739a5a) (w 0x62405e80631406 0xd6c22780e501fe 0xa040f180be9073 0x56413281891806)) (q (w 0x69c1ad83651072 0x20dc44c820508ae 0x251c2fe860500ce 0x7ac33782911392) (w 0x8fc69287350516 0x88c22785730cb6 0x340a05fc0871a5a 0x15ce698827914c2)))) (q (q (q (w 0x29843e685750fed 0x3944d58cdb04f2 0x19be04381330ae6 0x9e45308ce70e15) (w 0x4c44d5857319b6 0x19bc32d8d25019e 0x2fe6968087017e 0x2dac66d890f19c1)) (q (w 0x205c4a14573880a 0x15cc091813f0cdf 0x88c07281090d66 0x15ce22783ab080a) (w 0x5640a980830315 0x26ac2028cda9073 0xeac69286b50ae6 0x21c22780bf080a))) (q (q (w 0x60435840bf9a5a 0x34b405f857382f6 0xa2c0f58946817f 0x1ec42ba87a29287) (w 0x260664687ee92ef 0x19e2501c1330da9 0x21cc3284c8d8262 0x215e42b829099c3)) (q (w 0x2fc3c48ce10d9d 0x324e13c8c92817f 0x26d45e6cbcd0d75 0x5d435d4ce782b6) (w 0x6cc246800c9a03 0x7bc2888bc909de 0xa2c120847d195a 0xd62681c0bf03de)))))))))) (q (q (q (q (w 0xea42a443598a2e 0x32b423e8bc69a5b 0x15c02c813318d2 0x2f1c4f98c6a9a63) (w 0x34c4244848f0f96 0x340c02bc05700b2 0x8fc1454c6b817e 0x65c1454d0383e2)) (q (w 0x6841404d318332 0x6cc5ef4c85990a 0x27cc069848f0d2e 0x11ec6568d3393c6) (w 0x34de11f8d030516 0x6cc5ef8d331301 0x340c34b828b08f6 0x34c24c0c103047e))) (q (q (w 0x34c663580bf1a6e 0x992661ccc30ef9 0x123400781b316c2 0x32b428881f109de) (w 0x11fc2c3426588fa 0x33c06a826513c6 0x34c4642826581ae 0x1c7a05fc0bf18d6)) (q (w 0x276c3694c6b9a42 0x15d469488049a43 0x14444324d298faa 0x88c1d58c7c9a63) (w 0x332c681875b0de6 0x34a433f844f0faa 0x31f605f878d1006 0x332c2ba890f1009)))) (q (q (q (w 0x26046924d298faa 0x2fc63e8d290cfe 0x4c4099867e9303 0x348669087c498fb) (w 0x1f544c08c7d0e26 0xaec6694d37817e 0x15e66580570eb6 0x15c33f82651a49)) (q (w 0x260463e87131a6e 0x5ec3794057817e 0x15e05f878d00ae 0xec415183bf16f5) (w 0x9966928c84817f 0x1d6e0a98d2b02b1 0xab205fc0bf1315 0x194466d4981942a))) (q (q (w 0x2dee5258786942b 0x1bb421886510d99 0x15dc02b8b7b1496 0x153469a89ea98fb) (w 0xfdc50a842b12d6 0x7c40fa82650f6a 0x1df423e8cad12c6 0x1b0c5b5871684cb)) (w 0x161c5c189f30a9a 0x15c63e877d04ca 0x4cb 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302197383),(6,15302197387),(7,15302197395),(8,1053922586415644778),(10,17678366104435189346673272208154565777410110947572537050144782),(11,8966176081197418266670),(15,8597119583838905966732),(16,126455515504777),(27,15704768542),(30,1071952929991499918),(36,1004403328727646255),(38,6494024117452704669832),(43,74962256289212361784475745),(47,386577386038278509654456906192164514570246),(48,85837127803393394184757267),(67,1425454),(82,927837191354318991),(83,117659959279767),(94,72543223806126719480479884),(95,599232500440074650135412490374),(101,34456821063449881121734662),(121,9187573055373639614641),(136,1085485721589465289),(138,8966090515553747280019),(139,175934276116512),(141,41210936217151952041724555478482288670),(149,136905506963639),(150,122407096840658888262115334),(156,123615100178952994481725446),(175,34156102417216046910119953),(188,9664471073),(201,194621209395299),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,122105197422654854925770786),(208,92918531571846),(210,16242262243),(215,8523395679932774604935),(216,10847144912192706764806),(227,819750800968704134),(228,1035927981531660455),(229,1094498417932353582),(230,1035927981128999046),(231,1035927981531652230),(239,279794095952431733781381193750),(246,1342130966025822218),(251,128654538793098),(255,8191327264457543041159),(257,130845172359183),(283,8191327264458147258515),(286,1378164161628233746),(291,133053122240658),(295,134156593627341),(306,614087780911355058661760966688),(334,8191322743814277562527),(335,24181431311140196295327758),(338,136904567423190),(344,2028466291749552967052931537059858),(345,1657439569421598768),(349,15772401871),(350,886463599420017561080559157320),(351,12027736546106405347334),(352,12027736550504451858438),(355,7674777890850203615367),(358,1094503917570736158),(370,891425031574052344718489354278),(375,74962293209714411527602344),(383,601709892008019875145216278732),(386,827009236169709322316370542671),(389,12175328519691929477130),(391,8892357587952868188320),(400,32947139713123221101887532),(403,1071985919098724522),(424,936862535504150670),(425,1085495067505451184),(428,8191286724913870004366),(430,1115169303443433507736411460740919381498912774),(432,12987052816778924777545),(433,1117024664621293736),(438,13577312604388730871887),(441,2028478670243140771177216585777168),(444,1026937277300465809),(447,3547423),(456,1085494517279621265),(460,4868367632043137972941084997845134),(463,156546505898354161178027518096747805097990),(465,1349335297463611990350640413746811213680492578),(467,12470512453668838203410),(469,136354475982937),(476,1121521666105204940),(487,1071953480082833547),(493,14564352151),(539,123314123386407213708361757),(558,71939646596776410427867342),(562,2398328948755641090070),(571,71939498950755776856178823),(573,15705358563),(574,16242229475),(575,16040878255),(576,526949196901974034),(578,292759816382890001),(579,206716307021912),(586,9187505493132355174560),(588,108202698242195238399959087),(601,9187573055373639614631),(604,1896143544348737592),(605,1121528814205984976),(606,8892380107599735521449),(615,1117024664621465768),(616,70428415436174596618125454),(617,1117020816129196200),(618,1117024664621220008),(624,10551929453568162258970),(627,1080981022584717456),(636,3579082724901046706193),(641,131957302051020),(659,1099010815867715793),(660,15772401839),(667,222109200965650),(679,1675403390463148084),(684,74962330098709956113629384),(697,6510092321),(700,224308023345242),(701,136905372188702),(708,14351864145614343323654),(709,71032878404550149320851595),(710,14499438098204019736582),(711,14647012050793696149510),(712,14315123789751604543522),(713,282280554021248159845097685010),(714,14942159955973048975366),(715,15089733908562725388294),(716,132506923507913),(717,3449143),(718,3023169),(719,225319595993939682890541670414),(720,3547439),(721,19647110815766254339751950),(723,3285257),(724,1058468521804365982),(726,3481873),(727,1860078462305099874),(728,10293733599277256081474),(729,3449113),(730,3547417),(731,3416349),(732,3547421),(733,11437373169657520209951),(737,14362673238),(738,1099008066753142984),(739,217710953578586),(740,14315123807345938333762),(741,3187043),(742,136905506881720),(743,3186983),(746,34155991763780352463994912),(747,3186987),(748,3219755),(751,32039854976035747168346122),(752,10551974489564368805902),(754,3481903),(756,34155991687194967395319822),(759,3055923),(760,2892087),(761,16624574905800796888285198),(764,3547447),(765,80273610948675),(771,3547457),(772,3187015),(773,9187550532427432263849),(774,1062978716488294539),(775,1085492868750647441),(776,15052993570294320398402),(777,3252579),(779,3318087),(781,1085491220020134095),(783,614091105974102072920221810888),(784,3514703),(786,9187573053174213935308),(787,3252563),(789,1585381974309797920),(790,1058472916629209118),(792,97867944616083),(794,3383643),(795,3416411),(796,4665518776601335753301451452547272),(797,14942313105852063088706),(801,1040450275608510671),(802,133605831098539),(804,3252585),(805,711649014735487006),(807,8892389116998885998797),(808,544988887400325145),(809,8966180598543021744334),(810,31435871654542306642878486),(813,4868347801425356497520979045900320),(814,8523395679932774531207),(816,2398328948755641057294),(817,1094468178275287174),(818,16241721458),(821,136905507045596),(822,1080944184179867760),(823,157784281055264),(825,12618036865563303231567),(827,16711983320),(828,80273610948636),(830,8781713157805590560972),(831,1116972981198831736),(834,34156139369260888915304480),(835,134156190974157),(836,1035941177416278159),(837,122408203798455938494070850),(838,911191878703055561616668893287),(839,824256598411174023),(843,100616455241875),(858,80273610948632),(875,15302287528),(876,125908511481958),(890,8892402621749313249456),(891,9187505488733570433170),(899,86867257516055),(900,968374535870070918),(906,1099011915446075539),(909,12215189558),(911,80273610948672),(912,69520060747405050101547142),(914,927821796849270862),(916,15973753047),(918,80273610948698),(919,1008886590141939808),(920,1035943925054292115),(922,1053940181017772170),(924,1121528814138753193),(926,238048629882912),(927,4169450593402942259232),(928,71939757056536978118852654),(934,103371643597287042329468950),(935,75264598474123358255087816),(936,8966153548904489427118),(937,8191286701821508403345),(938,8892389116999087431892),(941,8265141240357094375574),(982,7674773372950952099918),(1003,15033761888),(1027,1639370194860736556),(1028,95667176218673),(1029,12322934001327489499206),(1030,589328980125800619537413562570),(1031,71939720343209862184943754),(1032,9187519004481060266153),(1033,3383655),(1034,2941249),(1035,3383583),(1036,2629919),(1037,1445673074652561430),(1038,26599578080260235488075790),(1039,9150621011627119288416),(1040,1117019166458298457),(1041,8486047271590759768153),(1042,2810177),(1043,1117024664016519257),(1044,1292568830941724704),(1045,3449209),(1046,1445722007819452472),(1047,1445722008624889912),(1048,36574286156377732283760672),(1049,36574286196933771584536624),(1050,1094503917638443206),(1051,3383599),(1052,8265141231560665776267),(1053,36574286124867380446691360),(1054,299615645461932312132019552281),(1055,36574286124865180886564896),(1056,12986944725439260139551),(1057,13872496542763753201752),(1058,1292586425275514912),(1059,3088695),(1060,15034196169),(1061,36573843430029008950460454),(1062,1026942225639629000),(1063,436897544447131670),(1064,3481959),(1065,824256599686439062),(1066,100617260703894),(1067,2398292928205697630240),(1068,10551785325185745502233),(1069,614090803816416130059610947782),(1070,8781623074816718921863),(1071,62480206769723252257225476491819876377),(1072,589328375662890811123247399054),(1073,3023183),(1074,8781708621766947119243),(1075,129204361674894),(1076,11142297321521979711530),(1077,12618009843415447429145),(1078,8966203116540420317386),(1079,9187478466036227449016),(1080,11806425149669892284448),(1081,131948912320605),(1082,14206428078128464511811598),(1083,123155906691105),(1084,133602676392070),(1085,932354531118497878),(1086,1013406134097330321),(1087,968374535870169230),(1088,11437526296992653131814),(1089,999917328803635350),(1090,9187577559523492823249),(1091,15503966383),(1092,14508844018487257410519054),(1093,226503757856800),(1094,132506923630800),(1095,136905506832562),(1096,8855491124152126521518),(1097,2398292919958622093326),(1098,1085491219751624864),(1099,1121530463808848073),(1100,3514721),(1101,2892097),(1102,3579082725450198679581),(1103,3481935),(1104,8892344075504450085024),(1105,255041945181199821217651351566),(1106,1292586425543950368),(1107,1026944424595808416),(1108,1040449725382910154),(1109,125359426871496),(1110,716150961873731630),(1111,5866722219609308217422),(1112,1445681871819423758),(1113,131396874534958),(1114,1026944424327389391),(1115,3383607),(1116,36574286156372784414244886),(1117,1445722008624758840),(1118,11843201539279130247199),(1119,19647073926779507122053142),(1120,1292563332980850710),(1121,1292563883072208918),(1122,1876188),(1123,3449175),(1124,2810143),(1125,26599578080260235488083990),(1126,3383639),(1127,3088727),(1128,26296202859679909463449626),(1129,282270278151781429998077952006),(1130,1400667868462891030),(1131,1117010367546572857),(1132,2892119),(1133,3514655),(1134,15772475614),(1135,1117015865104793657),(1136,999912927468445835),(1137,133606032556210),(1138,16309330098),(1139,97866870808715),(1140,194068164771872),(1141,716152614697943104),(1142,824241204979908742),(1143,87421577379930),(1144,1071985915743035558),(1145,129758144315567),(1146,932341340804694166),(1147,14899863727),(1148,136905506963634),(1149,1094504467595583658),(1150,2398292928205429145614),(1151,15503990991),(1152,3383631),(1153,34155733468823776722681870),(1154,72846193360510996046348500),(1155,136905507012824),(1156,2744607),(1157,1085490119501545617),(1158,1085494517078286505),(1159,1094503914349478027),(1160,1044962120432017583),(1161,13208413754460270542886),(1162,19647110820264355939139598),(1163,68917073752784360993030304),(1164,123151745015835),(1165,16309330130),(1166,1071953480082661515),(1167,14508844000472858901004302),(1168,69520872336584250657857686),(1169,74962293218737005958398120),(1170,16711983288),(1171,1085498366644265136),(1172,3481969),(1173,1089971176791556242),(1174,8523395675534191083655),(1175,11806208971939372072977),(1176,589330189051575192122328989834),(1177,101716705263760),(1178,1035877396009836583),(1179,1035927975893524519),(1180,2028448957264014187361744988487686),(1181,1121529913650462902),(1182,117570471175457090184601610),(1183,716157562500366352),(1184,13872496542762679066649),(1185,53802880862786068028850190),(1186,963817603619823671),(1187,2398292928205697581070),(1188,123159866687693),(1189,4464580488031405129753),(1190,16643465271),(1191,15973605535),(1192,1085492868750647503),(1193,13872496542762075086873),(1194,13208332681418425950255),(1195,932333094467453063),(1196,11437765008663691845682),(1197,1071985919098216587),(1198,299601136617913825975664427040),(1199,96718529974000387191210001),(1200,13872496541113814548536),(1201,132506923581610),(1202,1932097572362125344),(1203,1071985915743035534),(1204,299615645646426766220542205984),(1205,134156593750236),(1206,963836846482595895),(1207,711635265403674654),(1208,1008906378532102201),(1209,19647110851799448935407638),(1210,2398328961401299927062),(1211,16242032718),(1212,8264852992934283698191),(1213,932341341543014542),(1214,108208048306936699987705926),(1215,571997215112890985324635373772),(1216,614091106047866530116337795272),(1217,1080959577744744497),(1218,131951059410991),(1219,7600878300365559554063),(1220,10551893420373096783894),(1221,69521425950599287017750662),(1222,1013428127551529110),(1223,3449191),(1224,1040449725315760270),(1225,999917328870465671),(1226,10551749296938616537105),(1227,8929309628392195866825),(1228,614091106047893552814687387848),(1229,1026944424662982860),(1230,1013397337668722827),(1231,1121521666642092236),(1232,1090000867967975594),(1233,10551929453568162258958),(1234,13872496542762007986201),(1235,75264635363109006095352008),(1236,8634008580482332352650),(1237,8966153548354129412230),(1238,8486326530506415587462),(1239,1076448282543308939),(1240,1896081970556502072),(1241,1085492869623087313),(1242,8191075032088930558091),(1243,8539496118570289373311757392994342),(1244,133602945056918),(1245,133602945089690),(1246,15839469781),(1247,71939757236698559762514059),(1248,1035858154019414040),(1249,10603995169),(1250,8966117537701804040339),(1251,954875282531164297),(1252,3579082729848245190688),(1253,614091710584585833374241325254),(1254,86441553801710807428620317),(1255,13208413754460270772294),(1256,12986944727638752886809),(1257,1121530462063894697),(1258,136905573990569),(1259,2028466290842674116885172300431366),(1260,8154384215269987958920),(1261,3579078225696647274521),(1262,29319808829440772280672285),(1263,3579078226246335963158),(1264,8670969628123868012742),(1265,133605831098551),(1266,29319661219450040407744537),(1267,16926990841650492131688462),(1268,8966198612391372693708),(1269,4464634531777360625696),(1270,8966117537701803770003),(1271,29319698144468883111936022),(1272,29319698112917294823981070),(1273,134156727894199),(1274,1071985919098699915),(1275,133606502310101),(1276,117659958239255),(1277,7896161342680993431751),(1278,12987052816778589241376),(1279,29319698112943136233275424),(1280,8191178615430451511443),(1281,85221479530524),(1282,8781690634858376126599),(1283,136354476007629),(1284,8892389113150393884832),(1285,12987052816778052313120),(1286,1085496716705530001),(1287,128657693171867),(1288,134156727763127),(1289,12987052816778924392473),(1291,133605831123122),(1292,8781695141206782566535),(1293,1099011914909532372),(1294,3514711),(1295,1085496718115152076),(1296,10551893412126692425745),(1297,1121520017039089872),(1298,73451025250237979114758278),(1299,73450914556265487358607560),(1300,238048629948448),(1301,194068164837408),(1302,999886538786586657),(1303,67103352950441142543171730),(1304,8781704139609944432790),(1305,8966185097194175643860),(1306,1950088878576943126),(1307,69521425955105635693084872),(1308,999917328870719577),(1309,1121523865061089449),(1310,111225344855148633803726895),(1311,1067482319605629128),(1312,15503966415),(1313,133602072543379),(1314,8486331036855090684078),(1315,15973671119),(1316,71939646596776410226475208),(1317,16175161566),(1318,12987016787981637378080),(1319,1067476821644869837),(1320,96718234826095207838384153),(1321,289712427268365160154757873716),(1322,71939720343210412343918790),(1323,1040450275608486035),(1324,1022417731398590602),(1325,15680241428789941633041),(1326,1040445877024710791),(1327,128654538793103),(1328,299615645461891771489036132384),(1329,4888650045273050160963861810184224),(1330,16175128798),(1331,11678318638),(1332,134156727500883),(1333,9150679562275264020630),(1334,936862535235526815),(1335,10551947485558790660121),(1336,1094475876803010707),(1337,614090803816416130059611087046),(1338,133603012305062),(1339,118209849516179),(1340,26599578134303431016529945),(1341,1094503917571219657),(1342,157784281120800),(1343,1085489570551292105),(1344,16926990841650492131713038),(1345,911191879182738430190909456473),(1346,8781442908838840983698),(1347,8892402629447102611660),(1348,188570606698528),(1349,8191075032088662122631),(1350,15772426447),(1351,1099010266179010764),(1352,34155991687204313848217632),(1353,999917328870269063),(1354,75264044999740254194360480),(1355,75264524673631866286899405),(1356,1071953480082636839),(1357,931005871208383140415272714336),(1358,116009685147786),(1359,1117025764334338265),(1360,1441205211435040793),(1361,1085494518957662409),(1362,8302034753246813479057),(1363,1085498367919333575),(1364,1085498367919333552),(1365,8375614539217297850503),(1366,819708464737247286),(1367,7933036814230610911367),(1368,8302034753246746378385),(1369,133605831139541),(1370,62871706699349633019265160),(1371,74961665957369359715942550),(1372,74962366942655208425447571),(1373,299615645461891771488432029721),(1374,1445708812874612768),(1375,15704965174),(1376,1504313881341321230),(1377,819721659145199670),(1378,1071983720075436198),(1379,26296534905579585849786399),(1380,1116992769119412278),(1381,136351656190009),(1382,129204563075226),(1383,8892402629995650425001),(1384,1094503917571096746),(1385,129204562903179),(1386,1445681871819456526),(1387,1441187618107940893),(1388,133605831155925),(1389,8781442908838773792903),(1390,1040428282691272873),(1391,1094503917571219669),(1392,119311374639250),(1393,69520872399639044158505094),(1394,8781695141208057569449),(1395,1058442130840756359),(1396,8670987650768647307402),(1397,132506923630768),(1398,117659959222411),(1399,10551947455322220896270),(1400,1040455773166624934),(1401,968374537145409671),(1402,455617245211560238652647006222),(1403,8191327264457341853834),(1404,4827785482278861670450123736801302),(1405,596758131592601412965684822160),(1406,824252201505603735),(1407,98416425255046),(1408,1896081971361939512),(1409,16175055023),(1410,1040432681274695830),(1411,71939498770590350747713670),(1412,968361341193633882),(1413,71939609680754869359984774),(1414,53332354277409),(1415,1008859097451470877),(1416,589329282504820461436558229638),(1417,118208238706835),(1418,1040450824827379878),(1419,968361341193633816),(1420,114912791191690),(1421,8523422700980582056135),(1422,134156727894171),(1423,927828394320977935),(1424,279794095952418218034696757270),(1425,1049460773398061206),(1426,1445686270402904102),(1427,91277699765998297211592721),(1428,136905573990582),(1429,8523413698176957669511),(1430,8486511180284925698087),(1431,1860017436120891414),(1432,8781708650907428307148),(1433,1035947225669755014),(1434,8892402629997260775591),(1435,13577312602188029493265),(1436,279794095989311702333623812110),(1437,255042247670909137507758366745),(1438,1058468521804365962),(1439,160949132097932079029763121166),(1440,1121530463204548777),(1441,26296202859679909463449614),(1442,12322934001327489499150),(1443,130857656164558),(1444,927828388952268815),(1445,11275583518),(1446,1376320),(1447,96218744422464),(1448,788217355763310656),(1449,1085464278964977830),(1450,87421577379904),(1451,69823103782471361639809159),(1452,601710798849972047855851192454),(1453,8966189605742276296870),(1454,1035945567341568064),(1455,8966189605742343676070),(1456,1071958427885191337),(1457,121510397894802),(1458,833262149740863630),(1459,1080977169931051089),(1460,1099011915781652655),(1461,136345952141401),(1462,72846562326920966499369136),(1463,36574175471427282584936465),(1464,1085494518353567920),(1465,1860030631871332366),(1466,132507124932784),(1467,827014676003959742973000204302),(1468,601708380518645410685210747014),(1469,132506050183232),(1470,1058470171071864970),(1471,7932924198398517723281),(1472,1058473471284658342),(1473,16175194339),(1474,1071985919098699951),(1475,1071985916347015337),(1476,1026944424327389329),(1477,8228076619823022727334),(1478,711635268088307742),(1479,1008923428546789520),(1480,12987016787981905813536),(1481,1013431425616298014),(1482,13577348635934797389872),(1483,111225640025577860217970735),(1484,101167351849095),(1485,16241639454),(1486,53330609184793),(1487,8892393620597372297385),(1488,74962256325246109491724454),(1489,9003105614086855344295),(1490,8265069165717538734161),(1491,9150675058121249792105),(1492,16644374648),(1493,86871821705354),(1494,16107503728),(1495,711635267551420446),(1496,1859752),(1497,15302197415),(1498,125355601223814),(1499,8929151952371149840465),(1500,1117010367546597430),(1501,13872496542763753201720),(1502,15101190319),(1503,3579078221848289452046),(1504,1090000867967713355),(1505,133603012305031),(1506,1026921882392518791),(1507,1058470170803429546),(1508,1058470168991416459),(1509,67707520536674302524768392),(1510,79171347284001),(1511,1040456870597681302),(1512,8486430102296889712670),(1513,1094501713648107550),(1514,124806986326186),(1515,136904432885943),(1516,2398328957552807952398),(1517,1376280),(1518,15704850538),(1519,15302221992),(1520,122609975640142),(1521,13825802318),(1522,8486430115490425069607),(1523,136905507012792),(1524,1008919573410086987),(1525,8929151952371149299727),(1526,8485749997727039873047),(1527,255032272593907155633241767950),(1528,9150620988537844391975),(1529,12322780866295170981919),(1530,11437373169657520111647),(1531,8781447412438468468878),(1532,1441214007527989280),(1533,1441187618577702937),(1534,8265069139324829949967),(1535,23878056036510077672480790),(1536,2398328957001978265617),(1537,131953811923118),(1538,131406874632330),(1539,1441218407722131481),(1540,73451024998008910177943697),(1541,91284894117780385517895718),(1542,8486466160789045043374),(1543,963867638781583446),(1544,747804643539490373091471999016),(1545,963870386419318807),(1546,7895751452435088588865),(1547,1085485169820164182),(1548,1085496716705767594),(1549,1013428677307007121),(1550,13577312602188029632529),(1551,963817603619627037),(1552,1094498968627724434),(1553,1058471271724286111),(1554,1085496718316142761),(1555,1693488165703065656),(1556,1292586423731814425),(1557,75264524673636264870224048),(1558,1099011914640801967),(1559,299615645461932311582263738393),(1560,1004420375318806606),(1561,1085497817626738888),(1562,9187582063122516156623),(1563,1121529913650503862),(1564,1360184397399375886),(1565,122406174417886809864421391),(1566,132506923434160),(1567,8412728729588001734816),(1568,1089998668676251814),(1569,1292559484488859662),(1570,125356607864982),(1571,1121524412534620214),(1572,188022327369750),(1573,648567827518971919),(1574,932341341543014539),(1575,19646815667855576958943249),(1576,108202661326189092844003375),(1577,9187573052623585460403),(1578,932341341542989959),(1579,824252750724522122),(1580,9187550532425552830630),(1581,1589801458478759958),(1582,53332287348800),(1583,3210026233041166532633),(1584,279800745413397015364444094489),(1585,86441406191725022686732313),(1586,8781474434036165386382),(1587,1121529913046384852),(1588,8966144541154941845643),(1589,657601420891791393),(1590,133055873933342),(1591,1445717610041507888),(1592,1085492866535792785),(1593,35365286378642323902906374),(1594,128657893621851),(1595,16241721451),(1596,1085496718115201192),(1597,15705161806),(1599,2914878323463230324753),(1600,9150404794861318774800),(1601,133057014005867),(1602,1116993322700849286),(1603,125356675096744),(1604,927820692370874383),(1605,1876192),(1606,716157562165182492),(1607,131957099749488),(1608,131948911779867),(1609,106692168201999357554458649),(1610,279803768724178326555694850080),(1611,16108044400),(1612,15302197406),(1613,1916995),(1614,15975290212992829071374),(1615,100616455241785),(1616,6491118844266153468700924303376398),(1617,963870381855465495),(1618,1094501715393568937),(1619,8966081488009433268358),(1620,8966081491310451245194),(1621,1089933788496765019),(1622,1982698),(1623,10604470407),(1624,16242098262),(1625,122609438769182),(1626,122601586933790),(1627,34155733486838174628315168),(1628,9150512902143969075257),(1629,1116992774420832313),(1630,927794854787293217),(1631,1396214294466838550),(1632,698131616031572001),(1633,6510321728),(1634,128108406907051),(1635,1094500068944953512),(1636,111230326070529735120338992),(1637,16644915320),(1638,15705358438),(1639,133605965349032),(1640,8855364976073895190575),(1642,43524908534782514398625806),(1643,131948912320545),(1644,133054732132430),(1645,1982488),(1646,86441553765677612363145245),(1647,1376346),(1648,8854982152514657853465),(1649,1916952),(1650,15705227350),(1651,67101249746858124016877601),(1652,8855473044873370263623),(1653,1117005963795832910),(1654,1982528),(1655,106394622792125094088638496),(1656,927820694115704847),(1657,1121529913180700840),(1658,75264598406567164418392233),(1659,1094475325906215047),(1660,16242163919),(1661,1022435325195247754),(1662,1071983720276967622),(1663,13023838208638473871374),(1664,53330609184797),(1665,1058446529491320979),(1666,8781690634856362746022),(1667,1080981565830078553),(1668,9150512881256066572303),(1669,1085497266528452713),(1670,16644980856),(1671,73148720008358026915692682),(1672,932345738918355079),(1673,1982632),(1674,188030850195478),(1675,1053959968669909081),(1676,133606032556246),(1677,1058446529558601897),(1678,1035945570160394329),(1679,1062978719843737770),(1680,74961296563055844225450015),(1681,69521167552049472674619526),(1682,8486470648443270488198),(1683,8966171588593846730898),(1684,1116993323237728376),(1686,1099011914171326642),(1687,1916992),(1688,1058442681200550027),(1689,8966135533955687211155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538904,get4 s2538904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de238bc1990e69 0x35c2a54a1596ba 0xd1c18a4c7d81aa 0x60c0c08690868f) (w 0x56c67389b519a7 0x270c0ad8a0118d6 0x5ec64649b584ca 0x26d44e18cc10266)) (q (w 0x34a433f426584ca 0x99468649b584ca 0x90c3908a709403 0x2c0c4da80ff1402) (w 0xe941cf40ff80ae 0x1f540b78d20873f 0x26d450082431a46 0x99407f87130f1a))) (q (q (w 0x1aca07fc0571606 0x1afa1d2c70f1576 0x7745ef472182ce 0xfba4dac215042e) (w 0x13fc2e24a01805e 0x133451d4c6b8542 0x33062aa8d2c991b 0x14aa673c05506ad)) (q (w 0x22c2686c48b091a 0x29ca690c8710446 0x25c4df4a7399fa 0x2bdc0cd8af0937f) (w 0x239a52bc2cf14ae 0x239e38482410266 0x84267ec22b1521 0x10342ac4d238432)))) (q (q (q (w 0x1c1e3838c129a53 0xdd61ba89e91169 0x2174454831114ad 0x1fc415648a98a1e) (w 0x22aa52bc40f081a 0x6b44404c138586 0x34b60bb86909a57 0x1b22545c1071515)) (q (w 0xff435f4d3582e6 0x5cc0be86929a6f 0x1dc469587f49a73 0x27b608089ec9a57) (w 0x562696cd2d0d61 0x34ac3ab4aed95da 0x34ee03889428eaf 0x24960d1827d1249))) (q (q (w 0x2b8a69ec99b114d 0xbc41f44d3f83de 0x350e3f582ac9a83 0x34b26a2c1331339) (w 0x25343ae4d2d9a72 0x1e145f7875c9a8f 0xfba5f7c6fb1692 0x1a4a6a4c029004a)) (q (w 0x1df2349c16b02c2 0x1df26a5c703122a 0x1bb26a6c70302de 0x1b926a7c6cd02e6) (w 0x1bea6a8c70302c2 0x57636e86bb02ba 0x1df26a9c1670d61 0x41c57f4b0d961a))))) (q (q (q (q (w 0x355613c86be95ff 0x206e5fd80ed1035 0x1f1a598c4891661 0x33fc22a4bfb961a) (w 0x1a9267fc36700e2 0x334e66986c502fa 0x22e0458243032d 0x90e1b388a51441)) (q (w 0x1bd21b3c23319bd 0xcbc30f46f58656 0x132451d48a58656 0x25fe48d897e9aaf) (w 0x1bfc35f816919dd 0xae44eb4d598f4a 0x269e33b89a68573 0x354a0d7c449035d))) (q (q (w 0x9bc55049d782c2 0x1e8c1b287d09aa7 0x1bfc0b5869e9ab7 0x5843824d5d8ef2) (w 0x357e4e1877f0dce 0x12926b0c8c3027d 0x1224245891b07c2 0x2acc21f491b8b0a)) (q (w 0x358e3298479065e 0x1c3a6b2c5051301 0x7fa6b3c6ff06ca 0x2dac22941ff8216) (w 0x35ae111828c9ad3 0x11ec2a3825f1651 0x173445584c11646 0x13062a885690cee)))) (q (q (q (w 0x1dfc3ee8ba51521 0x334c5e6877e9647 0x1f6c2bb87c6979b 0xfbc0158b0a9adb) (w 0x143423c82c9158a 0x35c64e7870a9adf 0x1b0a6b9c7130e1e 0x3b46b04d7581da)) (q (w 0x35e620688aa9aef 0x229265eccbd0ef1 0x1f9a6bdc8491ac6 0x2b2c1494d7d8aee) (w 0x36061b28cd69aff 0x32f62298451197a 0x5dc35a8d450d21 0x267469c4d4582e6))) (q (q (w 0x351435886791406 0x5cc36a46798276 0x2246964a038d66 0x110433c810702ae) (w 0x275c50146799626 0x266c31c415d82ba 0x14145a38441114a 0x26e450089aa8c73)) (q (w 0x28061b48a9093af 0x1c4c3ba812910b1 0x1bfa42cc6d30de6 0x17f2501c6e115de) (w 0x23b25b9c07116e6 0x23f2473c10911ce 0x6b434c48ed835a 0xc1c67f4d838d4e)))))) (q (q (q (q (q (w 0x8de11b8a2e99ff 0x29926c2c4411605 0x33fc34d4d878892 0x1cd267fc7790f0e) (w 0x42c4dc4d8990f2 0x24242f04d8b838a 0x363e5658bd89b1b 0x28440dd83e31371)) (q (w 0x1dfc4b88b229b23 0x14540db8c5892e3 0xb540e184ac9647 0x2af45284c598a2a) (w 0x1ebc3b086bf0302 0x175255ec7a50ef2 0x23a467f4d938446 0x3b44c44cff88aa))) (q (q (w 0x1dc438786cf1b2b 0xcbc19288f29b2f 0x366e5158b909b33 0x35fa6cec0ed0d9d) (w 0x9cc4db4d9f8bfa 0xf041e28a36936f 0x368e58f82069b43 0x28426d2c41b13ad)) (q (w 0x1dc26d3c3c10796 0x88c6d4c7f5035a 0x6041388c949b57 0xf2e1e58b289b5b) (w 0x35ba6d7c1611035 0x109c1214d6f94f6 0x299227cc4f902da 0x35f43e54db18882)))) (q (q (q (w 0x36ce2bb87f29afb 0x257c6dac5770d51 0x15fc2a34db78c02 0x36dc2cd88810476) (w 0x36de23d8db3035a 0x36dc6dcc5770f0d 0x884458895e9b6f 0x33c43e686a3035a)) (q (w 0x6146658db70efa 0x4a46bb48b182b6 0x15dc376870d0d9a 0x36140438db3035a) (w 0x9cc22088a102b6 0x230e461898892bf 0x1c0c3e681ad1aea 0x3614043827312be))) (q (q (w 0x332c22088a102b6 0x21c63d88b11a5e 0x35e422088ab1142 0x2afc6c28db11afa) (w 0x1aa411d8d3a9163 0x4cc4ce822303be 0x1b3400887fb1a8a 0x250a4afc6ed0f0e)) (q (w 0x77c4ce823b19e2 0x1b0c4778d450446 0x1b943be87d11612 0x21c0d7895f0aee) (w 0xb241f780e5110e 0x2ce43fd495f8882 0x2ce43e84b098dda 0x1fc58485770dca))))) (q (q (q (q (w 0x257c697803704e6 0xfbc0728887010e 0xeb466584410592 0x35f44558d7912fe) (w 0x22c463d843b087a 0x1aa24afcabf0882 0xd6c1b48471030a 0xe3c0c2847092ff)) (q (w 0x25fc0b98cfc9673 0x1fec36686a90962 0x28024bfc6ed0fe6 0x1a8c25881770456) (w 0x15dc37287cd0fa2 0x2ce46658d2f12fe 0x35e44558441129a 0x36bc366497f9afa))) (q (q (w 0x15dc376870d0252 0x8ac48a4cfd9b72 0x13645ca4d3b80de 0xce44098929139e) (w 0x2a4448a85fd0c06 0xce625882731afe 0x50c2408b010b7d 0x180226cc0ed1502)) (q (w 0xa3c08e8b018b66 0x16942c8803501be 0x8a426c807b0b12 0x49c69d8339044e) (w 0x1b0c0768daf024a 0x584139872b0f92 0x1f343e887d50962 0x1b943e7877d0e06)))) (q (q (q (w 0x22c464d897f19fa 0x35f445582df18f6 0x277a06fcabf12be 0x1afc675811d81da) (w 0x1ec07b8596844f 0x2bbc09f861100ea 0x205c09483ff0806 0x1ccc3f2870d0fb6)) (q (w 0x86414985770bfa 0xcac19786f514c6 0xd7203ac2730632 0xd8422a80f901ee) (w 0x205c44c813f15de 0xa3c09485fd0c0a 0x1ccc3f2870d0fb6 0x1d421f83b30aee))) (q (q (w 0x10ac64d8d870a0e 0x15dc376407584e6 0x357c6dc8ccb00ea 0x1d663d80df1b0e) (w 0x1f1c30288991ad1 0x1f543be8273051e 0x10ac6c38d5f00ea 0x32543ed407581be)) (q (w 0x3de13985770ff6 0x10ac07b8887010d 0x5ec3ed40f78892 0x3de07b85770dda) (w 0x5ec64a88870e95 0x3dc37287d10f8e 0x11242158ccb04e6 0x1d406f8c7b1a5e))))))) (q (q (q (q (q (q (w 0x15dc6cd87fa81ef 0x36e4665827318ea 0x9cc6cd42299abe 0x1f543be87d10f8e) (w 0x31ec1148d5f0673 0x37c215807501ee 0x342c4db4075957e 0x3241ff893881ef)) (q (w 0x12d4229807d00ee 0x2264104888104b2 0x181441b88b7136e 0x6b414985fd0c02) (w 0x290c008407d84e6 0x297c0a480890106 0x1aa40f389d90182 0x864110853305de))) (q (q (w 0xcac18c842b00fa 0x1ccc0438331065e 0x1fcc3c387ff0fca 0x5ec3c342298aee) (w 0xd862bb835d8dda 0x1c5a114cc750452 0x297c04480831486 0x1a8c0f389d9127e)) (q (w 0x864110853305de 0x1f343e3817b00fa 0x1cac37287d50efa 0x326c18c82290f92) (w 0x2604285808718f6 0xcac1978d7d1092 0x10ac23d8ab3087e 0x16fa114c07501be)))) (q (q (q (w 0x1f4577821901ee 0x1c343f9807f035a 0x15dc39987e50dda 0x3de64d8ccb18ea) (w 0x26dc177c601051d 0x1f410c8533095e 0x1f343e38273035a 0x3dc3e4872b0faa)) (q (w 0x2afc1148d5f1a5e 0x142c0438c7b1936 0x10ac6be88491302 0x10fc197832b0632) (w 0x37c03a847b1566 0xd9441e86cc81ef 0x1e1c3f987fb04e6 0xce463a85770ffe))) (q (q (w 0x15dc1ae8c748453 0x3dc63d822917f6 0x2afc21580df00ea 0x221c6b782ac80eb) (w 0x2acc220843d091a 0x37e23c8d630ca6 0x2cc43aa84cb1761 0x13ec28286390cfa)) (q (w 0x180207bc43b087a 0x2f944388229936e 0xce63d584b10ec2 0x56c33482b308e1) (w 0x88c5f28339136e 0x1ebc3d58d790962 0x1de43d98cb90ec2 0xa4a159c4410f52))))) (q (q (q (q (w 0x32ec0d684b10452 0x68c3f187f10446 0x10ec21e88ab1a86 0x1fd459386aa8453) (w 0x7b42ec861486bb 0x7f40d583090582 0x82419e833f040e 0x1a9c1b480710a46)) (q (w 0xc2625889b68583 0x6b41848d090411 0x2404494835d0582 0x17f43008603106e) (w 0x2ce44a689830526 0xb7c0438441079a 0x367446142c1881a 0x1fd43878273035a))) (q (q (w 0x1c2a1aec0871006 0xc221d9c6eb19ba 0x180440b83b3035a 0xece13988710bfa) (w 0x1c4c5f8807f0b3d 0xd7411183b30de6 0x1802160c0870582 0x6b443883098612)) (q (w 0x1f543e687d104e6 0xacc26b82290582 0x3dc2208529010e 0x17a2114c07501be) (w 0x1a6c4c2836900e2 0x3b446142c18f12 0x253435d86fb06bb 0x6b425882c11672)))) (q (q (q (w 0x1e343c488ab1af2 0xacc11487830f0a 0x3dc2208529010e 0x1a62114c07501be) (w 0x110459c8acb1402 0x2bbc40b8d9e8767 0x88c1d986f900fe 0x1dc44558d790962)) (q (w 0x1dac36d876d0eba 0xacc11487650eea 0x3dc2208529010e 0x1ba2114c07501be) (w 0x56c33c43b39a6a 0x1b540bb86948807 0x11c45c486930806 0x10ec22083b31af2))) (q (q (w 0x6b416043b382b6 0x12c42388b890eba 0x1e143c687891af2 0x8a40ad83b30f06) (w 0x3dc21d80870566 0x1d4220852901be 0x32e419c87ae81ef 0x35244ec42298f66)) (q (w 0x8e1f782d90046 0x8c1f984810ac1 0x34ac12c80e50192 0x86c177882b0b36) (w 0x1f410c8985043e 0x1fd43ee8273035a 0x200c3f487370f36 0x8e11483190856)))))) (q (q (q (q (q (w 0x180403ec1ad136d 0x325443887d9103e 0x253464a42b384e6 0x10ac01182b30fc2) (w 0x364a011c2291092 0x1d9c3b687710962 0x35ec11480230eea 0x14a421f80870552)) (q (w 0x1d406f842b1b42 0x1bfa011c0f71092 0x1e8c3708761044e 0x2da113c4490f4a) (w 0x79c18a804f00aa 0xa0c57584f10312 0x2e3c6608c710b52 0x13ec6bd861f087e))) (q (q (w 0x322c22485851092 0x219c34483ec809f 0x220412b81a701ca 0x9cc14785fd116e) (w 0x84c11685a88453 0x2efc12180670d5e 0x1c4c3f083650252 0x8a43ea86f31006)) (q (w 0xf0466083c50476 0x10ac0f88d99087e 0x8a622485851092 0x1c3c413811d0d9d) (w 0x4763e886ef0fba 0x4741598c950fc1 0x10ac1148087129a 0x8643a0411d8892)))) (q (q (q (w 0x2efc2ea806700fe 0x1dc437c83650962 0x1dd436d87670eda 0x89c027811d0eca) (w 0x10ac01185850892 0x8e07b807501be 0x8c2b98b0f0dcd 0x184c32f402381ee)) (q (w 0x125c1b68193100e 0x190410e88131252 0x12c45c885d50c7a 0xc646bd81ad0f12) (w 0x3684294843f010e 0x212426b85350856 0x1e343c287790f06 0x259c3a1411d8efe))) (q (q (w 0x2efc10c806700fe 0x1e2425883650baa 0x1614224804f0df6 0x1de43be842b023a) (w 0x1dfc3c687850dba 0x1b743ae877f1a02 0x3dc03a80df0046 0x1aa42bb86a28047)) (q (w 0xc9419784ec809f 0x130203acab3087e 0x77407940f7881e 0x1a940af870481e7) (w 0x1f1c37387db0fba 0x324460e8d2e823b 0x83c0338cd50486 0x57e5f384b3095e))))) (q (q (q (q (w 0x9bc107c28f1a5d 0x1904303892902be 0x2d9c65e80370c8e 0x31ec0798d5f023a) (w 0x7c0f18be682bf 0x624079815f0182 0xfcc1ed86d70eb6 0xa0c154832b0662)) (q (w 0x151458e843f134e 0x161c23d8b691566 0x15442158b03110e 0x57e01180f71092) (w 0x1b5c0d080890315 0xf6c0ac883902a6 0x23e42a28b1d1652 0x161c49285511706))) (q (q (w 0xf141e5421d8046 0x8a604481a0844f 0x300c0f180bb0106 0x90e24e8bb117ce) (w 0xf6c0ac88390451 0x23e42a28b1d0dae 0x24940c58b290486 0x33fc3be42298aa2)) (q (w 0x26140bc8b671392 0x334c5b9892e8567 0x1f743528ba517d2 0x2af415987db0efe) (w 0x2f9c2b4826f07e6 0x21c2a8849d0486 0xf6c0a942438a32 0x90c2a28b1d1652)))) (q (q (q (w 0x1c5410e85190452 0x15440af842b0b0e 0x89c21f83310656 0x2f9a10ec02301ee) (w 0x23e436b84c9173e 0x472114c4bb08f6 0x78c55e80c10566 0x27545f383f31806)) (q (w 0x62404385510986 0x2f8c6d68bda8487 0x2d343eb871b175a 0xbbc121889085df) (w 0xcac198821d0452 0x2494113843f0b02 0x21c01180f70856 0x2ec467940f782be))) (q (q (w 0x11ec591824282bf 0x27541eb83dd0a8a 0xcac1988c990452 0x10ac113843f0b02) (w 0x110464584490aa2 0x2ca207bc02301ee 0x8760118551081e 0x89e3bf8cd312e1)) (q (w 0x5e44e485d50f11 0xfcc55e8985044e 0x5240448662844f 0x8a606089d90106) (w 0x10ac25781e7044e 0x23f20f3c3310656 0x1dfc3ec81ad19a6 0x17a121c9850ece)))))))) (q (q (q (q (q (q (q (w 0x1b7435d869b0b72 0x2724323871d0eee 0x4c1218179197a 0x4cc0ab81a100ce) (w 0x152414583db0246 0x2c4c4c283f303a2 0xbbe11384830316 0x1d743c285f912b1)) (q (w 0x5e465e89c90c8e 0xa140aa80670486 0x26140c582ef0476 0x78c11483f3010e) (w 0x13a40f38be704de 0x10ac525858701e6 0xcc41958529010e 0x36845d889d5087e))) (q (q (w 0x24ec10e80df1092 0x5e6011855101ee 0x79e28284c90a55 0x7e257801f044d) (w 0x1df436e8c9d0df5 0x90c65e89c90c8e 0x78c0608985163e 0x79c079801f17ce)) (q (w 0xfcc0bc8d5f0312 0xcac1988bb113aa 0x21246d0843f0b02 0x10ac2948087043a) (w 0x3dc49d80df0aa2 0xf5c447401f8046 0x13c464c828313aa 0x154421f8581064a)))) (q (q (q (w 0x37e22484410b0a 0x37c1e289d51931 0x24ec244801f0892 0x7e011855101ee) (w 0x1c32011c57f13e5 0x352a06fc7871612 0x2c7c4c280df0aee 0x2ec40f183011712)) (q (w 0x21c072826f02ba 0x271447383ef14ea 0x362c16484a3093a 0x11fc5c188ab1af2) (w 0x369c011848908f6 0x8a06fc01f0b0e 0x356207bc5871706 0x1ecc3d786bf1926))) (q (q (w 0x33fc5b541798ef2 0x4745b389850566 0x357c0c481790182 0x3453a81dd03c6) (w 0x3214043857f1746 0x10ac4438d8b11ce 0xcac15485870482 0x3dc6d3843f0662)) (q (w 0x8a07bc01f01be 0x7c07b81e788f6 0x37e00f80df1572 0x260429584bf1931) (w 0xcac22485851b4e 0x33ec42d40f7865e 0x70463489b907ce 0x364210ec4490b0a))))) (q (q (q (q (w 0x29aa113c00d0afe 0x40c09a42298482 0x8741138d890452 0x212464584491b16) (w 0x10fc07b81e70882 0x37c2208c8b1092 0x2fe206fc01f1b4e 0x1ebc07bc13f1032)) (q (w 0x29f20f3c7790dfe 0x1b3c4c4821d84f2 0x1492113c8030e1e 0x35cc2588429066e) (w 0x2624389870b0e06 0x205c31a88131252 0x88c5fc85fd0c06 0x38415c4227844e))) (q (q (w 0x4dc0308429139e 0x16fc2db8637131e 0x1bec35d89890b7a 0x1e3436e87890f0a) (w 0x89c3c0871d0efa 0x21c0ae839b03ce 0x48c47380e51422 0x27140ff89d70afe)) (q (w 0x22ac6bc89bb05be 0x14a423a848909d2 0x10ac011872911ba 0x8e00f80df1496) (w 0x224a070c1091b49 0x1f74382822300fe 0x39408580570efe 0x21c20d817913ae)))) (q (q (q (w 0x36640708d5f01c2 0x8c4248d63087e 0x37c5258da70856 0x6e44d54023803e) (w 0x7d464c8cfb1372 0xcbc1928d9909e2 0x322c03a8d63087e 0x11042c2801f1b4e)) (q (w 0x8e06f80230892 0x2f5c2e683db04d1 0x154409582411422 0x65a00fc01f0046) (w 0x8e1368af30206 0x31140d98b6104d5 0x9410b40758b0a 0x37e11f82630332))) (q (q (w 0x21a070ca97133d 0x23143a74137936a 0x7fe222858682f3 0x89e4fc87070df1) (w 0x2072114c1ad0be5 0x225c0bc424380fe 0x77466742b38aa2 0x19dc61584c70ade)) (q (w 0xb7e2a989d48573 0xae2177c8c907a9 0x12245c188ab133e 0x154421d843d1436) (w 0x15a426388aa8573 0x154415c840f0cee 0x1c2c5a1876c8573 0x6b4461432b8f7a)))))) (q (q (q (q (q (w 0xcde01381cc865f 0x247a1d9c06f0285 0x226c22b43c1834e 0x9f40ee8b6c8797) (w 0x2064577443f8aae 0x127c64f8a90893b 0x1fc19f449f895e 0x13064848b448977)) (q (w 0x131e0368c430285 0x132e002800b021d 0x1f7c26cc1810da1 0x21c4580811e8aa7) (w 0x6c02285968ae7 0x5041048207018e 0x1fc40b88371312 0x1c398898a8037))) (q (q (w 0x16261e5892e818f 0x39c08f80c3027d 0x181c2d08ca08187 0x1bc40ba86d08b2f) (w 0x167e09780ca82eb 0x81c18181eb1341 0x1ab41128beb067a 0x4cc56945a58f62)) (q (w 0x1b440b986f08b53 0x7c401e45b98f16 0x175604385bd8a22 0xd941e545d980ce) (w 0x17ce4ed86d08797 0x88c03f866f0281 0x187e138828e8c2b 0xeec128836b14a5)))) (q (q (q (w 0x158422b8453096e 0x181441588990ac6 0x9e443885730c02 0x222421387d28777) (w 0x136c3fe89a103d6 0x136e27b83030b72 0x50426e84270af1 0x16841bf801b040e)) (q (w 0x136c29186710cce 0xcf42dc873b0f3a 0x1fbc2078d28884f 0x23a422b44db8812) (w 0x136626c83650446 0xd6c5db84451549 0x24a463185230e22 0x17f43018173102e))) (q (q (w 0x13dc13c828d0de2 0x2a7c3e188050da2 0x13643ef899b0826 0xa9c1f987ef066a) (w 0x13661e2878b0446 0x13762a785ef0479 0x9e453088dd0fed 0x201436885ef8b72)) (q (w 0x20041f984130886 0x18de3f782a7143e 0x88c1f98cab1391 0x1ec20bac1750fa6) (w 0x1f7c547863709b2 0xf14153851b02ea 0x25ac6564175878e 0xf141e381751002))))) (q (q (q (q (w 0x179444f85a482eb 0x169627b8bc089b3 0x11f21a3c323068d 0x19f43328637984a) (w 0x13ec61e838b070a 0x88c35688010a0a 0xe2e65682190442 0x1f0a31cccab08a9)) (q (w 0x197e1f983f71152 0x3d41e988251541 0x1e2c2558773055e 0x15ac13781d704f6) (w 0x267c3ef83f30986 0x1fbc1dc87c30da2 0x143c15683c70cca 0x88c4e443c78fde))) (q (q (w 0x1bc43ac817b0862 0x198e1f988f30f16 0x19e62df859b17e9 0x1c443c585e104e2) (w 0xd3c0d380670896 0xbdc1798b1506a2 0xee41e386d10f86 0x1dcc3f7850f09fe)) (q (w 0x22341bb8a1e869f 0x198c33288010986 0x1c421a7c7ef069e 0x16e4225837793b6) (w 0x1b444cf87df11ba 0xf1e3f783b90f86 0x23341e980e5179d 0x1bc421884530c7a)))) (q (q (q (w 0x1f0c15787d30fde 0x130c0dd84ab059e 0xfcc5eb850f0cca 0xd3c28784ff09da) (w 0x16e43e983c7061a 0xd3c54687de869f 0x1e2c0ba8758869f 0x1fbc17b82ad03e2)) (q (w 0x112c1bb87d2878f 0x1f0c2dc83c7101a 0x267c1dc87df0da2 0x143c27a84ed09fe) (w 0xd3e1a7847d0fde 0x1f0a1bbc3f308a5 0xf1e3ef84470be6 0x6cc13380df04d5))) (q (q (w 0x1c422f9c51103e2 0x19c072889302a2 0x6cc10c88670f16 0x1fbc03a86651a36) (w 0x5ac388415183e2 0x219c04a86ad0f16 0x6cc5b085f3045a 0x7c433281511a36)) (q (w 0x22aa0a8ccad0b0a 0x1bc22f9c459191a 0x154c222871102c2 0xa4424e86f08aa7) (w 0xe2c3d8871100fe 0x1d6422184450fa6 0x1dfa0a8c55302a2 0x1a3c4d6449d98ba))))))) (q (q (q (q (q (q (w 0x198e0df88668aa7 0x2842344c8cd07a1 0x2640cc468f8736 0x8fc318469398aa) (w 0xd6649883588c63 0x652132c2650f19 0x9ac13481bf047e 0x1ba642889ce8da3)) (q (w 0x1bd60f7803d0019 0xcf2383c2411a4d 0x1534347471790c6 0x9a238dc3d10d1f) (w 0x221c3c2473184f6 0x126024877e8e77 0xd5c1a8850f141d 0x1d3e17781448e83))) (q (q (w 0x1614033807f026d 0x13245a08530826f 0x235412b475b8b0a 0x10fc2b7476b855e) (w 0x10fe2648a3b0ad2 0x10fc22c845f01c1 0x12fc6b240e18b0a 0xa8415383870c9e)) (q (w 0x10fe25e8754870f 0xc5225ec1290db9 0x245834569864a 0x7741a9464f801a) (w 0x2cc1ab43538992 0x2ce284852f154e 0x1d5635d80f50eb9 0x11ba3c5cacb1a8d)))) (q (q (q (w 0x318a3f1c1851712 0x2ce461f480782ce 0x228461f480d830a 0x22ac23389969033) (w 0x330400f8904904b 0x20e60918140904f 0x2f72293c5270ae1 0x22342b7835318ee)) (q (w 0x23e463b4353920e 0x1b5c5ef89630022 0x2ec4007800d0012 0x14241a984c91a1a) (w 0x8645ba8c98801f 0x21dc2848b4d0522 0x191c30383850702 0xe1443b835b08aa))) (q (q (w 0x3c1c087d70702 0x2bac4838cac86a7 0x155c264857103ba 0x3c1a981a312a2) (w 0x1f5e2478c3486a7 0x1d9c36289191035 0x22142c148638efe 0x3c1a9842b0fae)) (q (w 0x3c284894e801f 0x13b4191867c801f 0x3c6ab8be286a7 0x221649d89768faf) (w 0x1f5c44287391761 0x90449d400f801e 0x22fa39cc5510a8e 0x25da3ebc0ed02ce))))) (q (q (q (q (w 0x2ec2442cc7b0e72 0x22462e6890703ca 0x1ce2442c88508fa 0x1ce663d897708f2) (w 0x221244bc53b07a9 0x111440647398e72 0x1cc49e813e910b 0x59c40d48a182c2)) (q (w 0x9ec0d98b8a9037 0x22c62218c7a9153 0x1b8433881611451 0x1eac25887790a3e) (w 0x1ec44fb8a2709ee 0x9bc0f288b10aea 0x1bfc3d187af06b6 0x11043d982a3088a))) (q (q (w 0x29843d5451f8886 0x59c1fe84ab010e 0x2c435f82d7042a 0x1e840f487790072) (w 0x1c8419c40b18dfe 0x15d43d88a2714ea 0x8b43bc808718f6 0x1e8c3d785850162)) (q (w 0x139c15184450dfe 0x147c22184410f66 0x1d844a586be8163 0x2a4411187470366) (w 0x1c840d387ab0962 0x1d8445e88708673 0xce40db81bb010e 0x1bfc0d387790e42)))) (q (q (q (w 0x1ebc1ad84450162 0x110c22087b30f42 0x1ecc6aa87788163 0x2c605883398886) (w 0x158a273c2231521 0x268c2df882b1a6e 0x8545c580670ec2 0x1c8419c84e70e8e)) (q (w 0x12bc0ed81e10ef2 0xd6c2c2851f0162 0x111437f87a10f5e 0x2c622184410f66) (w 0xaac2ba8ccf0f61 0xbc425243398f46 0x11e463d451f9492 0x1c8622187a319b2))) (q (q (w 0x1de424f8cb91521 0x2cac01688091aba 0x2c40f082d71712 0x12bc17c84d510b6) (w 0x11042c287210a3e 0x110c3d787a9088a 0x15f450d449f86b6 0xd4c3d88be30162)) (q (w 0x1e8c2c28c7b0aea 0x2e1a26ac4430882 0x16bc5c547218b0a 0x14941378cb90cce) (w 0x1de46ae822b1522 0x1eac258835b088a 0x11d43d987af093e 0x16be221869f09aa)))))) (q (q (q (q (q (w 0x1de46ae8cb90525 0x69c0f88bd514ea 0x199c3038813092e 0x16bc10c85250ce2) (w 0x1eac258835b088a 0x11d422187b30f5e 0x127c26a847d08f6 0x39460087788b5f)) (q (w 0x2f9453a89b904de 0x334458f85e9034e 0x1bfc34f85af010e 0x1eac258835b088a) (w 0x11f422187b30f5e 0xce224fc49f09aa 0x1ea424f8b890162 0x280a058c4430882))) (q (q (w 0x125c0b0865906fe 0x69c03384750dc2 0x2194108821315d2 0x1de4111874703e2) (w 0x1e8c2c284b118f6 0x110c3d984450dfe 0x7c456e43398432 0x1de41118cc70e8e)) (q (w 0x31ec2ba87b108f2 0x110c3d187a90882 0x110c19c87ab0432 0x17f440b8a6e8673) (w 0x56c14986bf0dc2 0x194c21d8a32893f 0x135623c84410886 0x29cc4fd8645064d)))) (q (q (q (w 0x11cc53d82ff15be 0x15d43d8847909aa 0x1ea4220858518f6 0x110c3d580b10f46) (w 0x2c46aa849e8163 0x11043d087a30ef2 0xce43d984450dfe 0x1b82058c4430f5e)) (q (w 0x19c4303877915ae 0xce405884b10a4a 0x1ecc22286ff0f5e 0x3bc35f40b18886) (w 0xce665c877885ff 0x158c2ae854d1422 0xbfc1e988cd0cf6 0x1bfc17382e905c2))) (q (q (w 0x1ec41cd87b3088a 0x1e8c22087a10742 0x80c24b42e18886 0x19ec1bf8813028a) (w 0x12c442188330d06 0x153423a84790f56 0x1b82101ca1113c6 0x1a0c174c37f14de)) (q (w 0x1d8413a854d134a 0x317a239c7b30d7e 0x152411d877902ce 0x1094101876108e6) (w 0x1afc1fe80ef18f6 0x1ec41708373063e 0x113c1cd83a1073a 0x1e8c3c787a70b0a))))) (q (q (q (q (w 0x1ecc22286ff0f42 0x80e05584430882 0xff41e882e90c65 0x1e843d182ff0d7e) (w 0x11043d984450dfe 0x3bc1e842e18886 0x80c17042e987fa 0x2c622187af0162)) (q (w 0x1afa101c22b0a45 0x210c3d542e18886 0x28444f1854d08f2 0x152411d88d085ff) (w 0xbfc3b0847304ea 0xe8463d882b0f62 0x29bc53c85bf0736 0x1ecc1fe87a30252))) (q (q (w 0x1a7c17081650dc2 0x1bfc3d087af0162 0x2c62218441088a 0x2ba45e481b70019) (w 0x5960f8844308f2 0x241c170cc6b133d 0x110c3d48c7b0aa2 0x110c3d18cd90162)) (q (w 0x154417085cc85ff 0x2c422187a918f6 0x267a170c44312ee 0xdce2b684590d0e) (w 0xb842b384430e71 0x1b02170c2ff0162 0x13dc47942ff9036 0xe8639e8622873b)))) (q (q (q (w 0x1424297447382ee 0x11543db449f870a 0x1b8c60f877a8acf 0x191641481408b5f) (w 0x194e25f85070a61 0x158c149851d08ad 0x205c41585fd0c7a 0x205c4c4451d8b7e)) (q (w 0x297c57646878bfa 0x10c4371473983ee 0x1d6c1f9862a8e8f 0x16bc2a885c3120e) (w 0x1e9e2bb87b48eb7 0x2b523d4cc3719c9 0x2026111887100fe 0x191c30388710ef5))) (q (q (w 0x1edc1d5836508ae 0x16bc22584450f42 0x89c1dd48298e92 0x1ee43db83ab0d82) (w 0x16bc3a487c50f22 0x1ed457786e28777 0x205c1dd80b100fe 0x1c043bd88710bfa)) (q (w 0x146c29a85af1052 0x1d2467288dd0f52 0x1ea43e2876312da 0x6dc6828adc8777) (w 0x14341dd81f10b86 0x2e521ddcce508f2 0x26dc49481a71a46 0x12c414786010c06))))))))) (q (q (q (q (q (q (q (q (w 0x24ec3e2877b11ae 0x16bc0f884ef09ee 0x16141dd87bd0ec6 0xdc405887b68f53) (w 0x235c2588a9106d2 0x1dec28d85af0f8a 0x3392058c77b0456 0xcdc10847a98f52)) (q (w 0xbfc38043378426 0x14fc5668123029e 0x1dec05888670ad6 0x170c5b081d503c2) (w 0x1ef43b18c0f0d42 0x1ea423d81f10b0a 0xc2414740b18776 0x1dec46b87c505ff))) (q (q (w 0x146c3b185af0966 0x8440eb81a70f7a 0x11ec0f880b1066e 0x2c61dd85850f52) (w 0x1dec184c2230fad 0x1d8c38083378d82 0x1d1c64a456b8e92 0x1b043bd85af04e2)) (q (w 0x11143d087b50f6e 0x6b42b587490896 0x2022b5c7490ec6 0x163c21885ab192a) (w 0x10c37187b50156 0x20dc0ab82050316 0x17f407280f101d2 0x1b045288271117e)))) (q (q (q (w 0x19c2d787910e4e 0x6b4111813b089e 0x1dec2b587490ec6 0x9540ce823c8087) (w 0x17f441b88b71816 0x1b02040c22310e2 0x6b419b40f18612 0x1d2402187010ec6)) (q (w 0x39445f86c08087 0x17742f68080866f 0x3a42ba85770b2a 0x1ed43608271117e) (w 0x1c9c350806900d6 0x1dec11185af0f22 0x61419b815680d3 0x3c4380406b8b5e))) (q (q (w 0x1dec111806900d6 0x19c2b580430f6e 0x10e3a48763035a 0x16bc3bd89451a41) (w 0x10c3a48763035a 0x1ef41dd8cb08087 0x2c465840438086 0x1e9c3df85110b0e)) (q (w 0xf1420b40438086 0x864257883080d3 0x1802035c52f0a56 0x45c29340818972) (w 0x28ac3ad40b18aae 0x2f9c070826f0f6e 0x1eec2d784c91606 0x3e409c40e98ef6))))) (q (q (q (q (w 0x3392078c1410286 0x10c3e0811792d6 0xd6c2e28566866f 0x10ac2c0852f1552) (w 0xa3c3028899066e 0x1eec2d780e911ae 0x305c285877b1962 0xa3a074c0430f82)) (q (w 0x1f1446b852d0102 0x3a42a685510afa 0x16bc28585c3182e 0x1dec65880430f82) (w 0x11544a080148103 0x1edc0388a0b0442 0x16b444c87a10d42 0x183c4d989011056))) (q (q (w 0x180c302835b12a2 0x1b8c03585fd0c02 0x1e443dc857d051e 0x235c2a687bb0b5e) (w 0x1d8c2a885550f8a 0x1dec65880430f82 0x560e880810e92 0x2b3a040cc150f6d)) (q (w 0x160404085c5071a 0x1f0408b87bb0856 0x1eda040c77b0086 0x13242c3875b01c2) (w 0x181444c80810f8a 0x1dec3dd85af051e 0x20602187c11962 0x9bc46b84c917cd)))) (q (q (q (w 0x1f042e180150102 0x339200accb10086 0x10c3e080150a0a 0x10e3078532802b) (w 0xefc29689271865 0x2f9c483854903ba 0x1db2040c5510992 0x217a070c77512c2)) (q (w 0x115a074c5fd0cf6 0xf40e6411787f2 0x7c45214337842e 0x15dc2ba876f0ee6) (w 0xbcc426438d8eca 0x2eb2179c35506ae 0x2f2464b43558366 0xd544dc8b0508fa))) (q (q (w 0xf162888c8e8777 0x2d845d6444f9002 0xd544dc844f0973 0x12e436883bb03de) (w 0xeec0f88c8e8777 0xf141aa89b91002 0xd561aa89b91002 0xeee0ee8d1b192d)) (q (w 0x2eb21e2c3fd1039 0x12e613383bb8776 0x325a293c7eb0c9d 0x19b402885270a22) (w 0xa2c25c81b3037e 0x113a25cc3550c62 0x224a227c4b90482 0x1aac3c4870f02d6)))))) (q (q (q (q (q (w 0x19c0428219012a 0x113c10b821101be 0xd5407284b904c6 0x2a7423d89e281bf) (w 0x7bc0f88a750382 0xd541dd8c8304c7 0x37e06f81f10ff6 0xd56081810b0cd9)) (q (w 0x8121ddcd510ef9 0x8bc56e444f8446 0x3e50f800e8973 0x197c3fb8ba70579) (w 0x1f0c22387fd0326 0x172430485cb07ee 0xb9c3f6879d07fe 0x20141b287b106d6))) (q (q (w 0xed41d342bd86b6 0x28f2173c3d307aa 0xbdc05d436b8b3a 0x26821d3c2ad138e) (w 0x17f40f589011582 0x149e5fc83b598fe 0x1fbc45588251411 0xcfc17184368a67)) (q (w 0x155e38b852285c7 0x2fe22b3c3231569 0x784446436b86d6 0xe2c148456b987a) (w 0xe2c3378aee8b1f 0x16762ba86f102c2 0xb1423e858109dd 0x25dc5c4850f06ae)))) (q (q (q (w 0x1b403f86ad05c2 0x10ec0f58cad00ce 0x15d42ce87ef1156 0x16765468cac858b) (w 0x55405c813300c5 0x1c4459c818505fa 0xa84033807f17d6 0x170e1388b3e8b57)) (q (w 0x20043f18bb709b1 0x336c403856b0e22 0x180c27f88171a26 0x5d42c782ad0bfa) (w 0x11ac26d87c319da 0x25dc3f78cad1156 0xfcc2f744d98b72 0x200466d8415100a))) (q (q (w 0x1d6226dccad0b32 0x32b426d858f8a52 0x172e63f86ac89b7 0x2fac2f6c4730679) (w 0xc0c2c78bb70d5a 0x17be4bb8cad1342 0xe7629183030739 0xab42ac830d069d)) (q (w 0x32b426d817509b2 0xb14444430d8fde 0x16042f742c58252 0x1c440c285cb03d6) (w 0x136c1c58471058a 0x14cc2d5880119da 0x16e43e98cad12ee 0xb163f788ab0de2))))) (q (q (q (q (w 0xd3e2b582351879 0xc34235859d0589 0x15bc40242c599da 0x181c438826f04f2) (w 0x17bc27b85230ce2 0xe2c2dc85cb03d6 0xbe41c786f112ee 0x149a17cc35b05ee)) (q (w 0x1ab45f5839709fe 0x25dc1ad8801195a 0x1cf43118426872f 0x1c42213c5b900fe) (w 0x2e242138175101a 0x25dc66d82f9072e 0x20041c585b90fde 0x33b4162859d06b6))) (q (q (w 0x2fac1da829082eb 0xe041c989770d5a 0x32b427d838b06b6 0x14cc059834e858b) (w 0xc3423584711156 0x33b40ba84fb058a 0x8042dc87ef195a 0x336a059ccad0b1e)) (q (w 0x17f4147817584e2 0x5843b989cd102e 0x11145cd87d302a2 0x2cc37884410f86) (w 0x15c415e40b399da 0x200422983770afa 0x2bac4c7863d1a3e 0x76c2df881708fa)))) (q (q (q (w 0x2efc5778b6115ba 0x8443788c990862 0x1f7c3e987ef09ae 0x32b40f885110166) (w 0x2efc37841518276 0x8b440086ad06e2 0x1f7c3e98665045e 0x1f7c0b781510166)) (q (w 0x9cc4ae41518166 0x19c2de864e857b 0x32b428887ef02a2 0x8642188cb682a3) (w 0x12e456e86f11002 0x25dc5be818308fa 0x23c04a80a10d5a 0x2cc3ef87d30b7a))) (q (q (w 0x1c446898cad03e2 0x10c444e408f82a2 0x19942b5835b0de2 0x2cc3ef87d3195a) (w 0x54604780870716 0x143c0c1cc6d0b0d 0x23a2162c36512ee 0xbe604780870716)) (q (w 0x2cc3ef82c51959 0xbe422a81511002 0x1f4c378843102f6 0x33e2162c0b30fbe) (w 0xb140b787d3078e 0xd944bb80b30fbe 0x54405987df1002 0x1f4c323863882a3))))))) (q (q (q (q (q (q (w 0x2cc3ef82c502de 0xb140b7873d02a2 0x1f7c04780870716 0x20ea047cced0166) (w 0x5dc37240b3880a 0x2b7423e8b7c82a3 0x7c41168093010a 0xe7419e416f8b7a)) (q (w 0x8ac3e842c586d2 0x33b40b78aeb0d46 0x8641088d1303b6 0x7c4288808f0aea) (w 0x28418a42f9995a 0xc9c5e3895b0e06 0x69c3b2847d0fae 0x15d41088d1b15ba))) (q (q (w 0x336c0f88511011e 0xc3665685bd05f2 0x24a42fe89010589 0x340c3b242c58c06) (w 0x1cb40a085c30246 0x22b404c809f1736 0x19c17c820112ee 0x5bc351817d0b7a)) (q (w 0x336c0478575195a 0xbe42fe82c5102e 0x5bc35185bd00ce 0xc3411787d1195a) (w 0x5f4148808f0aea 0x23c2ba816f0d46 0x344c17c8cdb195a 0x9740e3416f99da)))) (q (q (q (w 0x2a020e3c02703ae 0x2e6c66d825d82ce 0x15d43b28ced00ce 0x11145fd42c5811e) (w 0x1ed217cc15b02a6 0x3d4186c8dd0892 0x15d43b28cad19b6 0x22dc3e68257011e)) (q (w 0xa4c69085fd035a 0x88c3b2806705f2 0x1f44162808719da 0x344c0ee81e515d6) (w 0x15d4656816f01aa 0x9bc12380d1011e 0x12c454842c58476 0x5f41b487cd06ef))) (q (q (w 0xa435189771702 0x15d46568089013a 0x21c6768223011e 0x19c4291438b82de) (w 0x26842cb836909ee 0x20c02a82f90d46 0x321445788ef03ea 0x21c65682230716)) (q (w 0x1f54676806702de 0x1f421c5c08f0aea 0x79466d838b15d6 0x32b4689827b03ba) (w 0x71c137808f0aea 0xb1412f823f02de 0x7b40fe8b96838f 0x16542e985dd0362))))) (q (q (q (q (w 0x20dc0a08207008a 0x19c407580e7102e 0x34842cb89150bfa 0x2bac3e8822310e2) (w 0x9ec0ee81e50faa 0x1cac3c984d703a2 0x39e0b3825304de 0x15d46568cdb1a26)) (q (w 0x19c0b78087011e 0x2e6c162825f19da 0x88c57a40eb838e 0x2e640cb41c78fa2) (w 0x71a162c23f03ea 0x1cb402a89a109f6 0x2e6c66d81671732 0x3ac11f82c500ce))) (q (q (w 0x15d40b7808719da 0x180a0e3ccad011e 0x13ec14887d114b6 0x26840a8822109ee) (w 0x22bc04180550d46 0x23c2ba8cad0e5a 0x2e64676816f010e 0x32b411f82c5038e)) (q (w 0x317c66d415181d6 0x336a162c7b5038f 0x59c66d438b8b86 0x976138825c8727) (w 0x33b40338b9b19b6 0x15d40a887650476 0x112446e4397811e 0x336c62f830c873b)))) (q (q (q (w 0x22dc12a81ad0f9a 0x1f54139828f0bfa 0x8ec6768087195a 0x34417c81510eca) (w 0x23c2ba816f01aa 0xaec16c430d872e 0x112446e83f110de 0x34417c830d058a)) (q (w 0x32b400380d501b2 0x1d94075823b19da 0xe5c047857502a2 0x336a06cc151048e) (w 0xe4c67640eb94a2 0xd7c18541519736 0x5040918942858b 0xbe65fc85fd102e))) (q (q (w 0x5bc043822302a2 0x2e6c06c8ced00ce 0xd1e02a8346861b 0x11f44a382191849) (w 0xd1c4d084ed03d6 0x5bc0438d130ad6 0x13ec2828ced00ce 0xc343e88397995a)) (q (w 0x5460a8808f0aea 0x1b9217cc22305f1 0x1694291430d82e6 0x2744bb8369067a) (w 0x24fc14389011252 0x250c2fe860311de 0xe5c3e8822317f2 0x3640a88cdb061a)))))) (q (q (q (q (q (w 0x15d4656806719da 0x3660b78087011e 0x11c18d81fb0bbd 0x1f42056c33d015a) (w 0xd6c1b481518ad6 0xaea056c4d7015a 0x2b40fdc977196a 0x24042db85ad00be)) (q (w 0x251c2fe85ff0c06 0x1f2465682210522 0x5bc043872b0f26 0x344c0e886e50276) (w 0xc3447780130246 0x23c2ba8ced19b6 0x4ec0fd8cac80bf 0x1f42056c08f0aea))) (q (q (w 0x268427b84fb0a46 0x15d4656833d0606 0xcc403141fb811e 0x61422280b908de) (w 0x15ac3e883650f8e 0x24a405681fb06b6 0xa442fe86031202 0xc3414380d9195a)) (q (w 0x1a8c01c8ced19b6 0x15d44778d1300be 0x18dc4b1405f811e 0x2b610c82230fa2) (w 0x11f458c834511b9 0x13ec4b1856b1342 0xd0c5c0431b995a 0x51c01843319632)))) (q (q (q (w 0xcec01c8567055e 0x29744bb8cf1062a 0x12bc4d083030662 0x364291852509ee) (w 0x24a42fe890100be 0xa4418d87d10c06 0x32b40b78087015a 0xa1c6768cdb061a)) (q (w 0x15d44778d13037a 0x111446e4039811e 0x29744bb83650f8e 0x23c2ba8cad06b6) (w 0xc6c3e888ef0072 0x23c2ba8d13050e 0xad41f887b48073 0x2f419d8147055e))) (q (q (w 0xc8c4bb8cf10762 0x161428782a70652 0x26842778d0f0606 0x4c406c852309ee) (w 0x24a42fe890100be 0xa4418d87d10c06 0x32b40b78087015a 0xa1c6768cdb061a)) (q (w 0xe43e6847d1a26 0x1f1a05ec08f0aea 0x33c43f1814786ca 0x143c153832512ee) (w 0x26842778d0f0b0a 0x23c2ba87cb195a 0x51a191c16f010e 0x143c4ea8977133e))))) (q (q (q (q (w 0x23c2ba87cb195a 0x13d40c18314828f 0x13fc2be8cc9028e 0x1f3405e832309ee) (w 0xc6c3e8803908fa 0xa4402f86031252 0x2b409d8cdb061a 0x21c6898ced050e)) (q (w 0x32b4047857502de 0x6b446e87cc8073 0x15d40ac8c570eca 0x1ed202fc1eb10ae) (w 0x11243e38365022e 0x226402f8445196a 0x15d411182910c0a 0xd9c612405f8276))) (q (q (w 0xd4c63f847d0d46 0x23c2ba8cb3196a 0x1414676816f010e 0x32b4689856b09f6) (w 0xc3402f87d11496 0xe414581eb19b6 0x23c2ba8cad0b52 0x4ec06c816f010e)) (q (w 0x14e44be403999da 0xfcc1fe83d50faa 0x162c4bb874d056a 0x1ed406c8cad0f9a) (w 0x1cb446e808f0aea 0x91c082825f10fe 0x3640ac80e501a2 0x17f440988cd050a)))) (q (q (q (w 0x2b466d830d0522 0x21c68980390506 0x32b4047857502de 0xd940a8405f99da) (w 0x1ed41fc845706b6 0x111465a84490f8e 0xa44302889900be 0x2b409d8cdb061a)) (q (w 0x344c67680390506 0x23c2ba816f010e 0x23344354039995a 0x29440ef85fd0a76) (w 0x2f6258865480bf 0x77a068c0ed19b5 0x19c40fd413b81da 0x1fc1b2873d0c46))) (q (q (w 0xe45cd816f010e 0xd0c4bb414799da 0xc0c0368b81067a 0x2684351835b08fa) (w 0x13ec1b3856b12c6 0x21c0478575195a 0x78401c8b9b02de 0x11c185415183aa)) (q (w 0x2fcc1af88090c32 0xb145f940478036 0x2e040a882af0fa2 0x7ac02287cd03f6) (w 0x251c0a08619035a 0x135c03f801b11fa 0x21c3958793195a 0x7843b28b9b02de)))))))) (q (q (q (q (q (w 0x240440b8d1303aa 0xa4430189290bfa 0xe404785751aa2 0x336a00dcced0432) (w 0x21c022c1ad0fae 0x15d43b28b9b02de 0x33b410c8039011e 0xf5429d81c682a3)) (q (w 0xabc0a8887b01f6 0x17f446687651736 0x23c2ba8d510522 0x25dc67682190072) (w 0x1143e6401b8036 0x7840ea801b1702 0x21c65682191a26 0x33b401c8b9b02de))) (q (q (w 0x6e04785750eca 0x3b4022c27104b1 0x33b401c8b9b19b6 0x1d940b78087035a) (w 0x2e6a0a8c08f0aea 0x15d43b2803901a2 0x5ac4ca40d1811e 0x1f4450689768307)) (q (w 0x336c0b383091312 0x236c06881830d46 0x2e6c65681510bee 0x6b400d8ced0072) (w 0x15d43b2816f010e 0x4e445040d1811e 0x3c421c80790b92 0xbb440b86e5086e)))) (q (q (q (w 0x1f244388a910bfa 0xedc111872b0f26 0x2e6c0b7808702ea 0x15d401c8d4d19da) (w 0x181c5fc4151811e 0x54422a86470307 0x35340b7808719da 0x54604785750072)) (q (w 0x336c3da8ca300bd 0xd944bb835717c2 0x3640b7808706b6 0x14343b28ced1736) (w 0x353465680d10f9a 0x17e04785750072 0x115c323860701d5 0xe46a6805f02a2))) (q (q (w 0x1d940b7808719da 0xd5a02fc08f0aea 0x3ae06c897705c2 0x33b401c83931735) (w 0x25dc1c180ea82a3 0x15d4036807f0d46 0x2e6c0b78087011e 0x1f1c0a8838b0072)) (q (w 0x21c28d822300be 0x33b401c8b9b02de 0x3443e6850d0eca 0x17e656808f0aea) (w 0x17c3e88c251a25 0x15d465680d10f9a 0x13b202fc01b011e 0x309423e83530686))))) (q (q (q (q (w 0x141427d8c3d1a26 0x6e02f801b195a 0x23c2ba80d10f99 0x240402384ba81a3) (w 0x11e11182930bfa 0x21ec65188970b75 0x23340238977059e 0x135c14985fd116e)) (q (w 0x2e6c3958793195a 0x17c15787650072 0x15d400d87d10446 0x5bc0438ced011e) (w 0x5440ba80d10922 0x33b404785750eca 0x6e4073826a8037 0x3943e5872d0dae))) (q (q (w 0x1fc17c823f1126 0x21c67681670446 0xe45cd8cad02de 0x6c047857519b6) (w 0x110428680be808f 0x7d40a387c70e52 0x3bc3da8047000a 0xbe411f889301ca)) (q (w 0x15d4656833500fe 0x336c0b3801b011e 0x33b411180391736 0x2f2a023c16f010e) (w 0x7946208c4b0692 0x6ec0ee80e703c6 0x2a3423e8c45179e 0x1f2c18889f50576)))) (w 0x5bc043808f0aea 0x2e6c66d801b01b2 0x32b42878ced0072 0xbf)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302197383),(6,15302197387),(7,9187564045425471750222),(8,1053922586415644778),(10,14362787926),(11,8966176081197418266670),(13,1982646),(15,133605495595214),(16,126455515504777),(17,64986515114354248252702858),(27,15704768542),(28,1982623),(30,1071952929991499918),(33,72846488539944670788452497),(34,11437274089914821189654),(35,16241270863),(36,1008928924358934575),(38,6494024117452704669832),(39,15704653840),(43,74962256289212361784475745),(47,133054799724683),(48,85837127803393394184757267),(52,1008927827130237128),(53,4888650045273050160979254972973088),(58,8412719700945518542998),(62,1042418959786412277015595376687),(64,75264598474128856349819049),(67,1425454),(69,601694174053664785226502627466),(71,1982578),(82,927837191354318991),(83,117659959279767),(86,599234009678680555395849003055),(88,6490987640153996827108491680817184),(89,36574286124867378299011097),(94,299615645461810701747874029590),(97,708186330525489717430808944659),(99,569519521387291332208130965651),(101,34456821063449881121734662),(108,1982607),(111,131953677688944),(112,931005871429744064899861381174),(115,319896167015184108374706119881072144752654),(116,8356949515742184425547805761994777),(120,8296213649545309759541139105619982),(121,9187573055373639557289),(123,34154552692529633180205078),(127,74961887318280648151580769),(136,1085485721589465289),(138,8966090515553747280019),(139,12986944724889504055321),(141,41210936217151952041724555478482288670),(142,72544183261997434166575183),(149,136905506963639),(150,122407096840658888262115334),(155,68916999799147933248774159),(156,123615100178952994481725446),(157,279794095952431733781381242905),(174,1294369),(175,136905506980008),(178,73450914551760239202132143),(183,1982639),(188,9187573055922724569288),(193,1950120765420855328),(201,194621209395299),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,122105197422654854925770786),(208,92918531571846),(210,16242262243),(215,1040450275608092807),(216,10847144912192706764806),(228,1035927981531660455),(229,1094498417932353582),(230,1035927981128999046),(231,1035927981531652230),(239,279794095952431733781381193750),(243,594273484366215119257901154326),(246,1342130966025822218),(251,128654538793098),(255,15973752991),(257,13577312604387119996945),(263,175937564377120),(270,1292599617871151129),(275,117659959279639),(276,31131869222130632009891854),(283,67103352950441142543343774),(286,1378164161628233746),(289,217903743965704388027491803161),(295,134156593627341),(302,2398324455051618361358),(305,8965946382771337650327),(306,74961887318280646809100352),(334,8191322743814277562527),(335,24181431311140196295327758),(338,136904567423190),(344,2028466291749552967052931537059858),(345,9187573055922724602068),(348,1121529914053107933),(349,15772401871),(350,36572404367797585294180384),(351,12027736546106405347334),(352,72540862307588775084417062),(355,7674777890850203615367),(358,1094503917570736158),(367,1121529912375287977),(368,131956496654414),(369,555396320112276741453518686258121924648974),(370,891425031574052344718489354278),(371,846853145309220564801958363154),(372,12618117929806504124441),(375,1292580927314640918),(377,589328375662908828270603133070),(380,53801368229771473083162638),(383,4928925149332817701202931799605280),(386,827009236169709322316370542671),(388,34154552728566677006180377),(391,8892357587952868188320),(400,32947139713123221101887532),(403,1071985919098724522),(405,4665484102188652763256395961466894),(407,255039526444008785631066185750),(411,71939572589095693147291782),(412,1117005969499996217),(419,14027415695),(423,1085496716772622480),(424,936862535504150670),(425,8781713157805590585550),(426,8855405529915917942896),(428,589330189051575189372006416522),(430,195611453197918226425913270297),(432,128649370755105),(433,1117024664621293736),(435,132503030603866),(437,34156139337725794375295008),(438,13577312604388730871887),(441,75264635340589908245602488),(442,73451099032711775179645135),(443,299615645461855742692017176608),(444,1026937277300465809),(447,3547423),(451,74962293205221808694468777),(454,819751349784830006),(456,1085494517279621265),(460,4868367632043137972941084997845134),(462,129208120172703),(463,19109680895795185690677187267669344262),(464,184172560121888),(465,1349335297463611990350640413746811213680492578),(466,4868169530502621550888429625278494),(467,4624926719690226215583152151314572),(469,136354475982937),(473,10551893412126692392977),(476,1121521666105204940),(477,10603937825),(480,50474424068028620913950734),(482,36573216092080926179401742),(485,11843318655411645177888),(487,1071953480082833547),(493,14564352151),(513,1013428124329189409),(539,123314123386407213708361757),(543,72846451628440475592655017),(551,11142342363015744405542),(558,71939646596776410427867342),(562,2398328948755641090070),(569,1508741612518481937),(571,71939498950755776856178823),(573,15705358563),(574,16242229475),(575,16040878255),(576,526949196901974034),(578,292759816382890001),(579,206716307021912),(586,9187505493132355174560),(588,108202698242195238399959087),(590,123151275712576),(591,1085497266461343889),(601,9187573055373639614631),(606,50032074285083),(608,10588940058398791647246),(611,14508844018487257410486289),(613,117658348609675),(615,1117024664621465768),(616,70428415436174596618125454),(617,1117020816129196200),(618,8966176092743968481501),(622,4317051569788533760018),(624,10551929453568162258970),(627,34155991687204313848209440),(636,3579082731498452017169),(641,131957302051020),(654,710614156725252678529719926816),(655,71939646596776410226499790),(660,15772401839),(667,222109200965650),(679,1675403390463148084),(681,8486326530506415587471),(683,34156139261164601313984526),(684,74962330098709956113629384),(692,121509860958346),(693,132506923434153),(697,2292130182306663800595177550299156),(700,224308023345242),(701,136905372188702),(708,240186966941167111731060932625),(710,14499438098204019736582),(712,14315123789751604543522),(713,282280554021248159845097685010),(715,1072111387911702669827462397966),(716,132506923507913),(717,3449143),(719,282277834454667368440636071942),(720,3547439),(721,19647110815766254339751950),(723,3285257),(724,129204562944139),(726,3481873),(727,14362001441),(728,10293733599277256081474),(729,3449113),(730,3547417),(731,3416349),(733,11437373169657520209951),(734,129204361699470),(737,19647073926776208520060942),(738,1099008066753142984),(739,217710953578586),(740,14315123807345938333762),(742,136905506881720),(743,3186983),(746,129203958825006),(747,3186987),(748,129203958038543),(752,10551974489564368805902),(754,3481903),(756,34155991687194967395319822),(758,198094285301009116185078407182),(760,2892087),(761,75264044999740804218413225),(764,3547447),(765,80273610948675),(771,3547457),(773,9187550532427432263849),(774,1062978716488294539),(775,1085492868750647441),(776,15052993570294320398402),(777,3252579),(778,34155069282436736744677402),(779,3318087),(781,1085491220020134095),(783,1441187618577711129),(784,3514703),(786,9187573053174213935308),(787,3252563),(789,1585381974309797920),(790,1058472916629209118),(792,100616723685523),(794,3383643),(797,14942313105852063088706),(801,1040450275608510671),(802,19647110820264355939172366),(804,3252585),(805,711649014735487006),(807,1071982067385172110),(808,544988887400325145),(809,1085494517749383337),(813,4868347801425356497520979045900320),(814,8523395679932774531207),(816,2398328948755641057294),(817,1058446529491222663),(821,136905507045596),(822,1080944184179867760),(825,12618036865563303231567),(827,16711983320),(828,10588822942266880737311),(830,8781713157805590560972),(831,1116972981198831736),(834,34156139369260888915304480),(835,11843165505532765397014),(836,1860035030454779926),(837,122408203798455938494070850),(838,911191878703055561616668893287),(839,133602944655443),(841,62568515887658852229988495),(843,100616455241875),(858,80273610948632),(875,15302287528),(876,125908511481958),(884,15680277460337350688838),(890,1071982067384959115),(891,9187505488733570433170),(899,8966171588593846771858),(900,968374535870070918),(906,1099011915446075539),(909,103372123518893676424781846),(911,80273610948672),(912,1058468520395137193),(914,927821796849270862),(916,15973753047),(918,80273610948698),(919,1008886590141939808),(920,1121496924475957398),(922,1053940181017772170),(924,579423041664572794920844386458),(925,122057535569984),(927,4169450593402942259232),(928,67103537386355034053369998),(935,26297162157915291007500302),(936,8966153548904489427118),(937,8191286701821508403345),(938,100061397123095),(939,6288141257870824840332470433357874),(949,60147306544628731920924694),(965,16644489273),(982,7674773372950952099918),(1009,68917073752787110040166545),(1028,279798327561762288056119066655),(1029,12322934001327489499206),(1031,71939720343209862184943754),(1032,9187519004481060266153),(1033,3383655),(1034,2941249),(1035,3383583),(1036,8892357587953002414240),(1037,292764214429433881),(1038,26599578080260235488075790),(1039,9150621011627119288416),(1040,1117019166458298457),(1041,8486047271590759768153),(1043,4929222289703365219096594659000498),(1045,3449209),(1046,1445722007819452472),(1047,1445722008624889912),(1050,1094503917638443206),(1051,3383599),(1052,1288114707726852110),(1054,299615645461932312132019552281),(1055,36574286124865180886564896),(1056,12986944725439260139551),(1058,1292586425275514912),(1059,3088695),(1060,15034196169),(1061,36573843430029008950460454),(1063,436897544447131670),(1064,3481959),(1065,824256599686439062),(1066,100617260703894),(1067,2398292928205697630240),(1068,10552654602935613718619),(1070,8781623074816718921863),(1072,589328375662890811123247399054),(1073,1008906378531831839),(1075,129204361674894),(1076,11142297321521979711530),(1077,12618009843415447429145),(1078,8966203116540420317386),(1080,11806425149669892284448),(1081,131948912320605),(1082,14206428078128464511811598),(1083,123155906691105),(1084,133602676392070),(1086,1013406134097330321),(1087,968374535870169230),(1088,11437526296992653131814),(1089,999917328803635350),(1090,1026944424595415185),(1091,15503966383),(1093,226503757856800),(1094,132506923630800),(1095,136905506832562),(1096,136905506971864),(1097,2398292919958622093326),(1098,1085491219751624864),(1100,3514721),(1101,2892097),(1103,3481935),(1105,255041945181199821217651351566),(1106,614091105937186065674684440776),(1107,1026944424595808416),(1108,9187482952041386860713),(1109,125359426871496),(1113,131396874534958),(1114,1026944424327389391),(1115,3383607),(1116,36574286156372784414244886),(1117,1445722008624758840),(1118,11843201539279130247199),(1119,19647073926779507122053142),(1120,1292563332980850710),(1121,195611453197918226425913270294),(1122,1876188),(1123,3449175),(1125,26599578080260235488083990),(1126,3383639),(1127,3088727),(1128,26296202859679909463449626),(1129,282270278151781429998077952006),(1132,2892119),(1133,3514655),(1134,15772475614),(1135,1117015865104793657),(1136,999912927468445835),(1137,133606032556210),(1138,16309330098),(1140,194068164771872),(1141,716152614697943104),(1142,31132238179530654429216782),(1143,87421577379930),(1144,1071985915743035558),(1145,129758144315567),(1146,932341340804694166),(1147,14899863727),(1148,136905506963634),(1149,1094504467595583658),(1150,2398292928205429145614),(1151,15503990991),(1152,3383631),(1153,34155733468823776722681870),(1154,72846193360510996046348500),(1155,136905507012824),(1156,2744607),(1157,1085490119501545617),(1158,1085494517078286505),(1159,1094503914349478027),(1160,1044962120432017583),(1161,13208413754460270542886),(1162,19647110820264355939139598),(1163,68917073752784360993030304),(1165,1094501718413795543),(1166,1071953480082661515),(1168,69520872336584250657857686),(1169,74962293218737005958398120),(1172,3481969),(1173,1089971176791556242),(1174,8523395675534191083655),(1177,101716705263760),(1178,1035877396009836583),(1179,1035927975893524519),(1181,1121529913650462902),(1185,53802880862786068028850190),(1187,2398292928205697581070),(1188,123159866687693),(1189,4464580488031405129753),(1190,16643465271),(1191,15973605535),(1192,1085492868750647503),(1193,13872496542762075086873),(1194,13208332681418425950255),(1195,932333094467453063),(1197,1071985919098216587),(1201,132506923581610),(1202,1932097572362125344),(1204,299615645646426766220542205984),(1205,134156593750236),(1207,711635265403674654),(1209,19647110851799448935407638),(1210,2398328961401299927062),(1211,16242032718),(1212,8264852992934283698191),(1213,932341341543014542),(1216,614091106047866530116337795272),(1217,1080959577744744497),(1218,131951059410991),(1219,7600878300365559554063),(1220,10551893420373096783894),(1221,69521425950599287017750662),(1222,1013428127551529110),(1223,3449191),(1224,1040449725315760270),(1225,999917328870465671),(1228,614091106047893552814687387848),(1229,1026944424662982860),(1230,1013397337668722827),(1231,1121521666642092236),(1233,10551929453568162258958),(1234,13872496542762007986201),(1236,8634008580482332352650),(1237,8966153548354129412230),(1238,8486326530506415587462),(1239,1076448282543308939),(1240,1896081970556502072),(1241,1085492869623087313),(1242,8781677101517358022798),(1243,1042418959786412277015595376678),(1244,133602945056918),(1245,133602945089690),(1246,15839469781),(1247,71939757236698559762653323),(1248,1035858154019414040),(1249,10603995169),(1253,614091710584585833374241325254),(1254,86441553801710807428620317),(1255,13208413754460270772294),(1256,12986944727638752886809),(1257,1121530462063894697),(1258,136905573990569),(1261,3579078225696647274521),(1262,29319808829440772280672285),(1263,3579078226246335963158),(1264,8670969628123868012742),(1265,133605831098551),(1266,29319661219450040407744537),(1267,16926990841650492131688462),(1268,8966198612391372693708),(1269,4464634531777360625696),(1270,8966117537701803843731),(1271,29319698144468883111936022),(1272,29319698112917294823981070),(1273,134156727894199),(1275,133606502310101),(1278,12987052816778589241376),(1279,29319698112943136233275424),(1282,8781690634858376126599),(1283,136354476007629),(1285,12987052816778052313120),(1288,134156727763127),(1289,12987052816778924392473),(1290,1035945575864393792),(1291,133605831123122),(1292,8781695141206782566535),(1293,1099011914909532372),(1294,3514711),(1295,1085496718115152076),(1296,10551893412126692425745),(1297,1121520017039089872),(1298,73451025250237979114758278),(1300,238048629948448),(1301,194068164837408),(1302,999886538786586657),(1303,67103352950441142543171730),(1304,8781704139609944432790),(1306,1950088878576943126),(1307,69521425955105635693084872),(1308,999917328870719577),(1310,111225344855148633803726895),(1311,1067482319605629128),(1312,15503966415),(1313,133602072543379),(1314,8486331036855090684078),(1315,15973671119),(1317,16175161566),(1318,12987016787981637378080),(1319,1067476821644869837),(1320,96718234826095207838384153),(1321,289712427268365160154757873716),(1322,71939720343210412343918790),(1323,8302012232500166361208),(1324,1022417731398590602),(1327,128654538793103),(1328,299615645461891771489036132384),(1329,4888650045273050160963861810184224),(1330,16175128798),(1331,11678318638),(1332,134156727500883),(1334,936862535235526815),(1336,1094475876803010707),(1338,133603012305062),(1339,118209849516179),(1341,1094503917571219657),(1342,157784281120800),(1343,1085489570551292105),(1344,16926990841650492131713038),(1345,911191879182738430190909456473),(1346,8781442908838840983698),(1347,8892402629447102611660),(1348,188570606698528),(1349,8191322730618527293575),(1350,15772426447),(1351,1099010266179010764),(1352,34155991687204313848217632),(1353,999917328870269063),(1354,75264044999740254194360480),(1356,1071953480082636839),(1357,931005871208383140415272714336),(1358,116009685147786),(1360,1441205211435040793),(1361,1085494518957662409),(1365,8375614539217297850503),(1366,819708464737247286),(1367,7933036814230610911367),(1368,8302034753246746378385),(1369,133605831139541),(1371,74961665957369359715942550),(1373,299615645461891771488432029721),(1374,594278926303759215269320966191),(1375,15704965174),(1377,819721659145199670),(1378,1071983720075436198),(1379,26296534905579585849786399),(1380,1116992769119412278),(1381,136351656190009),(1382,129204563075226),(1384,1094503917571096746),(1388,133605831155925),(1389,8781442908838773792903),(1390,1040428282691272873),(1391,1094503917571219669),(1392,119311374639250),(1393,69520872399639044158505094),(1394,8781695141208057569449),(1395,1058442130840756359),(1397,132506923630768),(1399,10551947455322220896270),(1400,1040455773166624934),(1403,8191327264457341853834),(1404,4827785482278861670450123736801302),(1405,596758131592601412965684822160),(1406,824252201505603735),(1407,968372336846889098),(1409,16175055023),(1413,71939609680754869359984774),(1414,6510297121),(1416,589329282504820461436558229638),(1417,118208238706835),(1419,968361341193633816),(1421,8523422700980582056135),(1423,927828394320977935),(1424,279794095952418218034696757270),(1425,1121523314097250473),(1426,1445686270402904102),(1430,8486511180284925698087),(1431,1860017436120891414),(1433,1035947225669755014),(1434,8892402629997260775591),(1435,13577312602188029493265),(1437,255042247670909137507758366745),(1438,1058468521804365962),(1443,130857656164558),(1444,927828388952268815),(1445,11275583518),(1446,1376320),(1447,96218744422464),(1448,788217355763310656),(1449,1085464278964977830),(1450,87421577379904),(1451,69823103782471361639809159),(1452,601710798849972047855851192454),(1453,8966189605742276296870),(1454,1035945567341568064),(1455,8966189605742343676070),(1456,1071958427885191337),(1457,121510397894802),(1458,833262149740863630),(1459,1080977169931051089),(1460,1099011915781652655),(1463,36574175471427282584936465),(1464,1085494518353567920),(1467,827014676003959742973000204302),(1468,601708380518645410685210747014),(1469,132506050183232),(1470,1058470171071864970),(1471,7932924198398517723281),(1473,16175194339),(1474,1071985919098699951),(1476,1026944424327389329),(1478,711635268088307742),(1479,1008923428546789520),(1480,12987016787981905813536),(1481,1013431425616298014),(1482,13577348635934797389872),(1483,111225640025577860217970735),(1485,16241639454),(1486,53330609184793),(1488,74962256325246109491724454),(1490,8265069165717538734161),(1492,16644374648),(1493,86871821705354),(1495,711635267551420446),(1496,1859752),(1497,15302197415),(1498,125355601223814),(1500,1117010367546597430),(1501,13872496542763753201720),(1502,15101190319),(1505,133603012305031),(1506,1026921882392518791),(1510,15033565217),(1511,1040456870597681302),(1512,8486430102296889712670),(1513,1094501713648107550),(1514,124806986326186),(1515,136904432885943),(1516,2398328957552807952398),(1518,15704850538),(1519,15302221992),(1520,122609975640142),(1521,13825802318),(1522,8486430115490425069607),(1523,136905507012792),(1526,8485749997727039873047),(1527,4665464295148024026030813487562774),(1528,9150620988537844391975),(1529,12322780866295170981919),(1530,11437373169657520111647),(1531,8781447412438468468878),(1532,1441214007527989280),(1534,8265069139324829949967),(1535,23878056036510077672480790),(1536,2398328957001978265617),(1537,131953811923118),(1538,131406874632330),(1539,1441218407722131481),(1540,73451024998008910177943697),(1542,8486466160789045043374),(1544,747804643539490373091471999016),(1545,8412728729038178869447),(1548,1085496716705767594),(1549,1013428677307007121),(1552,1094498968627724434),(1553,1058471271724286111),(1555,1693488165703065656),(1556,1292586423731814425),(1558,1099011914640801967),(1559,299615645461932311582263738393),(1560,1004420375318806606),(1563,1121529913650503862),(1564,1360184397399375886),(1565,122406174417886809864421391),(1566,132506923434160),(1570,125356607864982),(1571,1121524412534620214),(1572,188022327369750),(1574,932341341543014539),(1575,19646815667855576958943249),(1576,108202661326189092844003375),(1577,9187573052623585460403),(1579,824252750724522122),(1580,1040455773166362759),(1581,1589801458478759958),(1583,3210026233041166532633),(1584,279800745413397015364444094489),(1585,86441406191725022686732313),(1586,8781474434036165386382),(1587,1121529913046384852),(1588,8966144541154941845643),(1589,1099007516997329101),(1591,1445717610041507888),(1593,35365286378642323902906374),(1596,1085496718115201192),(1597,15705161806),(1598,133605830647955),(1599,2914878323463230324753),(1600,9150404794861318774800),(1602,1116993322700849286),(1603,125356675096744),(1604,927820692370874383),(1608,131948911779867),(1610,279803768724178326555694850080),(1611,16108044400),(1612,15302197406),(1613,1916995),(1617,963870381855465495),(1618,1094501715393568937),(1619,8966081488009433268358),(1620,8966081491310451245194),(1622,1982698),(1623,10604470407),(1631,1396214294466838550),(1632,133605092925618),(1633,6510321728),(1634,128108406907051),(1637,16644915320),(1638,15705358438),(1639,133605965349032),(1643,131948912320545),(1645,1982488),(1647,1376346),(1648,8854982152514657853465),(1649,1916952),(1651,71939277558301698507194507),(1652,8855473044873370263623),(1653,1117005963795832910),(1654,1982528),(1655,106394622792125094088638496),(1657,1121529913180700840),(1658,75264598406567164418392233),(1659,1094475325906215047),(1660,16242163919),(1661,1022435325195247754),(1667,1080981565830078553),(1668,9150512881256066572303),(1670,132507124932816),(1672,932345738918355079),(1673,1982632),(1674,188030850195478),(1675,1053959968669909081),(1676,133606032556246),(1677,1058446529558601897),(1678,1035945570160394329),(1679,1062978719843737770),(1680,34154552733070276633559054),(1682,8486470648443270488198),(1683,8966171588593846730898),(1686,9664208929),(1687,1916992),(1688,1058442681200550027),(1689,8966135533955687211155),(1691,927808049665204302),(1692,79169199546393),(1693,279798327561762279809043578897),(1694,8412728725739107090592),(1695,69520872399639042279432326),(1696,8191327264458147504329),(1700,999917878961627271),(1703,128649974521889),(1705,1441253592094220313),(1709,1080977166776877137),(1711,15033679905),(1712,16926990787607296603275286),(1715,8855364983771751915550),(1717,1441214007528063023),(1718,15705309280),(1720,886434587192676242981432901662),(1724,1026944424931434711),(1726,1917157),(1728,1080917242319331361),(1729,8486322008206566809616),(1732,8966171557803494293638),(1734,12359755408787904864270),(1735,74960115723710206321147918),(1738,86441110935733452277014553),(1739,708174244735740868142135894048),(1745,91281500151110780208930858),(1748,8855473083357954695207),(1749,72544035498842526474166311),(1752,132506655138007),(1753,128658296324187),(1754,128652524871696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538904 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c0f18b570e59 0x2fe3e581bb179e 0x9ac11f81b90e59 0x1f2c622827b0e62) (w 0x1f3405f8c4481a3 0x1f2c06887d51576 0x1f1c3da83f902ce 0x32b415d8a8d17c2)) (q (w 0x6c06c808f0aea 0x33b401c8b9b19b6 0x25dc02f816f010e 0x60c319405f808e) (w 0xc741b7839f07a2 0xfe407289d108ae 0x1cac3c987c911d2 0x59c54687c70446))) (q (q (w 0x224c03c80730aea 0x17c5f080e50f6a 0x88c02389770576 0x21c0478575195a) (w 0x2e6c66d816702de 0x344a023cced0072 0xfe422b835b0ad6 0x2e6c66d8167195a)) (q (w 0x11c3e88ced0072 0x337a02fc08f0aea 0x8743ea40738ad6 0x26cc22f845b0162) (w 0x292c02f87c700e6 0x2e6c66d81670f96 0x11c3e88ced0072 0x17f4656808f0aea)))) (q (q (q (w 0x59c0a188170c7a 0x33b401c8b9b19b6 0x25dc1b3849e80bf 0x21c036807f0d46) (w 0x13ec01c8b9b02de 0x23c2ba80470fa2 0x2b400640b1995a 0x40c396889303ea)) (q (w 0x39402f87b50216 0x6c0b780870f96 0xe45cd8cdb02ce 0x32b4047857519da) (w 0x39c5e740ad8162 0x1cc1a9847d188a 0x21c3e58a4b088e 0x2e6c66d801b02de))) (q (q (w 0x13ec2828ced0072 0x23c2ba80470fa2 0x6e05680b1195a 0x6c3da80ef00bd) (w 0x23c2ba8cdb0162 0x268a00dc0391736 0x2e1201cc0fb05de 0x90400d40478a22)) (q (w 0x1ce4c28da280bf 0x23e15a81690485 0x1c2c3ec81690d95 0x1f644ed86ca815b) (w 0x2c63e6870b0f7a 0xc5a05fca95114d 0x11a41cc40d1887a 0x341c3ee40d986ae))))) (q (q (q (q (w 0x26244848bf281cf 0x2d9c5d287dc81d7 0x2fe22180be828f 0x54638584c70d4d) (w 0x347a0b7c447021d 0x291c00f417583e2 0x112461841838b0a 0x7ee0c28b7e838f)) (q (w 0xcfa10ec27b1949 0x75c5ef423f86d2 0x91e07a83d28487 0xf7c599425f87f2) (w 0x11bc53f88aa858b 0x14241c08d0d114e 0x14245258c7a859f 0xb44dc42ef8b0e))) (q (q (w 0x9c67b430b805e 0xc5e1fe89ea861b 0x1bfc09f812d0f45 0xc6e07287230f1e) (w 0x238a18ec3fd07a5 0x26ec12183239762 0x1aea192c1d70482 0x17f4147878d134a)) (q (w 0xca62df88171056 0x18c40698c0513c5 0xc9413643318016 0x26aa192c24104d2) (w 0xc9463e847f0946 0x904003833104da 0x9a40eb8bb08663 0x221a1c24104da)))) (q (q (q (w 0x9a40eb8547091e 0x75c5da824104da 0xd0c2a3848f04da 0x1c1a1a1c24104d2) (w 0x31ea1a2c2410b52 0xd7e2c388dd0a26 0xd164dd8345032d 0xd7c1a28133194d)) (q (w 0xcc412081050212 0x43a1a2c5870686 0x161c1a283430662 0x21c15d81e686bf) (w 0x1dfa0f3c47f08f6 0x26143528705189e 0x14641a88379116a 0x15c63484f3010e))) (q (q (w 0x4ac1f2848f0afa 0x33040f389e30a8e 0x39402c805102ba 0x9042c3834505de) (w 0xd0c1af82870246 0x59c07b808683cf 0x192c39286b50a2e 0x48c0f3871f0cda)) (q (w 0x3942c3833105de 0x25e207bc3450686 0x69c53a827b00ae 0x1a6a02bc94710ae) (w 0x21dc02b86fb098e 0xd441bc88b5130a 0x2f7c072810f07ca 0x278c2a38a17091e)))))) (q (q (q (q (q (w 0x7bc23d80870a32 0x65c029805b121e 0xcc407b89bb03d6 0x161c1a282ef0686) (w 0x174c60840578482 0x48c4dd81eb0636 0x20dc449813f00f2 0x1afc2fe8167102e)) (q (w 0x6ec53a826f051a 0x2f8c37f822303a2 0x144c04387af0ef2 0x94c02b84910a2a) (w 0xbbc2c3834301ca 0x1a3c1744057868a 0xff446689eb01ef 0x59c14687b30bfa))) (q (q (w 0x1afc3d0822304f6 0x1ebc3bc8be30dfe 0x144c69341e784de 0x90404381e70a1e) (w 0x1eca0f3cbc30662 0x153413d8167062e 0x2f8c37f86bf0f42 0x80428b8b691166)) (q (w 0x2f0c085826f03ce 0xbbc120834500ae 0x21c202bc3430b0e 0x1fc17c41e7905e) (w 0xbbe592887085d3 0x14c218dc22d1531 0x17c13343438a16 0x1fec02186a8868b)))) (q (q (q (w 0x23b2021c2230442 0xd0a036c22100da 0x9ec1a243438992 0x345c1e8435f8372) (w 0x4a409f43678f7e 0xd9c38487cf0e1a 0xa3c2fe8817119a 0x9bc36686ed02e6)) (q (w 0x8740dd87ff14ea 0xa1c19280e517ba 0xe6c3c38005195a 0x1f6c482851886df) (w 0x15c07f8587066a 0xf6c1f1812b0afe 0x1419287e71842 0x285c2a387350016))) (q (q (w 0x297c1b78cad08f6 0x18207fc2870e6a 0x16dc2e4858d086a 0x100420385d10b9e) (w 0x27ac00c81b10bfe 0x5cc42b89430526 0x15f42aa86ed0086 0x7740f287cf0d9a)) (q (w 0x6ec3ff8a7504de 0x153423d8491043a 0x1e1c07f8a1113c6 0x1ccc3f28253195a) (w 0x7ac04387990fce 0x7441438735007e 0x414008406197ba 0x205c09f870d0266))))) (q (q (q (q (w 0x394318828f0bfa 0x75c36689b902e6 0x32b44dd812304de 0x10c5ff805681ff) (w 0x15f41f1870d02ba 0x151c50b8c210266 0x18c423d801113c6 0x7540dd81db01ca)) (q (w 0x2f0c53a8269034e 0x1e1c5ee86ed01fe 0x32b404380611376 0x6cc5ee40438fce) (w 0x1860218cad14ea 0x3fe656813318d1 0x6c66568bd518f9 0x441868b6517b9))) (q (q (w 0xa1c03080ff0362 0x18602187e7195a 0x2334508839b06cd 0xa3c4f585fd0a9a) (w 0x1ffc36681671a2e 0x9ec38680230f0e 0x2f7462b826f0486 0x26ec07281ef04c6)) (q (w 0x32b40218061064a 0x7dc31840238fce 0x278c23d819b0382 0x21d2021ccad153a) (w 0x32030c16100fe 0x3fe0dd80430912 0x3fc2a3848f17bd 0x2f0c1348a750376)))) (q (q (q (w 0x21fc61040ff995a 0x1841f1805682c3 0x1b943be8703075e 0x11ec4f18a1702c2) (w 0x7bc029808701fe 0x8c2bb81eb050e 0x10c00580e5034e 0x32b45e18a7504d2)) (q (w 0x2ec5c4818880c3 0x11ec3518a17016e 0x7540ec81bb090a 0x31a4006877d010e) (w 0x14402587030f96 0x10c03089bb11de 0x2f0c53a826901ca 0x10e0118577195a))) (q (q (w 0x1c0c3be83bb08c9 0x2de09188ef00c3 0x9ec19480f70f19 0xa3c5a686bb0ef6) (w 0x16fc40b88c70bfa 0x158207bc26f027e 0xff4466882b0e36 0xa3c38985fd0c02)) (q (w 0x2d2c38086fb04f6 0x9bc0ae80f70d66 0x42c0828043195a 0x32b44dd8123016e) (w 0x10c13780230aee 0xc8c4da40f781ca 0x308207fc20d03ba 0x3da07fc0ff1556))))))) (q (q (q (q (q (q (w 0x3fc39a413f850e 0x1c186810b027e 0x10c1308cad000a 0xcc42c340ff81ee) (w 0x113209fc1ef032e 0x26d40f28911069a 0x40c244847b1762 0x4fc0cb85851a66)) (q (w 0x3fc021826103de 0x1a8a0b0c0f7195a 0x30040ee81e3009a 0x1cd43818cdf0efa) (w 0x15dc0c48161010e 0x10c072826f0046 0xa3a026c0f7050e 0x1df402b81618d0e))) (q (q (w 0x1cd426584410e06 0x9bc0118577010e 0x32b414380e50086 0x4dc330418981ee) (w 0x31ec38187cb0efa 0x1340c4813f177a 0x9bc011857702ba 0x10c07b826101ca)) (q (w 0x2f7a026ccad01fe 0x5cc18b40ff8646 0x1ed4671877d0faa 0x17f209bc54d0dca) (w 0x5cc14783fd0d12 0x1ed4671877d0faa 0x28441cd813f8dca 0x15dc0268109026e)))) (q (q (q (w 0x9ec072826f0046 0x10c65680f701fe 0x3de03f85a2809b 0x75c011857719bd) (w 0x32b402680431372 0x10e1b08b0c8047 0x338a026cd4f0f0d 0x1df4372818982e6)) (q (w 0x13602685770363 0x27b20e0c40914ad 0x15442a241d98892 0x90e2868b5e83ef) (w 0xa72131c2a713d1 0x1c692429d8892 0xc8e28789be862f 0x3462194c51515c9))) (q (q (w 0xaa4635434d8912 0xdbe0b385c286c3 0x2662167c443059d 0x15ac63c43799a1a) (w 0xe4e15088a48717 0x17ca1cbc1a3087d 0xaa41c343998346 0xd6628b8358870f)) (q (w 0x245a1cfc4450fc5 0x5ac03643b18882 0xed60b489da80db 0x2c21d3c1a3074d) (w 0x144410940ad815a 0xb416240b183e2 0xc8e2258322858b 0xe4a0b7c44b02dd))))) (q (q (q (q (w 0x5ac69d42a98552 0xf1e2828a868727 0x1bd2063c103018d 0x68c04043db812a) (w 0x26942a685488103 0x32b41b386cd0736 0x31ca1b3c7ff079a 0x2fd42dd85610032)) (q (w 0x16c39a43df8082 0x12c439d44018516 0x1e3411785630f12 0x181c33d828f169e) (w 0x101e1e88633119a 0x109e47c8c050b0d 0x34ba21cc47f1841 0xe6c2a4854d13d6))) (q (q (w 0xff421c8215080e 0x44c0158ce31996 0x109c3c583cd009a 0x8c656828b03de) (w 0x152a089c15901ca 0x44c069888708f6 0xe32089ccad02b2 0x15241cd83d101ea)) (q (w 0x332c1fe8023195a 0x17f42a688cd032e 0xff4697828f13d6 0x7bc0268ce31996) (w 0x26c011878b0516 0x7bc65684270226 0x24343e641138516 0xabc15a8c97083a)))) (q (q (q (w 0x21ac12f8a4d08a6 0x17f430288cd1132 0x34bc1fc8271051e 0x3fc6b68c7b19c6) (w 0x44c222844b157e 0x1340118cad0516 0x70c14382168227 0x53c610847b0336)) (q (w 0x44c09884390266 0x13720a7ccad079a 0x95c12683bd018a 0x3d413a8953023e) (w 0x18cc2fc85b507fa 0x3fa1c6c8cd0cf6 0x70c255821503c2 0x32b400887f30136))) (q (q (w 0x2aac0f08cce880f 0x70c25684ab0136 0x15dc3e587cd11de 0x26a463d82b5080e) (w 0xff41c683d3055e 0x13429a84271996 0xf3409884390266 0x8c55f80f5195a)) (q (w 0x462bb80108387 0x69c10b809b016e 0xa3c2fe88b704b2 0x3d40e18d2f04e2) (w 0x338c21c814f157e 0x32b408981330262 0x2de1e6804d0046 0x15442a48ae113a9)))))) (q (q (q (q (q (w 0x233441583670227 0xa3c5ee85fd0c02 0x1346568d2f04e2 0x8c55f80f5079a) (w 0x53e098857719c6 0x32b409b8a69027d 0x2afc6718d2f04e2 0x23bc00481130046)) (q (w 0x32b4098814f0f96 0x8c55f80f5079a 0x92c469411399c6 0x96468a801d019a) (w 0x16cc1e983d1023e 0x6441fc88b7119a 0x317c6b685fd0c02 0x34bc2228271051e))) (q (q (w 0x1cd4145803f0e72 0x338c55f80f50226 0x13465685350046 0x23ba00ec0b7079a) (w 0x11ea008c1310022 0x12c44a540b78986 0x224447c40cd835a 0x44e1f98ccb195a)) (q (w 0x83a09bc4c31761 0x89c1e886330c0e 0x11ec09b8be704de 0xe6c0898ccb11f2) (w 0xf340268023195a 0x13040a14113803a 0x44c4478cca827f 0x25bc37c4113995a)))) (q (q (q (w 0x70e011878a829f 0x11aa107ca2b1499 0xafa1b3c61b06ea 0x9cc53e42bf8926) (w 0x13437689cd06eb 0x44c6978023157e 0x101e2bb801d006e 0x10e613980fb00c1)) (q (w 0x1a0c24089a50d85 0x9cc4ba82731452 0x74464c443f81f6 0x117e20387cb003a) (w 0x32c40b807b1345 0x67414789750bfa 0x10fa093c12701f6 0x10e4092812708be))) (q (q (w 0x9cc0268cad0a6a 0x44c6978023157e 0x101c3c9801d006e 0x1b92093c4070dca) (w 0x27f46b6419d880e 0xd4221fc35b0706 0xb9c157843f0802 0x1e435181390c52)) (q (w 0x1cac07d82011802 0x191c319812718f6 0x9cc20387931452 0x34bc0118abf0226) (w 0x48c6568535009a 0x7401b819d024a 0x203c156407980ce 0x8bc18c844304c6))))) (q (q (q (q (w 0x85409c86111ada 0x641fa83f707f6 0x22dc5fa83df034e 0x337c0f7828f0bfa) (w 0x1e404385170516 0x1f2439587cb00ce 0x28a4341812718f6 0x9cc2038793033a)) (q (w 0x34bc0118abf0226 0x14d4026801d006e 0x268a00cc123195a 0x2afc089801906ea) (w 0x7401b8d2f0046 0x3ec2038061009a 0x2afc6978273006e 0x66011801d0226))) (q (q (w 0x13423280ed19c5 0x65200ec023157e 0x85407f81ef036a 0x2602030c50b0426) (w 0x1e628489511462 0xfa2089c55b0385 0x15842c383f30942 0x13a093c5490a9a)) (q (w 0xdac1b48d6d073e 0x88c2c184f70a46 0x14f451c8560809f 0x20ac494804f0a9a) (w 0x7c43886010c06 0x144c250808718f6 0x299464b8587110e 0x676656844908f6)))) (q (q (q (w 0x32b44728cc1009a 0x8c00c80150226 0x157c51486828387 0xc642d842138962) (w 0x10141ff80fd0536 0x35b4064849b055a 0x120c17682af0596 0xfbc41382591102)) (q (w 0xfcc45b8813136e 0xa3c4f585fd0c02 0x2c0c03c8087035a 0x4c0838213192e) (w 0x32b44728cc1009a 0x112455f81130ab6 0xdc0118019002a 0x441454079999a))) (q (q (w 0x3945974011832e 0x21c0ac85fd035a 0xa2c0f78053051e 0x333403c80110266) (w 0x112455f8113009a 0xdc0118019002a 0x69c1f284a880f3 0x7ac029844f02b2)) (q (w 0x6bc00881330516 0x20dc415856107e6 0x21c425785fd0c02 0x221c64b808703ce) (w 0x15341d6807914ca 0x11240e185470a96 0x54026801d006e 0x44c65680230032)))))))) (q (q (q (q (q (q (q (w 0x1bb42bb86e48023 0x3f628b8a46803b 0x1842af84b1192d 0x151c62c854d199a) (w 0x8c00c80151556 0x34ba030c007195a 0x7c02740118022 0x144c4948c9718f6)) (q (w 0x12ac30180371706 0x34bc0eb828f1036 0x9bc23d8cad1762 0xf644438ce3010e) (w 0x4dc4838be707ae 0x23e42a8888f08f6 0x1340088abf1996 0x6400a88e51982))) (q (q (w 0x79a008ccad0046 0xf942a684a9095e 0x6740ac804f0a96 0xba42278037034e) (w 0x23946608c970a32 0x297c0f580110246 0x21c63d8587003e 0x32b40118019002a)) (q (w 0x180c49485fd106e 0x1346978113051e 0x153407b8078809f 0x2e0c6668547035a) (w 0x134089804f14ca 0x7ac0058d2f157e 0x8c0438c7b0b0e 0xdac6b6404f995a)))) (q (q (q (w 0x2e0c20784f7192e 0x23e42a889d50cd6 0x7c2c3804f1996 0x21c697804d18f6) (w 0x6400a88e5001a 0x325a027ccad0046 0x215c2c382230a12 0x13c4c88ccd035a)) (q (w 0x1340f58a5f00b6 0x8c55f8019002a 0x48c14580871a5e 0x4409187350022) (w 0x9c461485e0809f 0x31ec01b8ce300fe 0x110422384491ada 0x6400a8087009e))) (q (q (w 0x13e6978023157e 0xf84296857d0a91 0x1614486822f097e 0x29341718b9080b7) (w 0x22642fe890106ca 0xd6c03540798c0a 0x10dc2a6857d08aa 0x332c23d8a0b0a8e)) (q (w 0x1e464b808100b6 0x34bc55f804d01e2 0x48c027828b01fe 0x11046b68585195a) (w 0x1e4c395844718f6 0x112401b81290f92 0x740118019002a 0x22642fe88170022))))) (q (q (q (q (w 0xc6c351405b8c0a 0x19c09e806f04b2 0xa2c07f8abf00b6 0x16146568123009e) (w 0xdc094844718f6 0x8c00c80150892 0x17f445b8011003a 0x1ae1388ce280b7)) (q (w 0x1e66978023157e 0x13403c805b051d 0x1534616405b9a5e 0x332c08983f313d6) (w 0xa2c0f7805b084e 0x32b402780110246 0x161a03cc04d1a5e 0x20ac6a48061041a))) (q (q (w 0x332c089828f0c02 0x48c14581ef084e 0x134697804f0022 0x6400a8cad00f2) (w 0x11ea030c05b0046 0x65c1d6854b024e 0xa3c300882b00c2 0x16c2138ccb0226)) (q (w 0x34bc027828b03de 0x8c00c8015009a 0x460088123195a 0x13621a84330c75) (w 0x12343f7801f0b05 0x3941e0404f891e 0x8a02dc26904ce 0x2f4448940238482)))) (q (q (q (w 0x1c04389870f0e16 0x2cf45a3800c80c3 0x1c4355400d8b0a 0x206259801a80f3) (w 0x172078c3f913fd 0x1c4a02ec313050a 0x1c3a07bc7051426 0x1c145c880f70af6)) (q (w 0x1bec6a98be681ef 0x15ec387836d095e 0x191c303866b09ee 0x1bea07fc6411252) (w 0x181c07f8713180e 0x10c437f80f70c8e 0x60c38187050daa 0x110438284471386))) (q (q (w 0x16f207bc4490d66 0xab207fcb7d12b6 0xf3c28088791982 0x6dc29682c905aa) (w 0x161425f822f121a 0x14bc662852a8227 0x49e19384fd06a6 0x289209ec10d07d9)) (q (w 0x2cd425341af8b0a 0x161428086d7097e 0x10141078d2e8387 0x325c63d8abf04ea) (w 0x2c42106cce31996 0x6bc00682ad01fe 0x246c55984470b0a 0x111c10641af8482)))))) (q (q (q (q (q (w 0x70c156420f8482 0x2acc0d7820f1546 0x6be22489c31236 0x6bc48d88110dad) (w 0xca40f08adc835f 0x83e48d86d68387 0x11240438d5f1311 0x7bc0e142158882)) (q (w 0x95c2fb88db042a 0x83c40887e104ea 0x1d9c39786c501da 0x111c0d787050f4a) (w 0x90411d84410892 0x6f436b41af848a 0x161416a84ad1236 0x76c5d941af835e))) (q (q (w 0x152c1f084a5095a 0x6be48d8585035e 0x83e1d682450a95 0x28e003800b0145) (w 0x32a094c1290db5 0xa0464340cb8492 0x1f8440f8a9a842b 0x53c38942e38fba)) (q (w 0x1e2413988028627 0x2eec389431b8ee2 0x2eec3d943298e16 0x2eec3ea43538f56) (w 0x49c1e3436d8f9a 0xdd613c883c824f 0x7dc67983d713a9 0x111c29a804f0aa2)))) (q (q (q (w 0x1e3409d86d28783 0x1eaa09dc7751006 0x2a021e3c36b12d2 0xf3e3ae86bb1692) (w 0xf1c2fe88b70ead 0x218c09d83cf051e 0x3fc043878b01ee 0x14d40278585024e)) (q (w 0x27cc2a3823b088e 0x160c27b81af0782 0x11040c184491abe 0x2afc03f825c8277) (w 0xf1e1e78ce318f6 0x338c55f80ed12e9 0x1e2c07b8d2f079f 0x4ec22084491abe))) (q (q (w 0xf042a389f30476 0x1445fb8a848277 0x421ebc28b026a 0x20241a943df81fe) (w 0x20ac44c8cef10e6 0xf8614786010c0a 0x1e2425e8365053d 0xf843be87791692)) (q (w 0x4409384ed0606 0x1e2c2a6857d10c6 0x13bc00843e19abe 0x21c2be83e103d6) (w 0x11242c280f707be 0x111c29a804f0882 0x1e220d7c1af0782 0x1e143c686bb185e))))) (q (q (q (q (w 0x2dba1efc77f0ef2 0x1acc387869504ea 0x1c1438586f90e26 0x4ec2a081ae87c3) (w 0x6bc42989b8835f 0x4ee1f1813b0a82 0x140430782f10729 0x30220d7c52d0a62)) (q (w 0x13bc1e343958b0a 0xa0c2be80f71abe 0x8ec22084470b0a 0xf8e043878b0892) (w 0x1e3435d8cc30165 0x357c3c58863079e 0x11242c280ff01ee 0x152c11d84470882))) (q (q (w 0xf044f185450a9a 0x15142a583e30276 0x2ce09d83c113c6 0x4209dc3a50e25) (w 0x13c05986d7001a 0x2ec4006c4470a6a 0x2ce1b786c4809f 0x33ec136808b0421)) (q (w 0x342c281b318ca 0x2b6a045c04f045a 0x23c21e0c22d0b0a 0x13c11683cf8b0a) (w 0x1c14481870e87c7 0xd9437043e58dfe 0x114c6ad88730862 0x20ac31e82e308ae)))) (q (q (q (w 0xf940a085bf102e 0xa8416c83ed07e6 0x15f44798303062a 0x357c0918bab0a9a) (w 0x21e40338a430a92 0x2f9c57580b103e2 0x111c1f181d703b6 0x22c23c84490882)) (q (w 0x341e081a1075a 0x22e027822d1a62 0x1c4a0d0c40b05bd 0xb6637d831306ee) (w 0x19ac0d089d3147d 0x8ac16c82df8aa2 0x1c2c34a8d670e1e 0x60c22387050df6))) (q (q (w 0x3423c804f0912 0xc4e220844910ee 0x34244818305bd 0x69c17f42df809e) (w 0x1a6435786a71902 0x1cfc10c822b0422 0xa7e20f829e85ff 0x1aac03784f90842)) (q (w 0xbfc3ee87af0fa2 0x1bc14f84f885ff 0x1df43bc869b097a 0x13dc27282ff0efe) (w 0x84a14fc4790b06 0x1abc35386ab1902 0xd4c2108a208427 0xb8c22a878b06da))))))) (q (q (q (q (q (q (w 0x181440b882b1132 0x8ac14885fd0c02 0x1f4443984f88457 0x84c11587dd0f5e) (w 0x1a6c66184f88427 0x84c3bf877d0ef2 0x161416f829f0a9a 0x3423c8183088e)) (q (w 0xc4c220844910ee 0x77453a42138116 0x1f52115c1b31a36 0xa7e3e686c306ea) (w 0x111c0a3822b0425 0x22e220808b009e 0x2baa109c1f116a5 0x22c117821303b6))) (q (q (w 0x2cb41ae408b809e 0x84e3d287670d8a 0x1eac3bc806d0d3d 0x1f4353406d8ec2) (w 0x31fc30086990d5e 0x3b445c407d851e 0x1e1435d878d035a 0x1e2c036807d0eba)) (q (w 0x1bfc03e86fa80db 0x357c57d81eb00da 0x183c2b5406d8f16 0x25ac2a6855500da) (w 0x60c2238aeb095e 0x3423c804f0912 0x112404580870882 0x1f60f28a7480db)))) (q (q (q (w 0x1b40278aeb03b6 0x77423c875080db 0x2fb4561883e85ff 0xc4e6c7891517e2) (w 0x1d7435d80ed17dd 0x1e2c6af82130626 0x1c2c0d68d8e8627 0x153418986f90df6)) (q (w 0x8cc58f82ff12d6 0x60c223806d0432 0x11040068479009e 0xb7c224808b010e) (w 0x14bc0f0852a80db 0xd6c2b542ff8b0a 0x1d9a036c04f00da 0x1dfc3ee82230166))) (q (q (w 0x2ff438240b38e0a 0x1ecc6758aba8627 0xc563d587af0d7e 0x359c387822305b1) (w 0x185216cc7050e16 0xd9414f8c950842 0xa7c53e8d96853f 0xf7c16c8213062a)) (q (w 0x11e422382df0f16 0x22c6af8087001a 0x84e03684490882 0x50407281230649) (w 0x200c13c8a7d1312 0x16a16cc07f0d9e 0x88c14f826f0482 0x111c18a807f05b2))))) (q (q (q (q (w 0x110402484491abe 0xc4c12082f880b7 0x11e4223805b0fba 0x1240368d5f001a) (w 0x22c04384410426 0x1c4a02dc2df0892 0x359c38786b306ea 0xb7c02d87050e16)) (q (w 0x357c0068479088e 0x1104109804900da 0x16e224808b010e 0x16c23d81bb1371) (w 0x12aa036c04f001a 0x1b41f3807d80fa 0x11ec02785850376 0x4fa036c00d00b6))) (q (q (w 0x1e2435d80ed060e 0x11042248d5e8117 0x83408e87a4827f 0x16c09f806d0892) (w 0x4208ec4470882 0x11ec0db822d072a 0x474006804f00b6 0x2c8c1ee8906823b)) (q (w 0x11ec027811d0986 0x1e1a08ec00d00b6 0x1bec3ae877d0116 0x88c1b78ce28117) (w 0x1d941d08b76827f 0xd9407b8223027e 0x357c059808b088e 0x16c64b84490882)))) (q (q (q (w 0x22e036811d010e 0x1ebc35f822306dd 0x22c37f87610ef2 0x474043806d088e) (w 0x1fc07b408b8892 0x1eba059c44718f6 0x22a09fc70f00fe 0x16c08e80870166)) (q (w 0xa0c032805c8117 0xb5429f8879049e 0x16140ea84ab0022 0x111c0528183097e) (w 0x122404581130892 0x13c02d800d08f6 0x150c122813c80bb 0x12ac5b881bd0022))) (q (q (w 0x2e3c28081af055a 0x161402e85310a5a 0x110422484bf088e 0x11ec244808b00da) (w 0x176006804f00b6 0x33043c5823b078d 0xe4448582ad0342 0x111c07b805d0466)) (q (w 0x44c6af808700da 0x3423d84890116 0x1124220804f00b6 0x13e2ec8142801b) (w 0x266a02dc22f0dad 0x1764628905049e 0x12bc25884a91999 0x20ac12a8563034e)))))) (q (q (q (q (q (w 0xa3c4458601116e 0x11bc3c58ccb02b6 0xcb41f9840f07b2 0x2a3c2c18d2f149e) (w 0x325c55f80110476 0x145c5308a6680cb 0x1b643c1827502e6 0x7046718a550346)) (q (w 0xfcc1ec84631336 0x7421e8c97157e 0x6b45788ccc80db 0x306c6da408b834e) (w 0x740ad81b102ee 0x15b466540a59a5e 0x29417782bd04de 0x4411d8d2f0446))) (q (q (w 0x15042a1806d0116 0x2afc008801f001a 0xfa2036cc970046 0x222c69740a59826) (w 0x441208abf04ea 0x17403240b38036 0x4400682410a82 0x15344f5405d8036)) (q (w 0x34bc0ce805d0a8a 0x22dc12b80ed006e 0xfcc11d815b0166 0x2afc67182750812) (w 0x332c00d80110482 0x27aa032cd79081e 0x160c2a68d2f1a72 0x1942378b89065a)))) (q (q (q (w 0xfcc0068d791336 0x2afc67182750812 0x332c00d80110482 0x14240364065881e) (w 0x294161808714aa 0x10ec45580fd116a 0x6c006801f087a 0x25d2036cd7d00ca)) (q (w 0x332c1f5827301ca 0x160c33585411a5e 0x56c1208abf0476 0x44006806d08da) (w 0x2966be80650036 0xab451b8a6504c5 0xd9c23583e905e2 0x150c02e40b3801a))) (q (q (w 0x29419680b30752 0x34032806d08d6 0x1766be801b0022 0x1960d68db3126d) (w 0xa3c2fe88b704aa 0xacc0438ccb04e6 0x2a8c69780431606 0x15042a182ad151e)) (q (w 0x2afc006823b0752 0x35f400d80110482 0x25d2036c05d1ada 0x34bc02180a584e6) (w 0x441208abf0476 0x241c66580b38036 0x39402e8d6d05ea 0x3403683e907d6))))) (q (q (q (q (w 0x12842c340f78036 0x3dc1568ab308f6 0x6c006806d07d2 0x394059406d9afa) (w 0x19ac2a08ccb07d6 0x6c008800d0b06 0x31ea07bc05d1ada 0x221c289808706d6)) (q (w 0x1746b6801b001a 0x146404580868227 0x6c0088241157e 0x47407e820c823b) (w 0x150c45b88810226 0x39414783eb0bfa 0x275466580b304e6 0x13dc280857d192e))) (q (q (w 0x161c02186d701ee 0x2afc006823b1a5e 0x35f400d80110482 0x1b6036805d1ada) (w 0x2ce23d85430c85 0xd6207bc693042d 0x7bc43c809f05a2 0x44006824501ee)) (q (w 0x3f400f40f78036 0x342c341138036 0x1734665413d8036 0x34bc177827304de) (w 0x441208abf0476 0x142464b8113010e 0x6c036801f027a 0x44e02e8d6d0086)))) (q (q (q (w 0x22c043851701ed 0x7c0598113034e 0x441208abf00da 0x187c671406d8036) (w 0x6c0088241157e 0xfcc52686470c0e 0x1746b68c7b00da 0x2ce64b8d2f0117)) (q (w 0x1746b680430a16 0x9040328abe81ef 0x2ca032c01b0022 0x21c021806514ca) (w 0x35b400d800d01ee 0x472032c13d00ba 0x144c28b850908f6 0xbba032c13d00ca))) (q (q (w 0x8ec697804300d6 0x6c0088241157e 0x1ae032805d1ada 0x22c059c517010d) (w 0x35b4697804300d6 0x222a035cc9700ba 0x2204139808b916e 0x332c208817881ef)) (q (w 0x7c0218d2f01ee 0x1ac5c185091566 0x441208abf0476 0x1b402e8d6d0036) (w 0x6c006858700ca 0xde4206846a8087 0x1ae215896a80cb 0x1eba036c0f50d95))))))))) (q (q (q (q (q (q (q (q (w 0x1444043411399d2 0x114c6c08450823b 0xf44036876c82ef 0xd943bc406d8ce6) (w 0x8bc1a141798f12 0x676374862e8307 0xd943d58b950f65 0x236433941a18a46)) (q (w 0x1d5405e41a3949a 0x1e143c48a150eba 0x1c4a0d7c78b0f1a 0x4420d8c6b304f2) (w 0x1424161895119ce 0x6de5e189aa8223 0x3820e0c22d1695 0x89445141ef9772))) (q (q (w 0x141ac420d80e2 0x8965c486908427 0x15a2119c01f0035 0xe94385429f80aa) (w 0xe5c11584d5010e 0x1c4c1fe843d0876 0x57435986fb0732 0xdc22284410e02)) (q (w 0xe341e942b3888a 0x89c359870107fa 0x133448342c38df2 0x13545e882c285b3) (w 0xb6438982b3006e 0x1c0429a815d08b2 0x11145c984430882 0x110400d834d199e)))) (q (q (q (w 0x6c1a68cce8567 0x275216cc4410587 0x34c4dc42df8aa2 0xbbe50881bb075e) (w 0x317a178c23b0021 0x2afc189cce30476 0x5741a1cd2f0022 0x11ec1778445002a)) (q (w 0xb64220843b1436 0x30321a6c57f0036 0x8ac2bf8a1105de 0xb6400d843b0882) (w 0xff459d42ef869a 0xd3426a801a86a7 0x232c1478b5c86bb 0x1e321b3c60507fa))) (q (q (w 0x181400a8367051e 0xdae14786ba86cf 0x13c2027cc63009d 0x16f40f88581053e) (w 0x21c43881ae853f 0xdac1b38c91053e 0x6be3c580150c0a 0x236c4c4829f010d)) (q (w 0xbbc113835d035e 0xb7c1a6856b05c2 0x161400d82b305b2 0x116422d84410886) (w 0x6a0d7c44502ba 0x26cc17f429f8a6a 0x23144cf82de8567 0x319404342d9835e))))) (q (q (q (q (w 0x19c3ae8b490d36 0x19ac27f82d885df 0x27dc1cb42d9835e 0x9c43be42ff89f6) (w 0xb7c0af434d8d86 0xd9e4628c9886bb 0x6bc462835d0035 0x6c16c834286bb)) (q (w 0x110413d801502ba 0x4dc23d42d9888a 0x15446338be706e6 0x6c0d788c50882) (w 0xd9c1ae841305b2 0xc0209bc1af088a 0xe3c01d80b908c2 0x8ec07d80a48077))) (q (q (w 0x4455f8ccb002a 0x574052c0370046 0xd9c00d82ff0173 0x110409b8445035e) (w 0xbbe51082ee85b3 0xd9c17f82d91a5d 0xb6622281af0036 0xb6415385010565)) (q (w 0x11140d78367118a 0xb5e18582d68567 0x1c3a03ec1bb00f9 0x7c40e589890652) (w 0x205c41589bb0046 0x132c2fe86011756 0x6ee072826f051e 0x205c409898900c1)))) (q (q (q (w 0x67c34588ca85b3 0x1cdc13b81131922 0x1f04387879b0fd2 0xa3c1488bf91006) (w 0x6cc0e582d90bfa 0x1f40dd8267034e 0x90442a80e505ae 0x110422184450b0a)) (q (w 0x67e18c82a105c2 0x6ce09b878b051d 0x21e403388390515 0x6d430680b103e2) (w 0x4a40a041b583aa 0x1fc094c0fb1946 0x2940da81cb05b2 0x17f440b881300c2))) (q (q (w 0xa8417081a70366 0x160c2a6819f002a 0x6c22281af06ce 0xacc2218441026e) (w 0x54094898880c3 0x2fe418d412980fe 0x2eec38541b5851e 0x4a4389870f029e)) (q (w 0x17f430088171056 0x8b4051414f836a 0x7c429f821107ae 0x21c052886702ea) (w 0x110c2c28061029e 0x160c2a6819f05c2 0x11140d783670566 0x18622081370036)))))) (q (q (q (q (q (w 0x110422281650149 0x4a416680a48147 0x72c0da85fd102e 0x23140cf80610146) (w 0x160c2a682a105c2 0x6c0d783670566 0x5742228441026e 0x11140ae4061888a)) (q (w 0x273417781408147 0x108c3a740a58df6 0x3945ae8b4917e6 0x8ac42a807d0396) (w 0x110c2c2824105ae 0x111437d84410ef6 0x108c01c41758efa 0x272c50a419f8682))) (q (q (w 0x2d242ea41bb855e 0x6ec0cf81cb80ce 0x170444f81750eba 0x1b740518d2f014a) (w 0x1dec37d877d097a 0x1104221858500c2 0xd9c00d8137118a 0xacc1708445035e)) (q (w 0x2e469740618542 0x4dc220806109fe 0xb9a030c4450036 0x49409c8633056e) (w 0x328c13984391452 0x1cac3da87030eca 0xba404340a38f26 0x189c05182410456)))) (q (q (q (w 0xeec37285790b8e 0x14d438187d50fa2 0x32bc08740a389ae 0x284427280d31376) (w 0x111412089f310aa 0x2e5c38541258882 0x4a4389870f17a6 0x17f430188171252)) (q (w 0x2f446b84129836a 0x2bbc4d186da8273 0x1c3c09c8712836b 0x4e640b8813036a) (w 0x19c09c85fd0365 0x59407f85bd08ea 0x23142c28129010e 0x110c05184d709ee))) (q (q (w 0x140c092801505c2 0xd9c159857d00c2 0x4dc00d8445035e 0x496222815d0882) (w 0x110409b80b90035 0xba435540b9888a 0xc340f2803b0236 0x53c63f8bc30616)) (q (w 0x2b34145808703d6 0x11040028caf00c6 0x46e22182e1088a 0xec2fe883700e5) (w 0x110c13781e5051e 0xec4c14073888a 0x29d40d381db10ae 0x18c05481eb00e6))))) (q (q (q (q (w 0x21c08784cb0c62 0x1104221822b10aa 0x19c09c403b888a 0xa3c04385fd0b7a) (w 0xec00a878b029e 0x46c16e82e1088a 0x14fc05184430882 0x2e433e847508f2)) (q (w 0x27dc2a6815d055a 0x110c2c281250b06 0x6c09b88c50882 0xb8422281af06ce) (w 0x20d201dc0610566 0x1ce1578a15098a 0x1cc35d80ef0639 0x34bc05285bf118e))) (q (q (w 0x110c2c2815d055a 0x11040d788c50ef6 0x111437d877d097a 0x67c3ae40738dba) (w 0x2942e0889f02ea 0x1bec220877b0b0a 0x111422181cb0efa 0xa8c13181bb02ba)) (q (w 0x1e3425e86dd00e6 0x18401d86fb0efa 0x11141b382b305c2 0x6bc46284410886) (w 0x80a01dc01b026e 0xa24008406186d2 0x28e5d7871280e7 0x1b4a052c2790db9)))) (q (q (q (w 0x345bc40a982e6 0x29435840b9800e 0xb7c33b815e814b 0x46e23c8c7c81df) (w 0xb2453d8af71589 0x4962868479001a 0x1ac4362817b0d75 0x4de0b986e68253)) (q (w 0x85c571802f0425 0x258a09cc44b0142 0x31440f5898508ea 0x16844c7820b0412) (w 0x53e0d686230c3a 0xcfc3c4835b069d 0x2ac100814f047e 0x2d6a0a7cd2f056a))) (q (q (w 0x53c34d41658a1a 0x1bdc27f866a829f 0xda42f484b10f1a 0x1d743c48985035a) (w 0x135c033830d16f6 0x9c0b287850f06 0x26c043800711d6 0x27400f80890d36)) (q (w 0x2a4c014802507de 0xd1c61e41758892 0x26e43ae419f90da 0x5d43bd814f035f) (w 0x26c04488eb010e 0x1e14012800700ce 0x53e013802902ca 0xec3bf83b50d75))))))) (q (q (q (q (q (q (w 0x1dec3be814f0df6 0x175c00081ec82eb 0x74c0fc85910b26 0x96c12c82090492) (w 0x16fc2e0859b0bca 0x9242cf4001828a 0x166c46d8259028a 0x82c11485e30bce)) (q (w 0x12f400041b3835a 0x1d7407d81ad0366 0x135c29a8067061a 0x4c38e87770f02) (w 0x1dec3be814f0df6 0x9c01481650f0a 0x60ba8529010e 0x5d6000800d0a51))) (q (q (w 0x17dc46d84bd0289 0x6b44a680ed04b2 0x21c0d786bb0efa 0x1bec3c2806702ea) (w 0x941f7840f029e 0xa40b28001001a 0x12f43be4145804e 0x67a0d7c14f0df6)) (q (w 0x17040bc85e51872 0x1bec033814113e2 0xfbc1f98a93029e 0x5143bf800d004a) (w 0x1d740d68001003e 0xa40b28785061a 0x6bc0ba8087004e 0x67e0a781451abe)))) (q (q (q (w 0xdc44f08a1f0f11 0x7b20d7c78306b6 0x1684105820903f2 0x4bc09686470bba) (w 0x6b40d789f108ae 0x1a6c43b830d0eba 0x5d4043819f011a 0xfbc1f981450efe)) (q (w 0x19c3be8001001a 0x4c38e877709ae 0x53c37d8785004a 0x6013802902ca) (w 0x6a096c8791599 0x5ac348412f801a 0x2b7c53d82ac828b 0x5d62898a18829f))) (q (q (w 0x67e0ad8d111abd 0x6a024c4430091 0x21c02481af80ae 0x27c33141b3866a) (w 0x6ce38f81b3036b 0x34ba0ddc5131409 0xcd40d741b38366 0x56c68888768397)) (q (w 0x1fe44fe87d883a7 0xed435241f98f7a 0x1a8435186950d22 0x8e011801a8407) (w 0x122c0d2807d0429 0x161416981750376 0x5960b2801a834b 0x6ee01181c505a6))))) (q (q (q (q (w 0xa94109c35f0011 0x80c263813a842b 0x1394296898302a2 0x4ee1d5808703d6) (w 0x4ec0a8c1351375 0x14140885501ca 0x1c1208c210b0a 0x6ec5e182151266)) (q (w 0x110c0e98023036a 0x1c0d981cb0896 0x138c163413b800a 0x134c267892306fa) (w 0x4ec0f289331842 0x6c1868bc30482 0x8c0da81bb042a 0x1c0e585850886))) (q (q (w 0xd4427581508277 0xc2c0468007000a 0x54619a80570896 0x6d63f08a610fb9) (w 0x1c3c3e083b50fa1 0x191c303887106d6 0xe1405681b508ae 0xeac23d815106b6)) (q (w 0x110c1378c21033e 0x15c5e182410896 0x4ec00280070366 0x54600d8335010e) (w 0xe141b1807d0035 0x54416981750a26 0x5940d2407d8276 0x714169807d125a)))) (q (q (q (w 0x1f609d808d02a2 0x1f40df8ae70045 0x2f0c00d407d8276 0x1f6109807c811b) (w 0x122424789f30035 0x15c67c407d80fa 0x1f619a807d088e 0x4ee302835b12c9)) (q (w 0x9e41fe882d10e1 0x5d622382ba82a3 0x67e06b80d30649 0x69612089e31842) (w 0x239406788551931 0xed438941b38482 0x1f8436981b58faa 0x277c36241bb8f8a))) (q (q (w 0x6c413c80a50d86 0x15441d581bb13d6 0x21c0248d5f0a9a 0x6cc1928acd01ca) (w 0x44221844b1422 0xcd402b800d0482 0x1d44d54049833e 0x1240cd81f502de)) (q (w 0x239400881a508f2 0xcd402b8241001a 0x34fa024c01b00fa 0x21c203ac0050132) (w 0x288c0a3407d8796 0x350451b409986b6 0x1b144a587e0814b 0x10142c4416f8ece)))))) (q (q (q (q (q (w 0xf4a0cdc18104f2 0x9620cfc2b507ee 0xff412341b384ea 0x110c17984708377) (w 0x13e1bf804e837f 0x1c7a0e2c50d16b1 0x1afa0e5c10b0206 0x11ba0e9c043151a)) (q (w 0x26dc0ad86690d1a 0x1ae43c581ad14c2 0x79635d86d30962 0x1a0423789290d19) (w 0x12c4530856302b6 0x15742a683608407 0x51435942138d06 0x56c237829d1712))) (q (q (w 0x9bc10986070522 0x21c11181e50406 0x266c1f984410a52 0x1b4c25884090d92) (w 0x74c19a801f081e 0x15620a2c6cb0d76 0x102420681450d92 0x13f40324145881e)) (q (w 0x1b3c28289b30552 0x266c2078441028a 0x2372032c4090d92 0x19602180650882) (w 0x11ac48283a90149 0x1ad20a2c4410c36 0x142442e81150222 0x22ac21d8467003e)))) (q (q (q (w 0x1b2440c8db1028a 0x44600d80650882 0x6a0a2c5110085 0x14a402141d983b2) (w 0x11cc11f41e58882 0xabc16886bf00e2 0x11041f786bb0446 0x1adc03281110d9e)) (q (w 0x4c435a86b103ca 0x1940ec4203962e 0x7646a486b483b3 0x194220820302b2) (w 0x2c4c35a41d9962e 0x76434881851516 0x166c65f41d98882 0x80e10485e30516))) (q (q (w 0x84e35c86cb035a 0x8564958ad10085 0x14c07281090426 0x5540a9806700aa) (w 0x79435b82230882 0x2c08886cf0d76 0x1b2a109c1d90266 0x1ae435d821511da)) (q (w 0x56c114c6bb0446 0x165c3118304845b 0x14c35f8369045a 0x19c02a814b012e) (w 0x4cc00586bb0446 0x1c40e9409782b6 0x2c08886cf0452 0x74e18880428297))))) (q (q (q (q (w 0x1afc1b480710bd9 0x88c0a5830303a6 0x1ac408886cf0d76 0x52c0fa80428297) (w 0x84c0ad80970e12 0x14099899d0d22 0x1940f286b703b2 0x34204bc1110d9e)) (q (w 0x61c0028aaf151a 0x263469e8057021a 0x7c19a837b022a 0x1b2421e88ab0036) (w 0x34604b80650882 0x15c66083a9046d 0x25c3648335116a 0x19422080d108d6))) (q (q (w 0x33041c9822480af 0x1b241f5823701ca 0x1acc35d81110d9e 0x1afc220846b012e) (w 0x344077878b00ae 0x2e240c3405780ca 0x1b2402b83a9021b 0x1104235846d012e)) (q (w 0x43202bc06501a2 0x1b2402b82411982 0x194236846b012e 0x15e00d844101a2) (w 0x13ec2cc89bd0831 0x25e49d801a80cb 0x1c3c38980cd0e15 0x5ba068c6b30df2)))) (q (q (q (w 0x2cb43ec87dd0962 0xed43b2410d8fc2 0x1b3c07a87708223 0x44608886f8822b) (w 0x15a0a5c2430035 0x7da0b7c22701da 0x6a0e9cbe7016e 0xe6c23a81d98a96)) (q (w 0x84e01d858683cb 0x28d2112c88f0035 0x8b632c82298476 0x161a00fc01f0cd5) (w 0xda4106423789d2 0x35415d8010841b 0x15f41a588f2847f 0x1242a4811b15c6))) (q (q (w 0x35c003801b0022 0x6a06ac23f01aa 0x27c33f80d51486 0x27e5d4897b189a) (w 0x1cfc27b88f31995 0x1e34401816b06d2 0x15410c805b0d5e 0x1ecc10b8211010a)) (q (w 0xf6c389828b013e 0x3fc665405b8fe2 0x27c072898b0a86 0xeca042c00d000a) (w 0x2143e240d59182 0x1ecc0b580d501f6 0xf6c389828b0476 0x1abc0d387750fe2)))))))) (q (q (q (q (q (w 0x140e681d5123a 0x1e3404f805b1376 0x16c2888cca80b7 0x1e343c5897280b7) (w 0x1dd438986d301da 0x216145823b1376 0x564072878b12e9 0x1e3404d803d0b0a)) (q (w 0x1614516409f8eea 0x26c5d4803d013e 0x8ec02d8879010a 0x85a01ec9bb0516) (w 0xf400d405b9326 0x4443c8cac807b 0x6a005c00b000e 0x12422640858172))) (q (q (w 0x127204fc03b001a 0x2e6006877b0076 0x1d7405c89dd0ef9 0x1bec01d877f013e) (w 0x27e006877b0dba 0x2e600684bf199d 0x3ba06ac1d50ca5 0x35e0068c6715b2)) (q (w 0x338c25580f50ed5 0x130c1f9826f03ae 0x2afc5d882df03a6 0x8ec2c280d70a86) (w 0x340088241002a 0x3423d80d6801b 0x35e0d28014801b 0x1eba08dc2b10679)))) (q (q (q (w 0x23ec00d407980f2 0x71c07a86be83a7 0x85e5c68712838f 0x6a11fc5470035) (w 0x11e400d42418a92 0x91e2a1801a8487 0x6a124c5510035 0xeb400d42778752)) (q (w 0x916122801a8513 0x6a148c90f0035 0x26e400d429d8cd6 0x98e131801a854b) (w 0x6a154cab30035 0x29c400d42b1906a 0x5e00b801a8567 0x6a15bc6250035))) (q (q (w 0x2b6400d42c79436 0x4ae095801a8593 0x6a166c8f90035 0x1c5400d42d197ce) (w 0xb5e61b801a85a7 0x6a16ccad10035 0x33d400d42dd9952 0xbbe4d5801a85cf)) (q (w 0x6a180ccc10035 0x26dc00d430598d2 0xc46629801a8617 0x6a18ccd890035) (w 0x87400d40f381e6 0xc764dd801a843b 0x6a1a1cc670035 0x241c00d41f783ee))))) (q (q (q (q (w 0xae615c801a868f 0x6a192c3250035 0xc3400d43318662 0x57e0af801a861b) (w 0x6a17fc2ff0035 0x83c00d42df85be 0x6de0db801a841f 0x6a115c22b0035)) (q (w 0x53c00d4125824a 0x6000801a829f 0x6a077c0ef0035 0x69400d412d825a) (w 0x7160e2801a834b 0x6a00fc01f0035 0x2e400d409f813e 0x36006801a8173))) (q (q (w 0x21a200dc0d70035 0x11241f740d783fa 0xd3e224858683fb 0x106c1ec82fd0061) (w 0x5141a74031956e 0x36c1e480e2828b 0x404122828907d6 0x7cc19b40db8892)) (q (w 0x2562888005012a 0x27fa071c1810251 0x144c16241f386ca 0x112c0a682f30e82) (w 0x318c1fc8844829b 0x1b6c0b9875c858b 0xc1c2ab42f38d72 0x1e3405486f2860f)))) (q (q (q (w 0x32412685928153 0x8ca1a7c25504b2 0x2c2a1a8c12f0576 0x4da1aec0051636) (w 0x2e743bf41378302 0x34ba09bc129026e 0x2d5418e40018002 0x15416c8d2e8303)) (q (w 0xd8e000871f00a6 0x262c3c683111a5d 0x112425880e50516 0x6b43bd82c10406) (w 0x1d741b18785041a 0x14c34d89850302 0x438f8b550106 0x2d444758743066a))) (q (w 0x31ba000c0670a36 0x1be20c0cbf90446 0x112454543638896 0xdae139828e86cf) (w 0xb1a1b6c0bb0315 0xaae155848f0912 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,716152614698229824),(1,14794586003383372562438),(4,15302197383),(5,1917075),(6,16712024287),(7,9187564045425471750222),(8,1917106),(10,14362787926),(11,1058461374576181294),(12,15704932439),(13,15168356438),(14,1916956),(15,136905037111502),(16,126455515504777),(17,1917111),(24,41210611678794579635670724826560053383),(27,15704768542),(28,26297162157928485549760526),(29,1843423),(30,9150620984692910014584),(33,1917143),(34,11437274089914821189654),(35,129207784521903),(36,1695927),(38,122407429003680743806222365),(39,8782865241279963390287235317440534),(43,15101255704),(45,589326562015875426606711423111),(46,15705317591),(47,1499315),(48,13577312604387052888081),(50,1117025214511390934),(52,1008927827130237128),(53,134156593750109),(54,103371643899028217363316815),(57,15704875163),(58,1035941725963935883),(60,8855364976076176875535),(62,279803768576604373966018437152),(64,1121528264047132839),(66,1035946125620854931),(67,1425454),(69,170978420654112),(70,12349530247),(71,255044967790932804961032200217),(74,8671005642625087955083),(75,136904970092726),(76,75264487699076176057335889),(79,14966571072),(81,1116979574979878942),(82,69521425955105635693109454),(83,117659959279767),(84,16643981345),(86,1035951073960116326),(88,129204428857486),(89,16040714286),(91,1121524965713928361),(92,1085495618804941023),(94,299615645461810701747874029590),(95,1121521666642010272),(97,708186330525489717430808944659),(99,69521425950597086451187859),(101,34456821085967879258587142),(102,36574175471421784959868953),(104,614090803521047510006280609822),(106,1085494517749325991),(107,91277921235013572783104045),(108,4868367631438490550652086755917966),(109,118208171557011),(111,131953677688944),(112,931005871429744064899861381174),(113,123151812403233),(115,1080987070233444441),(116,8356949515742184425547805761994777),(117,23879015370789649801011222),(119,2040024),(120,240186664709775268365698596889),(121,1121528264047075497),(123,4464404830053416091680),(126,14430101679),(127,8781708649256818434217),(134,614090803521236674385374011439),(136,6715326464903554187289),(137,8855473096552094556231),(138,1080963973643952151),(139,12986944724889504055321),(141,454633859402235799525011484646539853447182),(142,16040943662),(146,1058472920455127178),(147,8892402629447236993230),(148,15032655896),(149,16711958711),(150,1058442130035392646),(151,1827031),(155,1835041),(156,589330189346723085755266449567),(157,1445770385861312544),(158,1949911),(159,8855364983772758269967),(162,14429839519),(163,1080987069696835665),(165,129208187412646),(166,564567459072490904138466680983),(167,1058472921327673548),(168,299615645498780756036223762457),(174,1294369),(175,16711975080),(176,23878683266345928245895190),(178,129208120033446),(183,8301854575166589493271),(186,15772344527),(187,12987588745134581940303),(188,1080977166776803392),(192,4169450606597081784352),(193,1121528812326477993),(196,128647222796317),(201,194621209395299),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,36573585072016539659739153),(206,12655011432248984223814),(207,103367622153040725921095702),(208,911198830801286066893874798640),(209,279805582297415733729571758112),(210,15168356535),(215,14899667022),(216,1116979573369020446),(217,11437526291493953937430),(218,9150296695278270079001),(219,1035929081647317142),(221,12618117929805699014681),(223,589328375773589287764990623886),(224,797233351916396574),(225,1040455770481967273),(226,8671010163818981802118),(227,8228175685814107693079),(228,1035927981531660455),(229,968374535333167168),(230,1035927981128999046),(231,1035927981531652230),(233,129758144553130),(236,15168323762),(239,279794095952431733781381193750),(242,11946188883),(243,299616552525263421529146122272),(246,1342130966025822218),(247,931005871429888218022766116918),(249,34155733468823776722993184),(251,16711958738),(252,871584749544235018415329902624),(253,8302003207705168330897),(254,972895730300870806),(255,15973752991),(257,420946159030442503420166455310),(262,34155954825249060334985233),(263,15168364691),(265,1949921),(266,69823399092523721643212946),(267,1116979575516766238),(270,136904701305001),(274,16711827634),(275,117659959279639),(276,1950157048633409558),(277,129204898619561),(278,1616890676207992854),(281,14832820430),(283,129207851794603),(286,1378164161628233746),(287,16376414386),(288,16376283314),(289,15772475619),(290,1466515),(291,15235440819),(292,2040053),(295,134156593627341),(302,2398324455051618361358),(303,12618009843414642122777),(305,131957100650709),(306,74961887318280646809100352),(315,14430150867),(324,14430134419),(328,129204898447499),(334,16712040668),(335,115),(338,12282282134),(340,15168364757),(341,1876182),(344,129208187412678),(345,101167351980179),(347,1121526064621453516),(348,136905372737757),(349,15772401871),(350,36572404367797585294180384),(351,98531328466168114862940166),(352,72540862307588775084417062),(353,1753256),(354,240186664709775253519741476889),(356,15168381141),(358,16711958706),(359,132506252337312),(360,16712007864),(361,134156123488403),(363,136904970133686),(364,129208120066218),(366,963871487609159818),(367,16711876777),(368,131956496654414),(369,931005871798895180185370263648),(370,891425031574052344718489354278),(371,9187496485382807552169),(372,53801368292831764477640735),(375,1035928531287326854),(376,1916979),(377,12214255649),(380,53801368229771473083162638),(383,1085496717913718953),(384,14430150834),(386,1026921332099760267),(387,279807093823638640440621006862),(388,34154552728566677006180377),(389,127243907094936548807204902),(390,12282093703),(391,8892357587952868188320),(392,1121525513992978611),(393,8633882418662487810080),(394,5030631862445306370962464950312992),(395,1035946124077547667),(396,1053937980652208262),(397,1117024661197946937),(398,12282314906),(400,32947139713123221101887532),(401,1058460275534192779),(402,12282183830),(403,1071985919098724522),(404,931005871429635980159749652510),(405,4665484102188652763256395961466894),(407,255039526444008785631066185750),(408,16040517779),(411,71939572589095693147291782),(412,1117005969499996217),(417,136904366014676),(418,12349530278),(419,16712007896),(422,6040264759),(423,51509958160869671489302252247547428898),(424,15772393687),(425,299612622557006382263531986969),(426,8855405529915917942896),(428,70730351734178520023285898),(430,39549218675788660910752650739269877899),(431,136901479964807),(432,134156191015117),(433,1004416528571351070),(435,968361891486376071),(437,1441218405574565920),(438,67707520536675951590867080),(444,74962293218737005958660296),(447,3547423),(451,9150670557277851328681),(453,1085496718115201232),(454,103669853657478479409840153),(462,129208120172703),(463,8412728728488221335697),(465,1349335297463611990350640413746811213680492578),(467,537330057645358923178858102924),(469,136354475982937),(472,8412728725739174199456),(474,436899197472727065),(476,1121521666105204940),(482,36573216092080926179401742),(487,1058468519791157414),(495,614090803521236687577365807136),(496,614090803521236674389535227934),(513,1013428124329189409),(551,11142342363015744405542),(558,71939646596776410427867342),(562,2398328948755641090070),(571,71939498950755776856178823),(573,15705358563),(575,16040878255),(579,206716307021912),(586,9187505493132355174560),(588,108202698242195238399959087),(591,1085497266461343889),(616,70428415436174596618125454),(624,10551929453568162258970),(627,34155991687204313848209440),(654,710614156725252678529719926816),(655,71939646596776410226499790),(660,15772401839),(667,222109200965650),(679,1675403390463148084),(681,8486326530506415587471),(693,132506923434153),(697,2292130182306663800595177550299156),(701,136905372188702),(717,3449143),(720,3547439),(723,3285257),(724,129204562944139),(726,3481873),(727,14362001441),(729,3449113),(730,3547417),(733,11437373169657520209951),(734,129204361699470),(738,1099008066753142984),(754,3481903),(760,2892087),(764,3547447),(765,80273610948675),(771,3547457),(773,9187550532427432263849),(777,3252579),(779,3318087),(784,3514703),(789,1585381974309797920),(790,1058472916629209118),(794,3383643),(797,14942313105852063088706),(802,19647110820264355939172366),(804,3252585),(807,1071982067385172110),(808,544988887400325145),(809,1085494517749383337),(813,4868347801425356497520979045900320),(814,8523395679932774531207),(822,1080944184179867760),(828,10588822942266880737311),(834,34156139369260888915304480),(891,9187505488733570433170),(911,80273610948672),(912,1058468520395137193),(916,15973753047),(927,4169450593402942259232),(937,8191286701821508403345),(938,100061397123095),(965,16644489273),(982,7674773372950952099918),(1028,279798327561762288056119066655),(1029,12322934001327489499206),(1031,71939720343209862184943754),(1033,3383655),(1034,2941249),(1035,3383583),(1037,292764214429433881),(1038,26599578080260235488075790),(1039,9150621011627119288416),(1040,1117019166458298457),(1041,8486047271590759768153),(1045,3449209),(1051,3383599),(1054,299615645461932312132019552281),(1056,12986944725439260139551),(1059,3088695),(1060,15034196169),(1061,36573843430029008950460454),(1063,436897544447131670),(1064,3481959),(1066,100617260703894),(1068,10552654602935613718619),(1072,589328375662890811123247399054),(1075,129204361674894),(1077,12618009843415447429145),(1080,11806425149669892284448),(1081,131948912320605),(1082,14206428078128464511811598),(1086,1013406134097330321),(1088,11437526296992653131814),(1089,999917328803635350),(1090,1026944424595415185),(1091,15503966383),(1094,132506923630800),(1097,2398292919958622093326),(1098,1085491219751624864),(1100,3514721),(1101,2892097),(1103,3481935),(1107,1026944424595808416),(1108,9187482952041386860713),(1109,125359426871496),(1115,3383607),(1117,1445722008624758840),(1118,11843201539279130247199),(1119,19647073926779507122053142),(1121,195611453197918226425913270294),(1122,1876188),(1123,3449175),(1126,3383639),(1127,3088727),(1128,26296202859679909463449626),(1134,15772475614),(1135,1117015865104793657),(1136,999912927468445835),(1143,87421577379930),(1146,932341340804694166),(1147,14899863727),(1150,2398292928205429145614),(1151,15503990991),(1152,3383631),(1162,19647110820264355939139598),(1168,69520872336584250657857686),(1169,74962293218737005958398120),(1172,3481969),(1178,1035877396009836583),(1179,1035927975893524519),(1188,123159866687693),(1191,15973605535),(1194,13208332681418425950255),(1195,932333094467453063),(1201,132506923581610),(1202,1932097572362125344),(1204,299615645646426766220542205984),(1210,2398328961401299927062),(1217,1080959577744744497),(1218,131951059410991),(1219,7600878300365559554063),(1220,10551893420373096783894),(1221,69521425950599287017750662),(1223,3449191),(1229,1026944424662982860),(1230,1013397337668722827),(1231,1121521666642092236),(1233,10551929453568162258958),(1234,13872496542762007986201),(1236,8634008580482332352650),(1238,8486326530506415587462),(1239,1076448282543308939),(1240,1896081970556502072),(1246,15839469781),(1248,1035858154019414040),(1255,13208413754460270772294),(1256,12986944727638752886809),(1263,3579078226246335963158),(1266,29319661219450040407744537),(1267,16926990841650492131688462),(1269,4464634531777360625696),(1271,29319698144468883111936022),(1278,12987052816778589241376),(1279,29319698112943136233275424),(1283,136354476007629),(1290,1035945575864393792),(1294,3514711),(1295,1085496718115152076),(1303,67103352950441142543171730),(1310,111225344855148633803726895),(1312,15503966415),(1314,8486331036855090684078),(1317,16175161566),(1320,96718234826095207838384153),(1321,289712427268365160154757873716),(1324,1022417731398590602),(1328,299615645461891771489036132384),(1329,4888650045273050160963861810184224),(1330,16175128798),(1334,936862535235526815),(1339,118209849516179),(1345,911191879182738430190909456473),(1348,188570606698528),(1351,1099010266179010764),(1352,34155991687204313848217632),(1353,999917328870269063),(1360,1441205211435040793),(1366,819708464737247286),(1368,8302034753246746378385),(1373,299615645461891771488432029721),(1374,594278926303759215269320966191),(1375,15704965174),(1379,26296534905579585849786399),(1380,1116992769119412278),(1381,136351656190009),(1382,129204563075226),(1392,119311374639250),(1399,10551947455322220896270),(1404,4827785482278861670450123736801302),(1406,824252201505603735),(1407,968372336846889098),(1409,16175055023),(1413,71939609680754869359984774),(1414,6510297121),(1417,118208238706835),(1424,279794095952418218034696757270),(1430,8486511180284925698087),(1435,13577312602188029493265),(1444,927828388952268815),(1450,87421577379904),(1456,1071958427885191337),(1457,121510397894802),(1470,1058470171071864970),(1473,16175194339),(1476,1026944424327389329),(1480,12987016787981905813536),(1488,74962256325246109491724454),(1496,1859752),(1497,15302197415),(1500,1117010367546597430),(1501,13872496542763753201720),(1506,1026921882392518791),(1510,15033565217),(1512,8486430102296889712670),(1515,136904432885943),(1516,2398328957552807952398),(1519,15302221992),(1522,8486430115490425069607),(1528,9150620988537844391975),(1529,12322780866295170981919),(1530,11437373169657520111647),(1535,23878056036510077672480790),(1537,131953811923118),(1539,1441218407722131481),(1548,1085496716705767594),(1553,1058471271724286111),(1555,1693488165703065656),(1559,299615645461932311582263738393),(1565,122406174417886809864421391),(1566,132506923434160),(1571,1121524412534620214),(1572,188022327369750),(1576,108202661326189092844003375),(1581,1589801458478759958),(1583,3210026233041166532633),(1584,279800745413397015364444094489),(1597,15705161806),(1599,2914878323463230324753),(1602,1116993322700849286),(1604,927820692370874383),(1608,131948911779867),(1611,16108044400),(1613,1916995),(1623,10604470407),(1633,6510321728),(1637,16644915320),(1638,15705358438),(1643,131948912320545),(1648,8854982152514657853465),(1649,1916952),(1655,106394622792125094088638496),(1668,9150512881256066572303),(1674,188030850195478),(1678,1035945570160394329),(1680,34154552733070276633559054),(1686,9664208929),(1687,1916992),(1691,927808049665204302),(1711,15033679905),(1712,16926990787607296603275286),(1717,1441214007528063023),(1718,15705309280),(1729,8486322008206566809616),(1734,12359755408787904864270),(1738,86441110935733452277014553),(1748,8855473083357954695207),(1749,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538904 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac02183511189 0xad4258884a8557 0x39443e42c7835a 0xdc6467856286df) (w 0xa9e153850f151d 0x5d4053c049014d 0xdcc02180a686e7 0xdce22588e0814f)) (q (w 0x2d8c1d783c3054d 0x29e4a780a6854f 0x143c0218509054d 0xab2053c0d3014e) (w 0xaac45340d38556 0xab615588aa854f 0x21821bac2ab1335 0xaac4cf43778556))) (q (q (w 0x26155800886f7 0xee21bec2ab0b89 0xaac50f438f8556 0xc3e155830e8723) (w 0x11da1c9c2ab0929 0xaac5c443958556 0xe6615586f6872f 0xe2a1d0c2ab1789)) (q (w 0xaac5ef438b8556 0xea61558c22874b 0x22121d6c2ab0c9d 0xaac1cf43af8556) (w 0xec615583b0873f 0x2eca007c2ab001d 0xaac05f43b38556 0x57e155815e817f)))) (q (q (q (w 0x6fa093c2ab024d 0xaac0a741bf8556 0x2e615580b8829f 0x532182c2ab0609) (w 0xaac1ae414d8556 0x6ce07a81b28557 0xcfa1aec8df0b75 0x15dc3c9411b8236)) (q (w 0x1e4407d8d14867f 0xeee07a86bc8773 0x1af21e0c7911a2a 0x111c3c88793076a) (w 0x1a7411880b08787 0xa5401c806700de 0x4bc3c8406f8532 0x1e6436f816300de))) (q (q (w 0x1e541e1878f067e 0x2fcc6c686bc80df 0x1e3c037874500fe 0xa5c14a87950786) (w 0x292c3cc406f8076 0x1bc5324163867e 0x1e6422582ba80df 0x8c603786fd067e)) (q (w 0xea428f80d50295 0x141c1188a650172 0x1e64121806f0dfa 0x1bc37e839d067e) (w 0x253a037c33f0f32 0x19c43340b98a0a 0xa6414a803901ab 0x1a740b587768073))))) (q (q (q (q (w 0x69c01c88670126 0x345431985f917ea 0x1e4405c86fd01f6 0xd040d380d48173) (w 0x18bc2fc889f04b2 0xa5c14a8d150c66 0x1e4405c878f0776 0x1b7a05cc505027a)) (q (w 0x56c44a879502f6 0x3c1c8879f06d6 0x1ddc30383351832 0xa5414d849b0cb2) (w 0x1e5c05c8745035a 0x15ac5d8400f80de 0x3c3c7833b06b6 0x195c310829712c6))) (q (q (w 0xa5414d81ad0936 0x1bc3cb80b90e8a 0x88424f869c801f 0xd6c19d87770f1e) (w 0x7ac1028219187a 0x168431084fb001e 0x6b424d86590cae 0xa5c14a80b90e8a)) (q (w 0x3e03787970536 0x3c3bb82710d79 0x1be09783c0801f 0x2552007c00f1935) (w 0x161a05cc29b052a 0x2e432b8a1d00de 0xb5c3cb406f8e8a 0xcfc3cc825300de)))) (q (q (q (w 0x19643038d6a80df 0x1e6c14d8295139e 0x1af206ac273001e 0x15342b081198232) (w 0x96412a823b047e 0x5ae2cd882b0486 0x8fc11d811904ad 0x166c2af85630a9a)) (q (w 0x52c25782431056 0xa34300816b034e 0x9cc007879b0446 0x1d143cf80d50f2e) (w 0xa0c0e941198f32 0x14842a684f7047e 0x1e7c007879b0abe 0x15f411f416b8486))) (q (q (w 0x9540f5823b03a6 0x12bc0a581a7089e 0x22dc415892902d6 0x17f43008603106e) (w 0x1e5c12181190526 0x1bc3cf827301aa 0x3c3cd87770446 0x1be3a2833f0f32)) (q (w 0x1af436f817314a1 0x1e5c05c86590c0e 0x1e6c3a287770a1a 0x1be64d806f001e) (w 0x12c43cf40b981fa 0x199c29280d9068e 0x204c1ad80b509a2 0x2484017849b14da)))))) (q (q (q (q (q (w 0xcdc10c81a70056 0x7c405888670b7a 0xa543c985770f32 0x1e6c3cb82530536) (w 0x1bc0508517001e 0x23dc03740b58896 0x5b4049869c81ab 0x343ca803910ce)) (q (w 0x1e7c0d380d50886 0x18bc42889cf0936 0x1e4405a86fd0772 0x1bc14d82950172) (w 0xe6007879b0f2e 0xee468a836f0df9 0x14a403740b580de 0x1a7205cc12f0086))) (q (q (w 0xcec3ca8369016a 0xa543108a1d1016 0x1e3c007879b052e 0x4b205ac0b90072) (w 0x25404d85fb0262 0x187446383b90dfa 0xa5c43380670682 0xe43c7806f04a6)) (q (w 0x195c24d81a70172 0x1e5c14a829b016a 0x4bc46e40399936 0x70c1d98ba0812b) (w 0x90c28a81f105ae 0x1bc00782530137 0x8a007c0391936 0x3c3af803b1496)))) (q (q (q (w 0x16a452c88548073 0x161c0d2844d1762 0x124011850500be 0xe601c800f0ebe) (w 0xe601c812f02c5 0x1e541b280e301e1 0x1e6c3bb8297052a 0x1d7a037c6bd0072)) (q (w 0x99a05ac00f17ae 0x17c0d280b50102 0x1d7c64d858511ba 0x2ffa05ac039001e) (w 0x4240d386fd02ba 0x17c134826701ca 0x1d141118585035e 0x1d7c3bb8c9b0a22))) (q (q (w 0x2d401c879b001e 0x2e413d83b28173 0x3aa05cc00f0ebe 0x39408486fd02ba) (w 0x1d1405a80b904da 0x16140d78c9b0a22 0x1d7c02f8297052a 0x2e609e80b5801e)) (q (w 0x1e4405a821300dd 0x1243c7406f8172 0x1be007875f00de 0x1d1205ac2e1035d) (w 0x1bf40ae830501d6 0x42c08181090bf6 0x3c3af8297052a 0x277c36f40b981ca))))) (q (q (q (q (w 0x1e5437e879107ee 0x6bc05a844b088e 0x1e4c007875f0f1e 0x394037879f0072) (w 0x1e5c0ce8c48816b 0x1e443cf829b052a 0x354121802281ab 0x39405a80b9034a)) (q (w 0xe43cd800f0ebe 0x75c1d9403980de 0xe4152805f04d2 0xe92007c00f0ebe) (w 0xec46e403986be 0x2d61af800880df 0x69205cc12f0899 0x12405c8023046e))) (q (q (w 0x3660dc828081ab 0x354075c10b04da 0x65c01c808d00be 0x23402f80ea81ab) (w 0x13a410940398072 0x65c06a8039034a 0x9c446140398046 0xe840cb40d582ce)) (q (w 0x2240ac40eb83ea 0x219c2de81cc81e3 0x14442de83ac81fb 0x3ac1aa826a8207) (w 0x34a08cca7703ea 0x4b627f84e50552 0x83a01cc3170071 0x21d2098c12f046e)))) (q (q (q (w 0x1c3c0f5813f02ba 0x29c1bb8a2e82c7 0x946d481630a1e 0x21c072810b020e) (w 0x4bc09282a303e2 0x7d409881970596 0x143c0338394804b 0x3b40b4816310ea)) (q (w 0x1f7436781eb0e1e 0x4bc01283ef06ea 0xa8409881970596 0x7c40438da90ee2) (w 0xe52053c1f5024a 0x2592085c50f013a 0x1aac0a385e702fe 0x1f7403380890416))) (q (q (w 0x7541d3818a828f 0xc40ab81c900c6 0x36a4053810b028e 0xa8c0f8808703d6) (w 0xdd41f986cf024a 0x941f883ef0732 0x4bc0fa81970596 0xdb2018c2a10262)) (q (w 0xc34601815700c6 0xbf401881190072 0x9444183ef06ea 0x49409881970596) (w 0x7c40fa812f0542 0x1dc41378118804b 0x205c2fe836b051e 0x1c3c09f815d15de))))))) (q (q (q (q (q (q (w 0x1bbc3c481f1010e 0x22463f86aa8063 0x41c0a9815902b6 0xa1c01880db032e) (w 0x7c404381f503d6 0x7c40187890f5e 0x94096812f0fa2 0x3ac57e402582ea)) (q (w 0x9a4477847b0566 0x2d40d2827b068a 0xc6097805f043a 0x21c01882e90e05) (w 0x17c115877d0f46 0x1b0a018c00d0092 0xad41e98633009e 0x32a01cc3f30f6a))) (q (q (w 0x268c12d8bf50082 0x3c1bf85f909c2 0x75c0ed82d08083 0x18e261814a809f) (w 0xb84381816f0071 0x2c8201cc765088a 0x1c840438765126e 0x1df43b286c301ea)) (q (w 0x13c03182d104f6 0x29e09787b5001a 0x125c07a822d0481 0x105c49b86c3077e) (w 0x1f3409787b5010e 0x159404b84750eca 0xc43e6851b0072 0x1334257812f00c6)))) (q (q (q (w 0x13c05381e1079e 0x14c2018c0ef001a 0x17dc10c88990c56 0xd3407a8259117e) (w 0x1df42c28765126e 0xb4201cc6c307f2 0x4bc3da803904f6 0x1d2c01887d10992)) (q (w 0x11741a486528073 0x90c15881d50c16 0x132409785850296 0xec01c87c6809f) (w 0xe4027800c8073 0x2a8201cc0310fa2 0xfe422b86470c0e 0xec3e386c3069a))) (q (q (w 0x22a40c1876506b6 0x1f443be8039045e 0xc609787b50062 0x59c3e384450e05) (w 0xc43be86c3161a 0xe601d81368063 0x13e17380b705a1 0x18e09782c90685)) (q (w 0x1d746618c5b13a1 0x29e3bf86bb0eaa 0x22dc12a8c5f1381 0x114a05bc28f0bfa) (w 0x226405b8767155a 0x5c053828f0c0a 0x9bc13d8b61002a 0xfcc01c80310b0a))))) (q (q (q (q (w 0x4bc01d8949029e 0x344de84e50546 0xefc112823b00c6 0x317c62340a785be) (w 0x2de25781810d9e 0x330c342844b1579 0x2dc3bf8789013e 0xfcc01c805f002a)) (q (w 0x12bc112823b09ee 0x204108801705a2 0x53c0798585014e 0x4bc01d89490722) (w 0x3403189bd09ca 0x5e15182df077e 0x112c4288c510f59 0xed412c870f0bea))) (q (q (w 0x1fd46d48771022a 0x89204fc6cf0fba 0xf4412b839b0476 0x71a053c8cd116e) (w 0x3d422586cb18a2 0x4bc00a80a7044e 0xd8c3b040b79026 0x1d9c35c8a3d076a)) (q (w 0x17f43018929016e 0x5415b84f710e2 0x5e422b40b7825e 0x29c37d863d0896) (w 0x1aec3aa875d076a 0x11d404f80b70efe 0x21a04fc12f002a 0x9bc13d809f0e42)))) (q (q (q (w 0x105c17b82fb05a2 0xe440a780f3002e 0x2524031800d09ae 0xc409782df07e6) (w 0x7ca006c03b0072 0x11ea00bc1a30846 0x69402f82dd0b52 0x6ea018c2b3025e)) (q (w 0x10b45294039871a 0x3fa031c00f085e 0x11c16185bd0696 0x8fa023c12f0b0a) (w 0x44121814b184e 0x95c12c823b034e 0xe9204fc59b1056 0x53c1938165037a))) (q (q (w 0xb5428682430cba 0x19c08140a7825e 0x9e440140b79346 0xa4409184650102) (w 0x394130878902ce 0x1b3c084870f06aa 0x9bc09184648197 0xd5407283450522)) (q (w 0x1e24084870f02ce 0x237406540f38d9e 0x22065c12f01e6 0xa944d680f38372) (w 0x32c04a805f01be 0x14a40e740cb8046 0x4bc0ca820f0486 0x3f40e740df8196)))))) (q (q (q (q (q (w 0xa2c028805905b2 0x16606580df03ea 0x2f642f580770005 0x324126821b047a) (w 0x22dc4408259069e 0xc6c1b589eb0bfa 0x56c3d780811006 0x42c0e881d7010e)) (q (w 0x4d41d9814502ae 0x29c012828b0f12 0x32c3b887e90e6e 0x4c0038005034e) (w 0xbc1f783f3004e 0x3c09780590056 0x206c3674003853e 0x1e242d4870f1922))) (q (q (w 0x64c1b582e48027 0x7b42ed86130c92 0x824105821f0436 0x205c4c785e50bfa) (w 0x9e57785bf0b82 0x1dc414480130cd9 0x4c3b8402f8196 0x3543c440138196)) (q (w 0x2b3436780871b52 0x39408080cf0e1e 0x19b40ba87af010a 0xbc0ec82430026) (w 0xa2a009c0cb0ee2 0xb540b2402f804a 0x1de657801280b3 0xdd44018ce10fb9)))) (q (q (q (w 0x15341be40818732 0xa744018a070ac2 0x20ac04082a109fe 0x9c40b9828f0c02) (w 0xfc41f986ef0d9e 0x4bc03b810703fa 0x4c00380cb0ee2 0x1de3c48233005e)) (q (w 0xe6c181804d0851 0x64c0ec84f30c9a 0xc2c24d84b508ea 0x17f430086351026) (w 0x55c377815b06d6 0x135c3b8812f0fd2 0x21c6d481230fea 0x4c02c80cb10ce))) (q (q (w 0x200c09a800f0006 0xa406984ff053a 0x1dc15782cb005a 0x1f4411983010f12) (w 0xbc0098007000a 0x5d464b4003804a 0x13fc15482aa8027 0x143404d81d30486)) (q (w 0xbe12e86ce8053 0x1e24377815d004d 0x1dc409f870f0aee 0x1fd41228199007e) (w 0x25d2013c0cb1b52 0x394367827102e6 0x200a01fc0cb0ee2 0x26bc188815b01ee))))) (q (q (q (q (w 0x1bbc3c4803f1316 0x14440438da9004e 0x1f440cc8029027a 0x940658771025e) (w 0x4c00182450476 0x23f2013c29f192e 0x1e244c1807902b6 0x21c14280f102a6)) (q (w 0x51457f80871b52 0x4c00180cb025e 0x9c002829f192e 0x91c549805a8053) (w 0x16002851116fa 0x1c3c09f802f0f11 0x8ec06587710052 0xc0138005010e))) (q (q (w 0x325c14f80250026 0xac02c4003825e 0x325c0138003014e 0x1bbc0b986ce8007) (w 0x4e4238560800b 0x963ee80e702ed 0x9e4398cd708a5 0x161a014c1ad0365)) (q (w 0x110c558402b8662 0xec421e846e805f 0x3c1d1403f8076 0x166007863a809b) (w 0xc8202dc00f1875 0xec1c9400f801e 0x1e60b482c480ef 0x81a040c3f9011d)))) (q (q (q (w 0x2072042c22100e2 0xa4a047c2b507f2 0x39444940a79176 0x1aac0b886ee8193) (w 0x33e119830e8197 0x10a069c145010d 0x406540d5812a 0x8cc02b830f0806)) (q (w 0xd9c4ab8157179a 0x41c003815b025e 0x1a6c0b886dc800f 0x1c0ae40cb9a5a) (w 0x37e1c48374800f 0x2c4c10182151b05 0x5540338145010e 0x54c08482f301ca))) (q (q (w 0x5f40ae815b025e 0x6000878880cf 0x154029805700ce 0x4cc4ce8155130a) (w 0x21c0ad8b13025e 0x1c7a029c15d028a 0x57458980558806 0x33c029800702b6)) (q (w 0xdcc02a405382b6 0x574589800700a6 0xa72003c13702b6 0xfcc077405389fe) (w 0x79202ac12f0756 0x6b4628825b0476 0x15601d805480cf 0x2e2067c35b14c5)))))))) (q (q (q (q (q (q (q (w 0x107c4ff40e78092 0xa02026c35b009a 0x90c52c803110aa 0x17c01180318b52) (w 0xc2078c12f034a 0xc609781a500be 0x301a073c0f101cd 0xd6c08b86470c0e)) (q (w 0x9e42c284fb14c6 0x3de04f863e81e3 0x49a07ec24315f1 0x161407e40ff8486) (w 0x944175806281fb 0x4842298487134a 0x16d431e867b023e 0x97c4f78633119a))) (q (q (w 0x704058406381ea 0x3441f080870126 0x298405b80868127 0x24c1da87d10a3a) (w 0x97c15780fd015a 0x6d4088838d01e2 0xa7c02a80b9044e 0x39c565812f002a)) (q (w 0x21c03e88028127 0x1ecc2c28047024e 0xd6c1c58802815b 0x1fe415a89e5002e) (w 0x1dd43d980ad0486 0x2b609780150faa 0x49c043807d0ee1 0x11e3b08585008e)))) (q (q (q (w 0x298a058c35b01d1 0x30bc3b884fb009a 0x11d4121876d056a 0x1c643b48761008e) (w 0x11e09780150b0a 0xe34435841d0ca1 0x1540978015008e 0xabc07e87cc808f)) (q (w 0x3d41c6825f033e 0x2b402387a30eca 0xa7c02a80930896 0x39c565812f002a) (w 0x3d411d8974808f 0x4bc00a8abf0022 0x11e02380e71596 0x5437d83b50ef9))) (q (q (w 0x136023812f01ce 0x18c15780fd1429 0x543ae80f504ea 0x134225877d025e) (w 0x39c023878d053e 0x11c697404d80aa 0x124c4d84047809a 0x1c142708d610b7e)) (q (w 0x1f6415a87a50896 0xf44157842501fa 0x1f1c6b6838d0376 0x1f843b380f504ea) (w 0x5414f8055008e 0x21a023c12f01ce 0x4dc023404d8206 0x15442740478076))))) (q (q (q (q (w 0x1241134063808e 0x4bc362844d00c6 0xee01d80470d66 0x26c04340318062) (w 0x90c09386cf00fa 0x4a436280550b0a 0x112c35f86bb088a 0xc43c580470076)) (q (w 0xdac09d8a628093 0xad400b86cf09f6 0x1542c280490d96 0x1b1409786c10da6) (w 0x1afc35d84450252 0x1ae401d86c30896 0x338c018878b008e 0x341614017808e))) (q (q (w 0x268a006c017025e 0x141c07f40178cf2 0xee00685288063 0x2372023c00d14c9) (w 0x345254049801a 0x18e0dd86ba80ab 0x221a01dc03b010d 0x50a049c087001a)) (q (w 0x113c39b409b81f2 0x3452040ad831a 0x2e62828126816f 0x24a45dd8a830ac5) (w 0xa3c30086031056 0xbfa068c00d0962 0x141409e40e7870e 0x223417a837881d3)))) (q (q (q (w 0x342c340f189f6 0x1ee03d809a81f3 0x14e029838f01dd 0x1d4a04dcd370f65) (w 0x17e401440fd801a 0x3423540ff8c66 0x40e00683568203 0x11ba085c00d08d9)) (q (w 0x340ab4111801a 0x4660068154822b 0x203a092c00d0575 0x345814127801a) (w 0x4b600682648253 0xd62063c00d018d 0x340d7412f801a 0x29600680a48263))) (q (q (w 0x21a006c00d0055 0x284043402b83e2 0x4ce10085188143 0x21a09ac2010471) (w 0x26a4043413b88fe 0x51e1008b0a828b 0xb4a0a7c8f5010d 0x80417741538402)) (q (w 0x55e1008a4482ab 0x21a010c2010041 0x80418c41298252 0x58e100823482b3) (w 0x31a0b3c2010aa5 0x4bc04340c78402 0x5a610081b6825f 0x21a09cc139010d)))))) (q (q (q (q (q (w 0xf4043407580ea 0x21e00385ae807b 0x33e1fb80cf13f9 0xe1404880f10205) (w 0x285403140f18a0a 0x40e0df811080c7 0xad40dd83fd06e1 0x2441c181028223)) (q (w 0x8cc02941038a1e 0xdac44d80ce80a7 0x16602c8674819f 0x6141d780df007d) (w 0x4bc09382da807f 0x2b8407740df8166 0x4be1ad8322824f 0x27604e81070729))) (q (q (w 0x1e22083c23b0599 0x104c1cb4005800a 0x1aea03bc3af00ee 0x402065cd2d0196) (w 0x49c0fb416b8466 0x9cc563801a82db 0x2afc69780370086 0x8ec01e803b08f6)) (q (w 0x234400a401b8516 0xdc021823b04e6 0x332c0088d2f157e 0x5b201bc1230076) (w 0x8a005c0430016 0xe4671403d8076 0x31ec6668ccb056a 0x5be00a8abf02db)))) (q (q (q (w 0x1340a2802d01bd 0x34c0508075029e 0x1361cb80ba805b 0x4601582830021) (w 0x2fd4020807b0671 0x6a015c0fb0bf2 0x460ae80370022 0x3e408e813b0015)) (q (w 0x1cc09c40118022 0x44059802d0076 0xb60f787708037 0x9cc258811119c5) (w 0x333463d8c97157e 0x34c00a8ccb1a5e 0x4a400d803b0022 0x6e031878c8023))) (q (q (w 0x4200ec1890039 0xf401d847b0016 0xd743b3400b8126 0xde45e828e8023) (w 0x1f5201dc273002d 0x19c1ea403d90b2 0x63c056871c8083 0x19e0bc89fc80c7)) (q (w 0x1ce0bc80790d75 0x6cc1fe82750025 0x1d6096877e8027 0x1d540bc83f913dd) (w 0xf343bf8a150d76 0x2f9402286be80f3 0x10615a8040808b 0x1e2203dc18501f9))))) (q (q (q (q (w 0x1de43c2869b041a 0x61408140938eba 0x3bc42480688143 0x14c07c84df053a) (w 0x20435c4069812e 0x2b64f3832b0ece 0x14c05a810f02a9 0x360058049001a)) (q (w 0x25e04b82df1761 0xdea059c00d00d1 0x25c05980b586c2 0x207a006c249001a) (w 0x2ce11181810342 0xb8c0f38823014d 0x2cc27b85830a9a 0x205c1118233007a))) (q (q (w 0x24a4300882b0bfa 0x2541ef88710c06 0x357c006878b0006 0x261c0a1403d8016) (w 0xf4c319837f0056 0x7140a381a7055e 0x2c28682430c5a 0x5a015c015053e)) (q (w 0x1c3c09f87711b52 0xf7c086831500fa 0x1eca00bcd5f0f16 0xdfc33d89890ac6) (w 0xabc1e98633119a 0x6f40a58165095e 0x5c316802b0012 0xf400a82270756)))) (q (q (q (w 0x343c5829f0016 0x2043c240099abe 0x1bec3bf87790d76 0x1e8c1da87a4802f) (w 0x97a015c1610d7e 0x1be45e88713071a 0xac01ec6b30e0a 0x541138031002e)) (q (w 0x2c6af800901d2 0x26006878b053e 0x1de43c280ed065d 0xc2200bc6fb0eba) (w 0x15341948d9517ca 0xfcc1ba80e106c2 0x20ac2fe881700de 0x2c00388710c02))) (q (q (w 0xc61cb81868057 0x40408580a504ee 0x15c00b82330056 0x1e2c004806f000e) (w 0x2e2015c00b001a 0xc02bc0e71762 0xae004800d0056 0x245200bc0170d75)) (q (w 0x2b2403f88c31b56 0x11204ac0a30136 0x245445b898700fe 0x26e43882230bfa) (w 0x200c3b88da90075 0x1c4a01dc09b027e 0xec387870b14c2 0x15c3c58017012a))))))) (q (q (q (q (q (q (w 0xac00a822702ba 0x34005800900de 0xf7c137808c8013 0x85c03e402b80ea) (w 0x48c18e403b8e0a 0x1fc404864503d6 0x2c11181310076 0x5a403f80c88077)) (q (w 0xec02bc26f0362 0xee098800b0446 0x1b3c3e0808f0fe9 0xc387813f0fba) (w 0x2c6af802b0076 0xc4080402b8262 0xc62b183f30216 0x50407281230649))) (q (q (w 0xee098800b1312 0xc7402580510099 0x3ac01081cb0582 0xd140b48157034e) (w 0x16fc415803104de 0x2d243c284b10076 0x4c400586fb0f1a 0xc0407c833102ba)) (q (w 0xac1a8800300be 0x2400680550092 0x2c03f803a8043 0x12c4018403b8262) (w 0x20ac01d870b0e26 0x21c42fe8601102e 0x88c02b815d0016 0xc0400183510042)))) (q (q (q (w 0x574005813100be 0x2402a80490056 0xf143bd4021801a 0x1aec50a878d1692) (w 0xd4c3fa402b8df6 0xbe440186cf0f82 0x2c098805f00fe 0x1c4c0d88a608063)) (q (w 0x1c3c38587010146 0x574010802b0062 0x3400480550092 0x1cc3bc40098016) (w 0x9c43b0400d8efe 0x27c3b840218d7e 0x24542df82231006 0xae005807f1312))) (q (q (w 0x2c13880410d95 0xc64c788c70b36 0x1d9c35c80810ed9 0x2c4c485bf0062) (w 0x1e1407f801a8063 0x24021401b8d76 0x54023800c8077 0x3600586fb0076)) (q (w 0x6b43c5810704b5 0x3423d8785002e 0x365407685bf0b36 0x1bec3ae87790d76) (w 0x366af80090016 0x1dc200bc2f103bd 0x57a020c5bb10e2 0x11c020404b809e))))) (q (q (q (q (w 0x54005804b04de 0x1ae405887748083 0xac2dd88410a0e 0x1043c583ab0022) (w 0x8ec2cd85fd0c7a 0x262400c85bf102e 0x1eba008c0150016 0x1afc3b08017008e)) (q (w 0x2402182270022 0x460068d5f0016 0xc400c823b0159 0x89c00a800b00fe) (w 0x8404580448057 0xec113802b0ec2 0x357c004800b0022 0x11c01e4011801a))) (q (q (w 0x89c00b870f0af6 0x1acc37c803b002a 0xa7c6af800d0022 0x972006c00b0012) (w 0x34ba008c07f05e2 0x44671402b8012 0xac63d8abf0016 0x2f4401c40118012)) (q (w 0x1c3c2bd8713008e 0x17400a8227002e 0x1be4359800b053e 0x3400886fb02ba) (w 0x2600480230012 0xf7a006c0530085 0x4600380550092 0xae006878b0086)))) (q (q (q (w 0xac00a804900f1 0x12a018c13700aa 0x17e411d825704de 0x1dfc08b86470032) (w 0x8a4319403b8d76 0x28540d6825f0032 0xec0bc80470f0a 0x1d740058031026e)) (q (w 0x1dfc01580150eaa 0x3dc03340318d76 0x4dc023878d0efe 0xc43c5878d0036) (w 0x2c01580150eaa 0x61403b402b8eba 0x12402980150126 0xac004800b00aa))) (q (q (w 0xee20780ee8063 0x32241b483070ef9 0xe7c27b89850d36 0x3bc20a82ad06fa) (w 0x1e1c3bc824904c6 0x3ba01ec00b0f12 0x92415c824f06f6 0x24018803d0083)) (q (w 0x2d5408c40318056 0x61458983670002 0x1e140d684b10582 0x63c4800b00de) (w 0x400a80490035 0x1d743bc80090016 0x154018878d0056 0x29640b440019a5e)))))) (q (q (q (q (q (w 0x2c095804917ae 0x2400dc05f0b52 0x54c093402b8002 0x17c0058249044a) (w 0x3600680010056 0x424134826f0021 0x34000805f0012 0xa9406c82688023)) (q (w 0x6941218a5900ea 0x17c00485a90022 0x4011800d0002 0x4600d803c801b) (w 0xec0088b830349 0x69c160401183fe 0x42406382a503f6 0x1e1425887790016))) (q (q (w 0x1e3402a878900de 0x614160402b8022 0xa940b38115034e 0x12c401581a514b2) (w 0x16a43c4806f0f0a 0x17c3bc800b00aa 0x3401180110f1a 0x1dd2000c0090002)) (q (w 0xbb4411800f01ae 0x6845488821076e 0x88c677836500fa 0x180c49485fd106e) (w 0x3643886051132 0x1f643f0881f0615 0x3e0058767165a 0x124007800d0629)))) (q (q (q (w 0x1c438860109ae 0x1e2c000800b0006 0xe4401400f80d2 0x1dc436780118226) (w 0x43414f8315001a 0x12408680e30016 0x1a43c5800f002a 0x36005800109ae)) (q (w 0x524041808902b1 0x78c0ee80c10176 0x1cfc261809905a2 0x2a3c0af8333065a) (w 0x92400f823309ee 0x2c0018223000e 0x40068009001f 0xae09980f8803f))) (q (q (w 0x7e006800b003e 0x1d9c00bc0f5002d 0x945c880318d8a 0x10ac3028abd1132) (w 0xfcc4a48a8f051e 0x12c137827d05be 0x54000800b0492 0x7e006801f026e)) (q (w 0x3400580d50055 0x1afc00b8760804b 0xeac64b803100fa 0x1e2c0128015026e) (w 0x4005800d003e 0x5e02a8042801b 0xb7c1f98a8900d9 0x7dc137827d0736))))) (q (q (q (q (w 0x3e45c180150096 0x400b8055026e 0x2a8200fc00d008e 0x3d402288b70bfa) (w 0x7c35f87610042 0x400b80150016 0x7da00fc00d008e 0x17dc50e83d50736)) (q (w 0x3d413882b504b2 0x1e943b38b2d0fb2 0x5c00a801f0d8a 0x2c07c80471706) (w 0x3200fc00d0002 0x1540064017802e 0xa7c023816c8043 0x540108137157e))) (q (q (w 0x36006801f002e 0x3412480b5012d 0x7a45d884f2802f 0x12bc27b80330606) (w 0x184057833d03d6 0xda40388085166e 0x2c11181a71b06 0x1c406886a6803f)) (q (w 0x20dc00f8d211a12 0x16b449485fd1202 0x7e00588710c06 0x7c3d580d10f65) (w 0x2c001803f026a 0x2402a823300de 0x9fc3c5800d0002 0x169c01a4003802e)))) (q (q (q (w 0x31411e81210bd6 0xebc1f985730496 0x18042d9829f0156 0x46a00fc00b10e2) (w 0xef41b4807101ba 0xff424386eb023e 0x269425b801f1b06 0x240441585b302a2)) (q (w 0x2fc449b81a9035a 0x18040c88be50356 0x21c40ef88bf0bfa 0xa7c07a80110446) (w 0x205424c40118016 0x1b3c36584b110e2 0x2c00886bf0da6 0x248c1d781628023))) (q (q (w 0x2c27d80e700ca 0x54008801f8a0a 0x34000806f0006 0xe00b80090f16) (w 0x1bac37082b50179 0x46043817301ea 0x4435f82c70d95 0xebc00280a907e6)) (q (w 0x21c00080091a5a 0x7c3c5800d0016 0x24001800700de 0x5aa001c017001a) (w 0x139c1f98bb906b6 0xbcc00584b11576 0x1dc2002c7750d72 0x1243b6800500aa))))))))) (q (q (q (q (q (w 0x400b878b0006 0x8ec6304003801a 0x49c1898224800b 0x9240078153002a) (w 0x2407c800b0266 0x32a003c0030002 0x24006815b00ee 0xda439f4007800e)) (q (w 0xdf41cf84f70d32 0x98c0778415055a 0x1dc411182f30492 0x400387610016) (w 0x104004800d0006 0x146714007801a 0x2afc002c019192e 0x40058043002a))) (q (q (w 0x74000400d8006 0x3600680018006 0xc0b780030085 0x1c006829f008e) (w 0x3cc15240018002 0x16a400d8c85020a 0x3e4011833100be 0x5d4000c0010012)) (q (w 0x1e09280008007 0x114c12c841d1269 0x20ac44c83d1005a 0x180430288b7119a) (w 0x1e32004c0150bfa 0x1d743c48785019a 0x16c29b400d8d76 0x1c2c36589150186)))) (q (q (q (w 0x2fc40d68d1d014e 0x18c016825704b2 0x20dc45b882b0b66 0x21c42fe8601102e) (w 0x1e2c00682270446 0x1c021400f802a 0x5e05b80008023 0xb340fb8245024d)) (q (w 0x4400b800708f6 0x1dc46d48036800f 0x1e2c006800f0e1e 0x540058017000e) (w 0x419a81310022 0x428480f8801f 0x3e0ae800f0023 0x20f406d812f0cb5))) (q (q (w 0x2743bf8b55080a 0x343c480150e52 0x4c43c5800f0016 0x1c3c686bb066a) (w 0x428780170f0a 0x226403589d08033 0x6cc00985f70a9a 0x4f400f80150efe)) (q (w 0x1aec007850f0032 0x1e140d680070f1a 0xcd4098875d002e 0x4e697800b0002) (w 0x200c01485f1004d 0x3d400488710fea 0x4341d580130f16 0x540058007002e))))) (q (q (q (q (w 0x419a81310006 0x1b3c53086ca8013 0x2c1d580090da6 0x4c4003878b002e) (w 0xc0098001066a 0x2fc459088028013 0x6ac30b82be8033 0x29c25b80c50a6e)) (q (w 0x5442b981df117e 0x6e1fe80f50446 0x36a445f80a11309 0x3d400c80390036) (w 0x1c3c5800f0016 0x419a8131002e 0x16200cc013053e 0x79c126854f063e))) (q (q (w 0xaf41fd83f51522 0x6b44b48a610962 0x1b4c36786cb0446 0x5400480190d8e) (w 0x1e2c00b800b0006 0x419a8131000e 0x22fa001c013053e 0x265f886af0442)) (q (w 0x22dc44c802903f1 0x298c2fe860506b6 0x13ec07a800906d6 0x33c3624009802a) (w 0x541d580090da6 0x4f4078801f09f6 0x1c3c5800f0016 0x4c19a8131002e)))) (q (q (q (w 0xe00180010a1e 0xd6c1c0819b0ecd 0x3c427d869914c6 0x4f45dc8a610ee2) (w 0xc35c876d0eea 0x1e2c007800b0a1e 0xcd40988017000e 0x52001c0130002)) (q (w 0x4c40058043000a 0xc0098001066a 0x4c455f40058022 0x40018005066a) (w 0x2fc47f800c8007 0x4c40058137059e 0x21c0ad8001066a 0x53408a40058006))) (q (w 0x24403d802f0706 0x140ad82a71a5a 0x40078003026e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h61 h76 h93 h94 h95 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2538904 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4162,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1129,Z2239,Z3616⟩,⟨Z322,(R (R (R Z1446 u76 76) u90 90) u96 96),(R u34 (R u18 Z2551 18) 34),Z3862⟩,⟨Z551,Z1850,(R u126 Z2793 126),Z3970⟩,⟨Z796,Z2045,(R u126 (R u94 Z3223 94) 126),(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1190,(R u61 Z2286 61),Z3686⟩,⟨Z346,(R u98 Z1735 98),Z2632,Z3907⟩,⟨Z590,(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z3991⟩,⟨(R u82 Z901 82),Z2076,Z3339,Z4103⟩⟩,⟨⟨(R u1 Z205 1),(R u93 Z1274 93),(R u127 Z2414 127),Z3761⟩,⟨Z405,Z1770,Z2681,(R Z3929 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1984 u47 47) u55 55),Z2948,Z4017⟩,⟨Z961,(R u98 Z2148 98),Z3464,Z4120⟩⟩,⟨⟨Z261,Z1375,Z2468,Z3816⟩,⟨Z472,(R u34 Z1800 34),Z2729,(R Z3949 u78 78)⟩,⟨Z780,Z2016,(R (R Z3094 u59 59) u64 64),Z4038⟩,⟨(R u82 Z1009 82),Z2207,Z3536,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1154 u31 31) u55 55),Z2250,Z3620⟩,⟨Z331,(R u93 Z1490 93),(R u98 (R u82 Z2577 82) 98),Z3869⟩,⟨Z557,Z1867,(R u127 Z2840 127),Z3974⟩,⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z2052,Z3317,(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),Z1200,(R Z2298 u47 47),Z3706⟩,⟨Z352,(R u98 Z1740 98),(R Z2644 u123 123),Z3913⟩,⟨Z622,(R u98 Z1938 98),Z2904,Z3996⟩,⟨Z922,Z2093,Z3359,Z4107⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1290 18),(R u127 Z2427 127),Z3765⟩,⟨(R u1 Z420 1),Z1780,Z2691,(R Z3933 u76 76)⟩,⟨Z752,Z1989,(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨Z965,(R u98 Z2158 98),Z3493,(R Z4125 u109 109)⟩⟩,⟨⟨Z303,(R (R Z1390 u95 95) u123 123),Z2479,Z3828⟩,⟨Z515,(R u34 Z1811 34),Z2739,(R Z3954 u78 78)⟩,⟨Z784,Z2021,(R (R Z3118 u123 123) u128 128),Z4042⟩,⟨Z1021,(R Z2217 u123 123),Z3543,Z4145⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1177 u95 95),Z2257,Z3641⟩,⟨Z335,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2594,(R Z3895 u76 76)⟩,⟨(R Z561 u76 76),Z1894,(R u127 Z2847 127),Z3978⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,Z3323,Z4081⟩⟩,⟨⟨Z139,Z1218,Z2333,Z3722⟩,⟨Z386,Z1751,Z2652,(R (R Z3918 u76 76) u78 78)⟩,⟨(R u93 Z656 93),(R u98 Z1949 98),(R Z2910 u128 128),Z4006⟩,⟨Z941,(R (R Z2115 u97 97) u109 109),Z3422,Z4111⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1308 18),(R (R Z2456 u47 47) u64 64),Z3784⟩,⟨(R u65 Z446 65),Z1790,Z2696,(R Z3937 u76 76)⟩,⟨Z768,Z2006,(R u126 Z2992 126),Z4027⟩,⟨Z970,(R (R Z2193 u47 47) u59 59),Z3500,(R Z4129 u109 109)⟩⟩,⟨⟨Z310,Z1400,(R Z2486 u128 128),Z3832⟩,⟨Z520,(R u98 Z1826 98),(R Z2750 u125 125),(R Z3958 u78 78)⟩,⟨Z788,Z2031,(R Z3123 u128 128),Z4046⟩,⟨(R u93 Z1064 93),(R Z2222 u123 123),Z3572,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R Z2273 u76 76),Z3670⟩,⟨Z342,(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨Z572,Z1905,Z2855,Z3983⟩,⟨(R u82 (R u65 Z864 65) 82),Z2063,Z3328,Z4093⟩⟩,⟨⟨Z173,(R (R Z1232 u86 86) u96 96),Z2344,Z3741⟩,⟨Z401,Z1765,Z2673,(R Z3923 u76 76)⟩,⟨(R Z695 u30 30),Z1965,(R u61 Z2929 61),Z4010⟩,⟨Z951,(R u34 Z2131 34),Z3458,Z4116⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1366 u31 31) u59 59),Z2462,Z3792⟩,⟨(R u65 Z452 65),(R Z1795 u97 97),(R u61 Z2705 61),(R Z3943 u78 78)⟩,⟨(R Z776 u95 95),Z2010,(R Z3015 u90 90),Z4031⟩,⟨(R u82 Z999 82),Z2198,Z3519,Z4135⟩⟩,⟨⟨Z317,Z1413,Z2525,Z3854⟩,⟨Z529,(R u98 Z1837 98),(R Z2778 u62 62),Z3964⟩,⟨Z792,Z2041,(R (R u61 (R Z3149 u29 29) 61) u62 62),(R Z4067 u96 96)⟩,⟨(R u18 Z1077 18),Z2230,Z3579,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4163,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1135,Z2240,Z3617⟩,⟨Z328,(R u94 (R u93 Z1478 93) 94),(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z554,Z1852,(R Z2802 u86 86),(R Z3971 u109 109)⟩,⟨Z797,Z2046,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1191,(R u61 Z2293 61),Z3688⟩,⟨Z348,(R u98 Z1736 98),Z2633,(R Z3908 u109 109)⟩,⟨Z618,(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),Z3993⟩,⟨(R u82 Z909 82),Z2077,Z3341,(R Z4104 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R u127 Z2416 127),Z3762⟩,⟨(R u1 Z411 1),Z1777,Z2682,(R (R Z3930 u76 76) u109 109)⟩,⟨(R (R Z749 u31 31) u47 47),Z1985,Z2958,(R Z4019 u96 96)⟩,⟨Z962,(R u98 Z2151 98),Z3465,Z4121⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z1381,Z2472,Z3817⟩,⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R u34 Z1801 34),Z2732,(R Z3950 u78 78)⟩,⟨Z781,Z2017,(R (R Z3096 u59 59) u64 64),Z4039⟩,⟨(R u82 Z1010 82),Z2209,Z3539,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1155 u31 31) u55 55),Z2252,Z3632⟩,⟨Z332,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3872⟩,⟨Z558,Z1877,(R u127 Z2841 127),Z3975⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z2053,Z3318,(R Z4076 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1202,Z2329,Z3716⟩,⟨Z353,(R u98 Z1742 98),(R Z2645 u123 123),Z3914⟩,⟨Z625,(R u98 Z1942 98),(R Z2906 u128 128),(R Z3997 u109 109)⟩,⟨Z934,Z2100,Z3385,Z4108⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1296 18),(R u127 Z2428 127),Z3769⟩,⟨(R u1 Z423 1),Z1781,Z2692,(R Z3934 u76 76)⟩,⟨Z755,Z1999,(R (R Z2964 u123 123) u125 125),(R Z4024 u109 109)⟩,⟨Z966,(R u98 Z2160 98),Z3495,(R Z4126 u109 109)⟩⟩,⟨⟨Z306,(R (R Z1392 u95 95) u123 123),(R Z2482 u128 128),Z3829⟩,⟨Z517,(R u34 Z1812 34),Z2745,(R Z3955 u78 78)⟩,⟨Z785,Z2025,(R (R Z3119 u123 123) u128 128),Z4043⟩,⟨Z1023,(R Z2219 u123 123),Z3559,Z4146⟩⟩⟩,⟨⟨⟨Z88,(R Z1179 u95 95),Z2261,Z3642⟩,⟨Z336,(R (R Z1631 u31 31) u64 64),Z2604,(R Z3896 u78 78)⟩,⟨(R Z562 u76 76),(R (R Z1899 u97 97) u109 109),(R u127 Z2849 127),Z3979⟩,⟨(R u18 (R u1 Z840 1) 18),Z2057,Z3324,(R Z4083 u109 109)⟩⟩,⟨⟨Z141,Z1227,Z2336,Z3724⟩,⟨Z387,Z1754,Z2653,(R Z3919 u76 76)⟩,⟨(R u93 Z658 93),(R u98 Z1950 98),(R Z2911 u128 128),Z4007⟩,⟨Z948,Z2117,Z3434,Z4112⟩⟩,⟨⟨(R u65 Z232 65),Z1341,(R (R Z2458 u47 47) u64 64),Z3787⟩,⟨(R u65 Z447 65),Z1791,Z2697,(R Z3938 u76 76)⟩,⟨(R Z773 u95 95),Z2007,Z2994,Z4028⟩,⟨(R u18 Z981 18),(R (R Z2195 u47 47) u59 59),Z3505,(R Z4130 u109 109)⟩⟩,⟨⟨Z314,Z1401,(R Z2487 u128 128),Z3842⟩,⟨Z521,(R u98 Z1827 98),(R Z2751 u125 125),(R Z3959 u78 78)⟩,⟨Z789,Z2033,(R u63 (R u61 Z3135 61) 63),Z4047⟩,⟨Z1065,Z2223,Z3575,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1184,(R Z2275 u76 76),Z3680⟩,⟨Z343,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨Z585,(R u34 Z1910 34),Z2859,Z3984⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3333,Z4095⟩⟩,⟨⟨Z186,Z1235,(R u126 Z2367 126),Z3756⟩,⟨Z402,Z1766,Z2678,(R (R Z3925 u76 76) u96 96)⟩,⟨Z724,(R (R Z1979 u47 47) u55 55),(R u61 Z2931 61),Z4011⟩,⟨Z952,(R u34 Z2134 34),Z3460,Z4117⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1367 u31 31) u59 59),Z2463,Z3795⟩,⟨Z455,(R Z1796 u97 97),(R u61 Z2708 61),(R Z3944 u78 78)⟩,⟨Z777,Z2011,Z3071,Z4032⟩,⟨(R u82 Z1000 82),Z2200,Z3521,Z4136⟩⟩,⟨⟨Z318,Z1429,(R Z2537 u97 97),Z3858⟩,⟨Z531,(R u98 Z1839 98),(R u126 Z2781 126),(R Z3966 u96 96)⟩,⟨Z793,Z2042,(R u126 Z3220 126),(R Z4068 u96 96)⟩,⟨(R u18 Z1082 18),Z2231,Z3613,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),Z2242,Z3618⟩,⟨Z329,(R u94 (R u93 Z1479 93) 94),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z555,Z1854,(R u127 Z2834 127),Z3972⟩,⟨Z812,Z2047,(R u127 Z3260 127),(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z125 65),Z1192,(R u61 Z2295 61),Z3691⟩,⟨Z350,(R u98 Z1737 98),(R Z2641 u123 123),Z3909⟩,⟨Z619,(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),Z3994⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2080,Z3351,Z4105⟩⟩,⟨⟨(R u1 Z211 1),(R u93 Z1280 93),(R u127 Z2418 127),Z3763⟩,⟨(R u1 Z414 1),Z1778,Z2683,(R Z3931 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),Z1986,(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨Z963,(R u98 Z2154 98),Z3467,Z4122⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),(R Z1388 u95 95),Z2474,Z3823⟩,⟨Z512,(R u34 Z1802 34),Z2733,(R (R Z3951 u78 78) u109 109)⟩,⟨Z782,Z2019,Z3111,(R Z4040 u109 109)⟩,⟨(R u82 Z1011 82),Z2211,Z3540,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1159,Z2254,Z3635⟩,⟨Z333,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R Z559 u76 76),Z1881,(R u127 Z2843 127),Z3976⟩,⟨(R u18 (R u1 Z833 1) 18),Z2054,Z3319,(R Z4077 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1214,Z2330,Z3719⟩,⟨Z377,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2646 u123 123),Z3915⟩,⟨Z631,(R u98 Z1943 98),(R Z2907 u128 128),(R Z3998 u109 109)⟩,⟨Z935,Z2106,Z3395,Z4109⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),(R Z2430 u109 109),Z3773⟩,⟨(R u1 Z426 1),Z1782,Z2693,(R Z3935 u76 76)⟩,⟨Z761,Z2002,Z2965,Z4025⟩,⟨Z967,Z2170,Z3496,(R Z4127 u109 109)⟩⟩,⟨⟨Z308,(R (R Z1393 u95 95) u123 123),(R Z2484 u128 128),Z3830⟩,⟨Z518,(R u34 Z1813 34),(R Z2747 u125 125),(R Z3956 u78 78)⟩,⟨Z786,Z2026,(R (R Z3120 u123 123) u128 128),Z4044⟩,⟨(R Z1048 u29 29),(R Z2220 u123 123),Z3560,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1180 u95 95),Z2266,Z3644⟩,⟨Z340,(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3897⟩,⟨(R Z563 u76 76),(R (R Z1900 u97 97) u109 109),(R u127 Z2850 127),Z3981⟩,⟨(R u82 (R u65 Z859 65) 82),Z2059,Z3325,Z4085⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1229 u86 86) u96 96),Z2338,Z3733⟩,⟨Z399,Z1763,Z2655,(R Z3921 u76 76)⟩,⟨(R (R Z666 u78 78) u109 109),Z1958,Z2912,Z4008⟩,⟨Z949,(R u34 Z2119 34),Z3439,(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1363 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3789⟩,⟨(R u65 Z449 65),Z1792,Z2699,(R Z3940 u78 78)⟩,⟨(R Z774 u95 95),Z2008,(R u126 Z2997 126),Z4029⟩,⟨(R u82 Z997 82),(R (R Z2196 u47 47) u59 59),Z3506,(R Z4131 u109 109)⟩⟩,⟨⟨Z315,Z1404,Z2488,Z3848⟩,⟨Z522,(R u98 Z1828 98),(R Z2752 u125 125),Z3962⟩,⟨Z790,Z2039,(R u63 (R u61 Z3136 61) 63),Z4048⟩,⟨(R u93 Z1069 93),Z2226,Z3577,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1186,(R u61 Z2282 61),Z3683⟩,⟨Z344,(R u34 Z1723 34),Z2621,Z3904⟩,⟨Z586,(R u34 Z1916 34),Z2878,(R Z3987 u96 96)⟩,⟨(R u18 Z894 18),Z2065,Z3335,Z4097⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1260 u29 29),(R u126 Z2369 126),Z3758⟩,⟨Z403,Z1768,Z2679,(R Z3926 u76 76)⟩,⟨Z735,(R (R Z1982 u47 47) u55 55),Z2946,Z4012⟩,⟨Z953,(R u34 Z2137 34),Z3462,Z4118⟩⟩,⟨⟨Z244,Z1369,Z2465,Z3810⟩,⟨Z460,(R Z1798 u97 97),(R u61 Z2720 61),(R (R Z3946 u78 78) u96 96)⟩,⟨Z778,Z2013,(R (R Z3092 u59 59) u64 64),(R Z4035 u96 96)⟩,⟨(R u82 Z1007 82),Z2201,Z3524,Z4137⟩⟩,⟨⟨Z319,(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z2538 u97 97),Z3860⟩,⟨Z534,(R u98 Z1840 98),Z2782,Z3967⟩,⟨Z794,Z2043,(R u126 (R u94 Z3221 94) 126),(R (R Z4069 u96 96) u109 109)⟩,⟨(R u18 Z1083 18),Z2233,Z3614,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1153 u31 31) u55 55),Z2243,Z3619⟩,⟨Z330,(R u94 (R u93 Z1481 93) 94),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z556,Z1866,(R u127 Z2837 127),Z3973⟩,⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z2051,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),Z1197,(R u61 Z2296 61),Z3701⟩,⟨Z351,(R u98 Z1739 98),(R Z2642 u123 123),Z3912⟩,⟨Z620,(R u98 Z1937 98),Z2897,Z3995⟩,⟨Z917,Z2089,Z3355,Z4106⟩⟩,⟨⟨(R u1 Z213 1),(R Z1285 u90 90),(R u127 Z2425 127),Z3764⟩,⟨(R u1 Z417 1),Z1779,Z2690,(R Z3932 u76 76)⟩,⟨Z751,Z1988,(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨Z964,(R u98 Z2157 98),Z3488,(R Z4124 u109 109)⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),Z2476,Z3826⟩,⟨Z513,(R u34 Z1810 34),Z2736,(R Z3952 u78 78)⟩,⟨Z783,Z2020,Z3117,Z4041⟩,⟨(R u82 Z1012 82),Z2214,Z3542,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1176 u95 95),Z2255,Z3639⟩,⟨Z334,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R Z560 u76 76),Z1888,(R u127 Z2846 127),Z3977⟩,⟨(R u18 (R u1 Z836 1) 18),Z2055,Z3321,Z4079⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2331,Z3721⟩,⟨Z378,Z1746,Z2647,Z3916⟩,⟨Z633,(R u98 Z1948 98),(R Z2909 u128 128),Z4000⟩,⟨Z938,(R (R Z2112 u97 97) u109 109),Z3399,Z4110⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),Z2435,Z3774⟩,⟨(R u65 Z443 65),Z1789,Z2695,(R Z3936 u76 76)⟩,⟨Z765,Z2005,(R Z2990 u62 62),Z4026⟩,⟨Z969,(R (R Z2191 u47 47) u59 59),Z3498,(R Z4128 u109 109)⟩⟩,⟨⟨Z309,Z1394,(R Z2485 u128 128),Z3831⟩,⟨Z519,(R u34 Z1814 34),(R Z2748 u125 125),(R Z3957 u78 78)⟩,⟨Z787,Z2028,(R (R Z3122 u123 123) u128 128),Z4045⟩,⟨(R u93 Z1063 93),(R Z2221 u123 123),Z3561,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1181 u95 95),(R Z2271 u76 76),Z3649⟩,⟨Z341,(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨Z571,(R (R Z1903 u97 97) u109 109),(R u127 Z2852 127),Z3982⟩,⟨(R u82 (R u65 Z862 65) 82),Z2060,Z3327,Z4091⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1230 u86 86) u96 96),Z2342,Z3735⟩,⟨Z400,Z1764,Z2664,(R Z3922 u76 76)⟩,⟨(R Z694 u30 30),Z1959,(R u61 Z2919 61),Z4009⟩,⟨Z950,(R u34 Z2128 34),Z3452,Z4115⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1364 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3791⟩,⟨(R u65 Z450 65),(R Z1794 u97 97),Z2700,(R Z3942 u78 78)⟩,⟨(R Z775 u95 95),Z2009,(R u126 Z3003 126),Z4030⟩,⟨(R u82 Z998 82),Z2197,Z3517,Z4134⟩⟩,⟨⟨Z316,Z1407,Z2513,Z3849⟩,⟨Z524,(R u98 Z1836 98),Z2753,Z3963⟩,⟨Z791,Z2040,(R u63 (R u61 Z3138 61) 63),(R Z4065 u96 96)⟩,⟨(R Z1072 u86 86),Z2229,Z3578,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1187,(R u61 Z2284 61),Z3684⟩,⟨Z345,(R u34 (R Z1729 u2 2) 34),Z2630,Z3906⟩,⟨Z588,(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),(R Z3988 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2067,Z3337,Z4099⟩⟩,⟨⟨Z194,(R u93 Z1273 93),(R (R Z2377 u78 78) u109 109),Z3760⟩,⟨Z404,Z1769,Z2680,(R Z3928 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1983 u47 47) u55 55),Z2947,Z4014⟩,⟨Z960,(R u98 Z2145 98),Z3463,Z4119⟩⟩,⟨⟨Z249,Z1370,Z2466,Z3813⟩,⟨Z471,Z1799,Z2727,(R Z3947 u78 78)⟩,⟨Z779,Z2014,(R (R Z3093 u59 59) u64 64),Z4036⟩,⟨(R u82 Z1008 82),Z2205,Z3525,Z4138⟩⟩,⟨⟨Z320,(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z2539 u97 97),Z3861⟩,⟨Z550,(R u98 Z1841 98),(R u126 Z2787 126),Z3969⟩,⟨Z795,Z2044,(R u126 (R u94 Z3222 94) 126),(R Z4070 u96 96)⟩,⟨(R u18 Z1089 18),Z2235,Z3615,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
