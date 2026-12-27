import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2565408 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133051108442136) (lf 155655) (lf 155655)) (lf 1859747) (lf 50033081294923) (lf 9298240007368016167116)) (node (node (lf 43432789794827) (lf 113261375242286) (lf 43432789794827) (lf 43432789794827)) (lf 3288703019) (lf 132506252353741) (lf 8120901689)) (node (node (lf 1302681) (lf 15033213024) (lf 1302681) (lf 1302681)) (lf 1482805) (lf 123709622395033) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 4094124061) (lf 123709555343520) (lf 3359083))) (node (node (node (lf 9597689991) (lf 133051376877596) (lf 9597689991) (lf 9597689991)) (lf 1026919682631073954) (lf 1053962173263995018) (lf 16175145169)) (node (node (lf 113811198697607) (lf 12214640694) (lf 113811198697607) (lf 113811198697607)) (lf 15906218125) (lf 14698586323) (lf 139104664527037)) (node (node (lf 10330573015638421438472) (lf 16644874360) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16443220149) (lf 120960977551514) (lf 3326269)) (node (lf 1288047087694594062) (lf 851282596235411612) (lf 7047274535) (lf 3342709))) (node (node (node (lf 1138699) (lf 131951999451166) (lf 1138699) (lf 1138699)) (lf 7046766631) (lf 14832738445) (lf 134156727763122)) (node (node (lf 7674638256168252850316) (lf 131953878499386) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688721) (lf 7852433429) (lf 3547567)) (node (node (lf 32437673615379) (lf 138554706460786) (lf 32437673615379) (lf 32437673615379)) (lf 8120639541) (lf 123709890978005) (lf 3162443)) (node (lf 53328528793617) (lf 1876169) (lf 59930564976683) (lf 10939924496))) (node (node (node (lf 9887797121270329483274) (lf 1335397) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 58827831877675) (lf 53331750412361) (lf 9150688575524852891828)) (node (node (lf 14161240211) (lf 15369617486) (lf 14161240211) (lf 14161240211)) (lf 1080961229026295952) (lf 53332287234073) (lf 3440927)) (node (lf 120409073885339) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3539291)) (node (lf 123705863954577) (lf 7047094345) (lf 68726792478765) (lf 85772107743256)))) (node (node (node (node (lf 9518817198302440800262) (lf 10940022812) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 434217) (lf 99740291179273090748661770) (lf 1974507)) (node (node (lf 87420906365067) (lf 15369355310) (lf 87420906365067) (lf 87420906365067)) (lf 4094042157) (lf 123709085524113) (lf 136905641107641)) (node (node (lf 12282224787) (lf 131956428636256) (lf 12282224787) (lf 12282224787)) (lf 4094107701) (lf 1794139) (lf 3522863)) (node (lf 121508719730843) (lf 4094074909) (lf 128658163130530) (lf 3539307))) (node (node (node (lf 1171591) (lf 10940039198) (lf 1171591) (lf 1171591)) (lf 56628003266567) (lf 6241787981) (lf 1990771)) (node (node (lf 7600842271574581174410) (lf 131953610063926) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1360113478899417126) (lf 14698569875) (lf 139104597409980)) (node (node (lf 12416393365) (lf 16107044966) (lf 12416393365) (lf 12416393365)) (lf 3825655847) (lf 53332555817045) (lf 3440961)) (node (lf 10805829775) (lf 4094042145) (lf 13208337187768711561254) (lf 3187075))) (node (node (node (lf 9597722763) (lf 11677319203) (lf 9597722763) (lf 9597722763)) (lf 12416524455) (lf 1504246261309063238) (lf 68727597867093)) (node (node (lf 3422773267) (lf 13825065027) (lf 3422773267) (lf 3422773267)) (lf 7583703081) (lf 14832836821) (lf 3326221)) (node (lf 50031738740763) (lf 94300641405253634983526424) (lf 139103053766869) (lf 3457359)) (node (lf 53328528777241) (lf 125358554317000) (lf 1630362445917274154) (lf 9664225296))) (node (node (node (lf 95118293049483) (lf 15704809578) (lf 95118293049483) (lf 95118293049483)) (lf 90068884532266470469812234) (lf 62127843434513) (lf 991335)) (node (node (lf 29138736029715) (lf 133054732320846) (lf 29138736029715) (lf 29138736029715)) (lf 92487031301390908245950482) (lf 16711885013) (lf 3178789)) (node (lf 120407194820747) (lf 103916399648939) (lf 9298154428528259072156) (lf 3408225)) (node (lf 123705863905425) (lf 14027399367) (lf 110016382146554406048989228) (lf 95667712540696)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 120410282221707) (lf 1925295)) (node (node (lf 96216999387271) (lf 133052584837166) (lf 96216999387271) (lf 96216999387271)) (lf 11879686315) (lf 8265082710607389065360) (lf 1121530463204868280)) (node (node (lf 1302663) (lf 835685) (lf 1302663) (lf 1302663)) (lf 7852236853) (lf 1558296054712582170) (lf 3326259)) (node (lf 121508719730837) (lf 95509714816837451367415836) (lf 893029) (lf 3285391))) (node (node (node (lf 9740205152083120300038) (lf 10603749406) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 96218610196615) (lf 14027432139) (lf 7718330451)) (node (node (lf 44533509398541) (lf 12482797626) (lf 44533509398541) (lf 44533509398541)) (lf 11745452199) (lf 1744981) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 131957099724906) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639155) (lf 51133398294557) (lf 3547567)) (node (lf 18144022470681) (lf 175925618933792) (lf 62129454243881) (lf 3416479))) (node (node (node (lf 10403045515) (lf 12482723875) (lf 10403045515) (lf 10403045515)) (lf 11879653513) (lf 14027448523) (lf 136905641320661)) (node (node (lf 1220755) (lf 15704342595) (lf 1220755) (lf 1220755)) (lf 97318524493969) (lf 16443416725) (lf 3424537)) (node (lf 87421711769747) (lf 136901614297257) (lf 139103053766813) (lf 3277139)) (node (lf 2214797329) (lf 12027736542807803314182) (lf 130307900334251) (lf 9664503824))) (node (node (node (lf 112710479126669) (lf 16241680498) (lf 112710479126669) (lf 112710479126669)) (lf 129205167038635) (lf 62128917192721) (lf 843831)) (node (node (lf 99516339658901) (lf 14630559834) (lf 99516339658901) (lf 99516339658901)) (lf 133603213615283) (lf 15101272217) (lf 3309861)) (node (lf 6862900449933387776138) (lf 103366643826858) (lf 1585320401323098144) (lf 3539297)) (node (lf 1008894837687255184) (lf 14564335817) (lf 132507057873069) (lf 113259898847256)))) (node (node (node (node (lf 1105927) (lf 15369207836) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 129207314768011) (lf 1657386792527921232)) (node (node (lf 113811198713999) (lf 12214362166) (lf 113811198713999) (lf 113811198713999)) (lf 12685025453) (lf 63228026200147) (lf 1711436585663037500)) (node (node (lf 1253401) (lf 16108003440) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 121510733373595) (lf 3391803)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 1941733) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 10604027934) (lf 110512261177481) (lf 110512261177481)) (lf 819747502366670982) (lf 14832771277) (lf 134706483585203)) (node (node (lf 114910844559497) (lf 12483076154) (lf 114910844559497) (lf 114910844559497)) (lf 3288719401) (lf 6241853525) (lf 3326211)) (node (node (lf 32437673631771) (lf 133057014022256) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 53332555767837) (lf 3293509)) (node (lf 18144022437905) (lf 811075) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 13624369291) (lf 14630469667) (lf 13624369291) (lf 13624369291)) (lf 15637749897) (lf 13893197967) (lf 139104933028053)) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (lf 132503030800529) (lf 1728711) (lf 3391773)) (node (lf 102814874558611) (lf 833265998702641304) (lf 123709890863261) (lf 3359067)) (node (lf 88521357631641) (lf 113263121064070) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 25840603766799) (lf 16912769148) (lf 25840603766799) (lf 25840603766799)) (lf 129205167022219) (lf 114912858284177) (lf 8121131097)) (node (node (lf 12282175635) (lf 131956025983066) (lf 12282175635) (lf 12282175635)) (lf 133603213598867) (lf 136904298930389) (lf 3309863)) (node (lf 1286173) (lf 102816283967642) (lf 123709890896033) (lf 3178857)) (node (lf 811043) (lf 14564270217) (lf 139104396091597) (lf 15369175064))))) (node (node (node (node (node (lf 286727) (lf 136349643374616) (lf 286727) (lf 286727)) (lf 368675) (lf 58829979639883) (lf 8855504637150434525356)) (node (node (lf 25840603750407) (lf 119858445107246) (lf 25840603750407) (lf 25840603750407)) (lf 4094009387) (lf 123709085556881) (lf 66527500640313)) (node (node (lf 12282175623) (lf 15369764960) (lf 12282175623) (lf 12282175623)) (lf 3825639475) (lf 136904298930329) (lf 3408175)) (node (lf 85837127663781805736230924) (lf 8389107771) (lf 1013430876934635680) (lf 3391851))) (node (node (node (lf 1122439) (lf 136349911810076) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 1679437) (lf 16175145137)) (node (node (lf 113811198828687) (lf 15369420854) (lf 113811198828687) (lf 113811198828687)) (lf 8707709976289488486540) (lf 16309199059) (lf 139104664395965)) (node (node (lf 10330573028833030774804) (lf 16912449637) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 16443154581) (lf 990912328639266970) (lf 3350935)) (node (lf 157232310509582) (lf 1135011022429913260) (lf 6913024071) (lf 3252619))) (node (node (node (lf 1812062219) (lf 133051511095326) (lf 1812062219) (lf 1812062219)) (lf 3825606697) (lf 15906480269) (lf 133605831098546)) (node (node (lf 7674638256168252850312) (lf 133053390143546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702993) (lf 14564368595) (lf 3383707)) (node (node (lf 50029859659795) (lf 138555109113976) (lf 50029859659795) (lf 50029859659795)) (lf 3825541145) (lf 123709890977997) (lf 3293515)) (node (lf 6509830175) (lf 1745101) (lf 58830516477995) (lf 95667175669776))) (node (node (node (lf 86321394720907) (lf 835619) (lf 86321394720907) (lf 86321394720907)) (lf 58827831894059) (lf 62127843434569) (lf 9298262528114529304756)) (node (node (lf 14161436819) (lf 13825261646) (lf 14161436819) (lf 14161436819)) (lf 1466419) (lf 66526963769369) (lf 3473695)) (node (lf 102815008776339) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3244381)) (node (lf 88521223381137) (lf 7047159881) (lf 68727060930637) (lf 86871619387416)))) (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (lf 434221) (lf 120410416455883) (lf 1974479)) (node (node (lf 96216999387275) (lf 11677777966) (lf 96216999387275) (lf 96216999387275)) (lf 3288702989) (lf 132505178546321) (lf 136905574121688)) (node (node (lf 1302675) (lf 133055940280416) (lf 1302675) (lf 1302675)) (lf 3825639445) (lf 51133398212635) (lf 3162419)) (node (lf 103914654638221) (lf 8389107765) (lf 133056209641634) (lf 3244397))) (node (node (node (lf 1368199) (lf 95668115193886) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 7315529805) (lf 7852679251)) (node (node (lf 7600842271574581174406) (lf 133053121708086) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1360113478899417102) (lf 16309182611) (lf 139104597278908)) (node (node (lf 14563877013) (lf 16241279078) (lf 14563877013) (lf 14563877013)) (lf 3691405351) (lf 53332555817037) (lf 3473729)) (node (lf 10671579279) (lf 175925887434800) (lf 1908841) (lf 3219847))) (node (node (node (lf 10403029131) (lf 11678277678) (lf 10403029131) (lf 10403029131)) (lf 11342766217) (lf 1504246261309063182) (lf 68727597867061)) (node (node (lf 5570256915) (lf 14630469699) (lf 5570256915) (lf 5570256915)) (lf 7583703057) (lf 16443449557) (lf 3457297)) (node (lf 50031738707987) (lf 101717107974297) (lf 121510733455517) (lf 3490127)) (node (lf 2214830097) (lf 1630279) (lf 1630361895557480490) (lf 113259361976336))) (node (node (node (lf 112710479093899) (lf 16107044899) (lf 112710479093899) (lf 112710479093899)) (lf 102816082665643) (lf 62128917192781) (lf 991287)) (node (node (lf 46730922074131) (lf 136353267253326) (lf 46730922074131) (lf 46730922074131)) (lf 92487031319405306755432466) (lf 14564368537) (lf 3195173)) (node (lf 120409073901723) (lf 103916399648923) (lf 9298167940976408625308) (lf 3473761)) (node (lf 725166411895472272) (lf 14564270279) (lf 110016824868412175078228012) (lf 100065759117336)))) (node (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 129206375243915) (lf 1695919)) (node (node (lf 113809185431687) (lf 136351119769646) (lf 113809185431687) (lf 113809185431687)) (lf 12684992683) (lf 8855378520966094717072) (lf 136904768684216)) (node (node (lf 1499295) (lf 1876070) (lf 1499295) (lf 1499295)) (lf 12416622771) (lf 1558295504352788506) (lf 3359031)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 958565) (lf 3375473))) (node (node (node (lf 9740205152083657170950) (lf 113260301500446) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 100616656707719) (lf 14832738507) (lf 7718330419)) (node (node (lf 82209907429036952849072140) (lf 113262180548666) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 792729753094504590) (lf 5973385299) (lf 3227907)) (node (node (lf 1269787) (lf 133056611369066) (lf 1269787) (lf 1269787)) (lf 12416639143) (lf 51133398229021) (lf 3178821)) (node (lf 18144022470673) (lf 581699) (lf 108807751456828358694338600) (lf 3473789))) (node (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (lf 15637815465) (lf 14027448519) (lf 136905641320629)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 9003002018649834406036) (lf 3522841)) (node (lf 87421711769739) (lf 136901614297241) (lf 139103322218709) (lf 3293523)) (node (lf 53328528744465) (lf 13893181639) (lf 15772442827) (lf 15369109520))) (node (node (node (lf 112711552966797) (lf 16643981347) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498123) (lf 123709085573325) (lf 1684412238985478198)) (node (node (lf 117108525703317) (lf 15369715802) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 16711885001) (lf 3326245)) (node (lf 8043492070650799079562) (lf 103366643826842) (lf 1585320401323032608) (lf 3309923)) (node (lf 319523) (lf 15638077641) (lf 139104127639757) (lf 119856968712216)))) (node (node (node (node (lf 2617319431) (lf 10469818396) (lf 2617319431) (lf 2617319431)) (lf 1482925) (lf 1053962173398221003) (lf 1657386792527921200)) (node (node (lf 96217938911371) (lf 113261912113206) (lf 96217938911371) (lf 96217938911371)) (lf 11879686285) (lf 50033483997203) (lf 1711436585662906428)) (node (node (lf 31337759285257) (lf 16241279077) (lf 31337759285257) (lf 31337759285257)) (lf 12685090997) (lf 120960977617098) (lf 3506491)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 2007269) (lf 3506545))) (node (node (node (lf 900803498022609030) (lf 15369224222) (lf 900803498022609030) (lf 900803498022609030)) (lf 1384489) (lf 15906513101) (lf 133605898215603)) (node (node (lf 6493974569610265067656) (lf 15369453626) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 7852466261) (lf 3350935)) (node (node (lf 50029859676187) (lf 136355548954736) (lf 50029859676187) (lf 50029859676187)) (lf 3825655833) (lf 68725987057741) (lf 3342661)) (node (lf 2214846489) (lf 11953940565911115726914) (lf 136904835670185) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 14631067738) (lf 13624500363) (lf 13624500363)) (lf 8560118009301034123400) (lf 936862535504150670) (lf 139104933028021)) (node (node (lf 1466515) (lf 119860592590926) (lf 1466515) (lf 1466515)) (lf 797232803100295312) (lf 14497235142) (lf 3522845)) (node (lf 120407060603027) (lf 1116994424494424216) (lf 139103322218653) (lf 3391835)) (node (lf 88521357631633) (lf 1646665) (lf 68727060930667) (lf 133050571571216))) (node (node (node (lf 43432789811215) (lf 100067235512366) (lf 43432789811215) (lf 43432789811215)) (lf 6862972516324592599178) (lf 132506252353743) (lf 8121131065)) (node (node (lf 1253523) (lf 133055537627226) (lf 1253523) (lf 1253523)) (lf 6863008549520194945170) (lf 123709622493337) (lf 3162411)) (node (lf 51131384569883) (lf 1548349) (lf 123709823844560) (lf 3211625)) (node (lf 1368227) (lf 15638012041) (lf 139104396091565) (lf 10201382936))))) (node (node (node (node (node (lf 548871) (lf 138548666662936) (lf 548871) (lf 548871)) (lf 434211) (lf 50033081278475) (lf 9298226494919463764140)) (node (node (lf 43432789794823) (lf 123156980039726) (lf 43432789794823) (lf 43432789794823)) (lf 3020251149) (lf 132505178579089) (lf 136905641238745)) (node (node (lf 1253511) (lf 15033221216) (lf 1253511) (lf 1253511)) (lf 4094074931) (lf 136903761928345) (lf 3457327)) (node (lf 103914654638235) (lf 33539064504349) (lf 1859683) (lf 3457387))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 56628003282983) (lf 5436448843) (lf 132507057856721)) (node (node (lf 6420178585566483398790) (lf 12214648886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1433647) (lf 133605361361107) (lf 139104127525053)) (node (node (lf 10805780629) (lf 16913309820) (lf 10805780629) (lf 10805780629)) (lf 1499191) (lf 120410617757850) (lf 3375425)) (node (lf 10805829787) (lf 1135011022027194524) (lf 6913024039) (lf 3342711))) (node (node (node (lf 2885804043) (lf 136350046027806) (lf 2885804043) (lf 2885804043)) (lf 7046897705) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703085) (lf 14832804051) (lf 3293449)) (node (lf 32437673615371) (lf 8120639529) (lf 139103322218715) (lf 3359055)) (node (lf 18143888220177) (lf 1876173) (lf 1630362445917470794) (lf 100065222246416))) (node (node (node (lf 95117487743115) (lf 1335398) (lf 95117487743115) (lf 95117487743115)) (lf 90067113590792198824411146) (lf 62128917192783) (lf 9298276040562678857908)) (node (node (lf 1220629) (lf 128656685744206) (lf 1220629) (lf 1220629)) (lf 63225878454323) (lf 12691900403601361141784) (lf 3490079)) (node (lf 120407194820755) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3318163)) (node (lf 123705863938201) (lf 5973286921) (lf 68727060930605) (lf 10200834072)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 113813212455051) (lf 1974447)) (node (node (lf 113809185431691) (lf 128654538260526) (lf 113809185431691) (lf 113809185431691)) (lf 7315267629) (lf 132506252353681) (lf 136905574121656)) (node (node (lf 1499283) (lf 136354475212896) (lf 1499283) (lf 1499283)) (lf 7852204085) (lf 1558296054712647754) (lf 3277107)) (node (lf 121506840682637) (lf 8389107757) (lf 827491) (lf 3309933))) (node (node (node (lf 1630343) (lf 100066161770526) (lf 1630343) (lf 1630343)) (lf 88859811120682653817520134) (lf 5436448781) (lf 7852679219)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 1360113478899384334) (lf 133605361344659) (lf 139104060407996)) (node (node (lf 12416458905) (lf 16643981414) (lf 12416458905) (lf 12416458905)) (lf 1396146674501828646) (lf 68725987057755) (lf 3506497)) (node (lf 87971601793166) (lf 175925887434784) (lf 66528037642343) (lf 3375485))) (node (node (node (lf 11476770955) (lf 12214255651) (lf 11476770955) (lf 11476770955)) (lf 15637749927) (lf 1504246261309030414) (lf 112434528969722038816768052)) (node (node (lf 5570453523) (lf 15033172035) (lf 5570453523) (lf 5570453523)) (lf 97318524526737) (lf 16443482325) (lf 3490065)) (node (lf 50031738707979) (lf 136901614297269) (lf 139103053766861) (lf 3539279)) (node (lf 53328528777233) (lf 56630151028807) (lf 15906726115) (lf 119856431841296))) (node (node (node (lf 112711552835723) (lf 16107462768) (lf 112711552835723) (lf 112711552835723)) (lf 96218878664843) (lf 53331750395921) (lf 942183)) (node (node (lf 29139004497941) (lf 138552290541646) (lf 29139004497941) (lf 29139004497941)) (lf 102816619602099) (lf 15101272265) (lf 3227941)) (node (lf 120409073868947) (lf 103916399583387) (lf 1843297) (lf 3490145)) (node (lf 1008894837821505688) (lf 15638012103) (lf 110016824881924623227781164) (lf 102264782405656)))) (node (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 120410416439435) (lf 131957100495022)) (node (node (lf 96217938927759) (lf 138550143057966) (lf 96217938927759) (lf 96217938927759)) (lf 11611234445) (lf 8855446076609772716176) (lf 2072701)) (node (node (lf 1499271) (lf 15705350250) (lf 1499271) (lf 1499271)) (lf 12685058227) (lf 121510733439179) (lf 3211577)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 1876195) (lf 3408241))) (node (node (node (lf 84122371432583) (lf 119857371365406) (lf 84122371432583) (lf 84122371432583)) (lf 100617059360903) (lf 15906480331) (lf 7718199347)) (node (node (lf 82209907429036952849072136) (lf 119859250413626) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 7852433491) (lf 3260675)) (node (node (lf 17044376608787) (lf 136355146301546) (lf 17044376608787) (lf 17044376608787)) (lf 12282388647) (lf 68725718605853) (lf 3195205)) (node (lf 2214846493) (lf 614467) (lf 136905372803273) (lf 3506557))) (node (node (node (lf 13624270987) (lf 1335363) (lf 13624270987) (lf 13624270987)) (lf 12416524425) (lf 14027448463) (lf 139104664576213)) (node (node (lf 12013707411) (lf 16241279043) (lf 12013707411) (lf 12013707411)) (lf 132503030849681) (lf 1777875) (lf 3244315)) (node (lf 102815008792731) (lf 136901614280857) (lf 123709890928797) (lf 3342675)) (node (lf 6509830169) (lf 13490512007) (lf 15772442795) (lf 9664512016))) (node (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 102816082649227) (lf 114912858316945) (lf 2039929)) (node (node (lf 954862087250813074) (lf 14630568026) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213631667) (lf 14564270233) (lf 3162407)) (node (lf 8043618172539944263826) (lf 103366643761306) (lf 1585320401054597152) (lf 3342691)) (node (lf 352291) (lf 14027399305) (lf 139104127639725) (lf 123155503644696)))) (node (node (node (node (lf 2617368583) (lf 128653330300956) (lf 2617368583) (lf 2617368583)) (lf 1876141) (lf 981897982156300426) (lf 1657386792527724592)) (node (node (lf 113810124955787) (lf 119858981978166) (lf 113810124955787) (lf 113810124955787)) (lf 15906250925) (lf 63228026183699) (lf 1711436585126035516)) (node (node (lf 48932092846101) (lf 16242221170) (lf 48932092846101) (lf 48932092846101)) (lf 16443187381) (lf 990912328639266970) (lf 3522875)) (node (lf 1302559) (lf 139100905971869) (lf 7047274595) (lf 3539313))) (node (node (node (lf 900812294115631238) (lf 10604036126) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670247) (lf 14027432077) (lf 134156727894226)) (node (node (lf 7674566190327676371080) (lf 12483084346) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719377) (lf 5973385237) (lf 3482023)) (node (node (lf 50029725442067) (lf 138554572243056) (lf 50029725442067) (lf 50029725442067)) (lf 8120639543) (lf 68725987057693) (lf 3162439)) (node (lf 53328528793625) (lf 1679561) (lf 1080992018976014504) (lf 85771570872336))) (node (node (node (lf 7453250302387237781643) (lf 15033172003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1400875) (lf 1712209) (lf 136905641074869)) (node (node (lf 1728659) (lf 123159127523406) (lf 1728659) (lf 1728659)) (lf 1080961229026328744) (lf 1777753) (lf 3359007)) (node (lf 102814874558603) (lf 1531963) (lf 139103053717661) (lf 3473755)) (node (lf 123705863954589) (lf 5436416071) (lf 62129722712141) (lf 136349106503696))) (node (node (node (lf 43433863553039) (lf 102266258800686) (lf 43433863553039) (lf 43433863553039)) (lf 8633859947400709554314) (lf 123709085573265) (lf 8121032793)) (node (node (lf 10671562887) (lf 136354072559706) (lf 10671562887) (lf 10671562887)) (lf 8929043885775664726162) (lf 136903762026649) (lf 3244331)) (node (lf 85835946946058649289785356) (lf 4094124085) (lf 123709823844512) (lf 3309929)) (node (lf 1400995) (lf 8560262142083443769480) (lf 132507057627309) (lf 128653061865496))))) (node (node (node (node (node (lf 155659) (lf 86871887822876) (lf 155659) (lf 155659)) (lf 368681) (lf 99739700883462732043010058) (lf 9298240007367613317292)) (node (node (lf 43433863667727) (lf 11677769774) (lf 43433863667727) (lf 43433863667727)) (lf 7315234859) (lf 132506252353737) (lf 136905641238713)) (node (node (lf 1499289) (lf 128657893703776) (lf 1499289) (lf 1499289)) (lf 7852171315) (lf 9150593986187708924056) (lf 3506479)) (node (lf 121506840682651) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3506539))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 6241755211) (lf 1085497268139327664)) (node (node (lf 7600842263877932630150) (lf 128655075131446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189349391) (lf 16309248211) (lf 139104597410012)) (node (node (lf 10268876937) (lf 15704342630) (lf 10268876937) (lf 10268876937)) (lf 3825655859) (lf 1810525) (lf 3408193)) (node (lf 88521357615247) (lf 4094107697) (lf 6912794663) (lf 3449251))) (node (node (node (lf 2885902347) (lf 138549069316126) (lf 2885902347) (lf 2885902347)) (lf 11879653543) (lf 1695823) (lf 68727329415221)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 3288670225) (lf 16443416787) (lf 3293453)) (node (lf 50029859659787) (lf 8120639513) (lf 123709890977949) (lf 3408207)) (node (lf 2214830105) (lf 1876181) (lf 1630362445917470762) (lf 102264245534736))) (node (node (node (lf 112709673787531) (lf 15704342563) (lf 112709673787531) (lf 112709673787531)) (lf 90068884478223274941366282) (lf 53331750412305) (lf 991347)) (node (node (lf 15944596496403) (lf 131955220676686) (lf 15944596496403) (lf 15944596496403)) (lf 63225878437907) (lf 15101272277) (lf 3522847)) (node (lf 102815008776331) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3375457)) (node (lf 123705863938193) (lf 99135754527527676485877768) (lf 68726792233005) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 129207314784459) (lf 1925327)) (node (node (lf 87420906365063) (lf 131953073193006) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 8855446076609906966728) (lf 136905573990584)) (node (node (lf 12282224775) (lf 138553498501216) (lf 12282224775) (lf 12282224775)) (lf 4094074901) (lf 1558296054712647706) (lf 3309875)) (node (lf 121508719763613) (lf 8389107741) (lf 860261) (lf 3342701))) (node (node (node (lf 1122313) (lf 102265185058846) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 7315628109) (lf 64329148424243)) (node (node (lf 44531361898509) (lf 138550679928886) (lf 44531361898509) (lf 44531361898509)) (lf 1360112928808026126) (lf 1089990970819895442) (lf 3162371)) (node (node (lf 14563877001) (lf 16912449638) (lf 14563877001) (lf 14563877001)) (lf 101717107957927) (lf 53332555816989) (lf 3522881)) (node (lf 1318945) (lf 175925887369248) (lf 62129454243913) (lf 3391869))) (node (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (lf 12416589993) (lf 1504245711217672206) (lf 139104933028083)) (node (node (lf 10109185075051814354963) (lf 835651) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 132503030849709) (lf 14832803989) (lf 3424531)) (node (lf 85231410240267290920763402) (lf 101717107875993) (lf 121510733389981) (lf 3162451)) (node (lf 6509830173) (lf 56630151012359) (lf 15906726059) (lf 123154966773776))) (node (node (node (lf 95118293082253) (lf 16241279011) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431499) (lf 62128917192777) (lf 942135)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 133602945179827) (lf 16711950553) (lf 3260709)) (node (lf 120409073868939) (lf 102816351084699) (lf 1585320401323098192) (lf 3514795)) (node (lf 1008894837821472912) (lf 13490512009) (lf 132507057873101) (lf 10201096216)))) (node (node (node (node (lf 89070240874630) (lf 123155772080156) (lf 89070240874630) (lf 89070240874630)) (lf 1482921) (lf 129206509461643) (lf 1974385)) (node (node (lf 113810124972175) (lf 102266795671606) (lf 113810124972175) (lf 113810124972175)) (lf 15906218155) (lf 1728595) (lf 1711436585663037532)) (node (node (lf 819742003801768070) (lf 16107044965) (lf 819742003801768070) (lf 819742003801768070)) (lf 12148170901) (lf 121510733439131) (lf 3359035)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 1908965) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 123155906297886) (lf 110511187435657) (lf 110511187435657)) (lf 783718705347707014) (lf 13758980237) (lf 134706483716307)) (node (node (lf 97316510998665) (lf 123157785346106) (lf 97316510998665) (lf 97316510998665)) (lf 3288719405) (lf 5704933397) (lf 3293443)) (node (node (lf 17044376608779) (lf 138554169589866) (lf 17044376608779) (lf 17044376608779)) (lf 101167352135846) (lf 68725987057749) (lf 3227973)) (node (lf 53328528793629) (lf 680003) (lf 136905372803241) (lf 3539325))) (node (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (lf 15637881001) (lf 13893198023) (lf 139104664576181)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 1777863) (lf 3375389)) (node (lf 120407194837147) (lf 136901614182553) (lf 139103322218701) (lf 3211609)) (node (lf 6509830161) (lf 13893165191) (lf 1062978719843958954) (lf 128652524994576))) (node (node (node (lf 43431850270727) (lf 16912449571) (lf 43431850270727) (lf 43431850270727)) (lf 129205167055019) (lf 123709085573321) (lf 8121131113)) (node (node (lf 954862087519248530) (lf 128657491050586) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945163411) (lf 16711884953) (lf 3211559)) (node (lf 8043618172539944263818) (lf 846779546229620890) (lf 123709890961569) (lf 3359079)) (node (lf 417827) (lf 15638143177) (lf 130307900154029) (lf 10201374744)))) (node (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (lf 1876149) (lf 1053955576194228362) (lf 1657386792259289136)) (node (node (lf 113811198697611) (lf 123157516910646) (lf 113811198697611) (lf 113811198697611)) (lf 15906349229) (lf 12470512450370236071954) (lf 139104664527069)) (node (node (lf 48932092846089) (lf 16643981413) (lf 48932092846089) (lf 48932092846089)) (lf 12685058197) (lf 120960977617050) (lf 3277117)) (node (lf 157232310509594) (lf 139100905906333) (lf 7047274567) (lf 3309941))) (node (node (node (lf 900812294652502150) (lf 128653464518686) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825541159) (lf 15906611405) (lf 134156727894194)) (node (node (lf 7674638247921714299016) (lf 128655343566906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703087) (lf 6241820693) (lf 3514795)) (node (node (lf 50031738724379) (lf 136355683172466) (lf 50031738724379) (lf 50031738724379)) (lf 3825639449) (lf 105181121517887267174711324) (lf 3375433)) (node (lf 2214846481) (lf 1745097) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (lf 58827026571307) (lf 53331750412365) (lf 9298276040563618513076)) (node (node (lf 12013756563) (lf 13825253454) (lf 12013756563) (lf 12013756563)) (lf 1080961229026328720) (lf 53332287332377) (lf 3408159)) (node (lf 120407060603019) (lf 33539064422427) (lf 139103053652125) (lf 3490139)) (node (lf 123705863954585) (lf 5973352521) (lf 62129722712109) (lf 138548129792016))) (node (node (node (lf 25840603750411) (lf 11677491246) (lf 25840603750411) (lf 25840603750411)) (lf 1417261) (lf 132505178595473) (lf 8121032761)) (node (node (lf 12282224793) (lf 138553095848026) (lf 12282224793) (lf 12282224793)) (lf 8929061900174174208146) (lf 136904298930377) (lf 3309867)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 123709823778976) (lf 3342697)) (node (lf 1466531) (lf 1663051) (lf 139104127393965) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22124a2c4a709b5 0x1f0a4a3c7cf0582 0x11224a4c2cb057e 0x19a4494494b88ca) (w 0xf224a7c93b129b 0x19c4456495187e2 0x1dde3dc877692a7 0x1c944aac7b90db9)) (q (w 0x1fea4acc19f12af 0x1ee4392495b89c6 0x257e4ab83ae92bb 0x24ec48484e30ffd) (w 0x258e0a4819e92c3 0x23f442288c50386 0x259e33487fa92cb 0x25a648286691219))) (q (q (w 0x24124b5c6c10e5d 0x1cb24adc92d12b6 0x25b637283b10d7e 0x22da4b7c13306e5) (w 0x13d41e449718292 0x25ce3dc870089eb 0x22f24bac1c30ae9 0x1d9a4bbc8f50292)) (q (w 0x25ee0d1897992aa 0x24ea4a9c66912a5 0x19ac452497d8cd2 0x254e4a9892d12ff) (w 0x1c5a4bfc66912fd 0x11c43ea47178f72 0x11c43df49819252 0x1d9437849839082)))) (q (q (q (w 0xeec4c2c20d0e72 0x26263348904930f 0x25424c5c95d0e01 0x19a4493498d8862) (w 0x26463dc8792931f 0x264e23a84790791 0x1e2a373c6c10dcd 0x17ac37689958f46)) (q (w 0x265439b4997841a 0x1b322f5c3bb0bd6 0xdd2366c79b0ede 0xafc1d8499584ba) (w 0x1c143cc86e29333 0x26761c0881e9337 0x267e45e86691189 0x268623881d30ae9))) (q (q (w 0x70c4d1c1490341 0x12417082a2934b 0x884029809f011a 0x98c15549a78026) (w 0x70c0df87ce9353 0x15d4341861e9357 0x1c943b387930762 0x7fc17c80168d07)) (q (w 0x26be33488f4935b 0xba437487a90e15 0xe0c1d5470b841a 0x26ce18e86649363) (w 0x6824dac025007d 0xdec4b749b79336 0x26e60de81a292df 0x1c924ddc31305f5))))) (q (q (q (q (w 0xeb41b089bd8e2e 0xab24dfc1c30706 0x68c37186bd0e0a 0x15fc261898c9383) (w 0x270e290851f0afa 0x68a4e2c4f70d25 0x27261d789c792ae 0x68a4e5c5010b01)) (q (w 0x1da24e6c6c30dba 0x16024e7c7af0f62 0x40441549d188f6 0x225404d801693a7) (w 0x1b0c3d649d590f2 0x27663b7876c93af 0x27762b989db8e5a 0x1e643a449df875e))) (q (q (w 0x1b0c38082ac8e93 0x27861d787018e4a 0x278e36187450899 0x1d2a4f2c4870b01) (w 0x279e383874b8ede 0x15ca4f4c2ad089a 0x1ec439349eb92f2 0x1cb41d749ed8f5e)) (q (w 0x5a4f7c76d0d7e 0x1d624f8c15b02be 0x27d63b389f38f72 0x1c624fbc6bf0e35) (w 0x27ee36f89f98f62 0x22d24fbc9f70ebd 0x5a4fec85313e2 0x5640ae885b90b6)))) (q (q (q (w 0x1eb24fec9fd02c2 0x21e400b49ff93e6 0x217e42f80169403 0xf22429c853002d) (w 0x155c2a98a0388ee 0x280a502c57d0b02 0x154c1e44a038a86 0x13ac27a4a078aae)) (q (w 0x1c1635e870489eb 0x16642cd83a10d51 0x2372504c21d043e 0x5d2505c85f013a) (w 0xf220bac1770022 0x5a400b417788e6 0x1ee4389416582ca 0x283617183628e27))) (q (q (w 0x283e2cc859b0d4d 0x1e7236ec9910db9 0x1cbe397861f0d82 0x2846475866b1135) (w 0x1c22427c84f002d 0x15341e447098d82 0x28563d887ae9427 0x1a3a35fc6bf0dc9)) (q (w 0x93411046e589ee 0x227c19e890c942f 0x1c543d586ea9433 0x2740d64715841a) (w 0xeea50ec1671437 0x166c3544a1f8e66 0x21e41104a218b32 0x1aec3794879924a)))))) (q (q (q (q (q (w 0xc2c4c246bb841a 0x26c0d6430b8776 0x2616327868e8de7 0x1a4c2cd8653142d) (w 0x18fa50bc1fb0d1e 0xdc2511c5950b36 0xde2512c37300ae 0x289e0b381ad00a6)) (q (w 0x2432514c9730ecd 0x18fa515c89f0cd6 0x275c3a24a2d8c9e 0x28be3dc874493af) (w 0x1ec43ad4a318ece 0x28d6327868a9467 0x113451bc7490dc5 0x133c0c880f69473))) (q (q (w 0x105428d4191863e 0xe0c1c088249477 0x22f41c0881a947b 0x202c1c78894947f) (w 0x290e4b681a29483 0xd2648f87150691 0x5a38ac84b002d 0xc5c07b485790ae)) (q (w 0x16542cd863c862f 0x8de0fd8236948b 0x22f441e81391035 0x165c2cd868c948f) (w 0x292e35e87969493 0x205c487853511dd 0xefc1e18494949b 0x1ee63dc8780892b)))) (q (q (q (w 0x293e1c3826306c9 0x171c30d89910f01 0x1494219841e94a3 0x93c16d4a538a3e) (w 0x29564f683ac85b7 0x295e088810b002d 0x2966189831b06e5 0x1ba452dc7a90d5d)) (q (w 0xaba52ec20d0012 0x262c1d74a5f84c6 0x1abc0044a618556 0x1e042e446af8d62) (w 0x1e0650a87948d63 0x1a62358c6c30d61 0x26f41d74a638c8a 0x1c643d8870294cb))) (q (q (w 0xcec19e88028e33 0x26f64de836494cf 0x29a646282631125 0x1c72535c16b0a3d) (w 0x16542c546c18d82 0x1c5c3d6458b8402 0x1d12536c3630e3b 0x1af439547459322)) (q (w 0x1e5e1d886bd8f2e 0x264602b80530359 0x146c509c5491425 0x29c6265866094df) (w 0x20dc539c0790f9d 0x29de0b6851e94eb 0x1ab23c1c7b10f05 0x1ea43a74a79899a))))) (q (q (q (q (w 0x1ea43a0474f8e66 0xeec20387330e83 0x280e2a08a0294f7 0x1f6253ec47b0af5) (w 0xafc53fc88f057a 0x252453f4a81854a 0x2a0e2ed869c94ff 0x1492542c5ab0d15)) (q (w 0x176c30e4a87894e 0x2a2e10a83a49513 0xf22546c5430791 0xfe41e44a8f8992) (w 0x13b41e44a918996 0x13fc1e44a9389ce 0x2a5e10a835a952b 0xf2254cc58b0bad))) (q (q (w 0xc743314a9b898a 0x2a3254ec68b0d26 0x85416f4a9f8a82 0x191434542df85c2) (w 0x16ac34942e18b56 0xd62551c3391543 0x95c2de4aa58626 0x5da553c68b0d1e)) (q (w 0x1f9c00b417788ee 0x1b0c3d6869c8fcf 0x2aa601f80bc8d87 0xeec0048a5b0e65) (w 0x296e30885888e67 0x2aae35183210cc9 0xf22107c20f002d 0x2240d64aad890e)))) (q (q (q (w 0x160421c857c955f 0x2ace2d5868c9563 0x15f255ac2f506f1 0x220255bc57f07e2) (w 0x29fc30587cb057a 0x2aee2dd868a9573 0x2af604481e10359 0x2afe35183210749)) (q (w 0xf222c4c5950b11 0x15c201cc2190072 0xf0c2b349ef93de 0x11c42ba45658aca) (w 0x2b063b7879a8acf 0x2b0e2a6840f0a41 0x147c562c4cd0c79 0x15143554ac7894a))) (q (q (w 0x16ec279868a9593 0x2b3626283c91597 0x2b3e34582570d1d 0x2b4621c8441017d) (w 0x2b4e0868115002d 0x2b560cf89790ae1 0x2a1c28d81330a4e 0x10cc28f4ad7894e)) (q (w 0xdac0b84ad98a4a 0xbd43214adb81be 0x2b7e3d886de95bb 0x1cca570c9fb0341) (w 0xd92202c401080a 0x2b960cf8ae393f6 0x107a573c29f0d4d 0x107e28f851b00b2))))))) (q (q (q (q (q (q (w 0x1982574c38f0759 0x124a575c3190c72 0xefc2bd857d03ce 0x10fc3024aed8786) (w 0x143436187588c0b 0x112c518856e8d87 0x176c2e24aef88ca 0x9c1f7803e95e3)) (q (w 0x1d6e56f875a95e7 0x2b7e0a4851112c6 0x2bd628084fb0791 0x2ab254ac4f91529) (w 0x4ec2884aad8902 0x1e643ae4af78806 0x172c28687858f0a 0xc841b84af98806))) (q (q (w 0x25e42ba4afb8632 0x67a57fc1a115fb 0x6cc3f04b018272 0x8401f4b038f76) (w 0x1442010c0c50182 0x27d42b84b058a5a 0xec2584c50f160f 0x2b043b64b0b9292)) (q (w 0x2c3617a863e9583 0x2c3e2d7846f0c31 0x15d4588ca310891 0xc4c2f882209627) (w 0x17c63478acf154e 0x222c58ac67110f5 0x2c6657e819e962f 0x194427485f10c81)))) (q (q (q (w 0x2c6e23286188be3 0x202a58ec1cf1015 0x6f40e4882b02a6 0x2c8613c8ab4963f) (w 0x224c591c6691115 0x2c9e0de87e8964b 0x1944594c6691125 0x2cb63b485709657)) (q (w 0x17c2597c66b10f5 0xeea2f8c8891096 0x17c4594473b8e76 0x27b434e45f19116) (w 0x2cce22e85729663 0x112259ac38310f9 0x1c7434e4b3788ba 0x5bc43e838706c6))) (q (q (w 0x4cc17180df002e 0x27c642589f11016 0x2ba24bcc979033d 0x2cee3b88b3992d6) (w 0x136a59ec3871015 0x2cec2b8402d805a 0x2cfe1c383629677 0x2d0630c8ac10add)) (q (w 0xe1c5a1c37110f9 0xf6426d4b4586f6 0x15bc26e8b47805a 0x1da4307888108ca) (w 0x191434b87af0f62 0x2c625a4c8950c7a 0x1fa441581bd0292 0x136c26e84f70226))))) (q (q (q (q (w 0x2acc5a04b4b90fa 0xd443494ab389ba 0x17642e68b48969b 0x225429685ef111e) (w 0x22242f883c90be6 0x2d3e232861c9693 0x2ace55383511565 0x2ca45a8c4ef154d)) (q (w 0x2d56277857a96a7 0xac11b4b579652 0x2d5a5adc33716b3 0xf24445843b087e) (w 0x2d2444288890be2 0xcdc10b8b589693 0x2d2428d888296b3 0x17c41e4843f086a))) (q (q (w 0x2acc11045f19112 0x15ba559c63905de 0xcdc50b876909ba 0x8843d783510f62) (w 0x18fc32286530d2e 0x183c44084651566 0x1764444884b0b9a 0x15ca3d7c88f0be2)) (q (w 0x70c2878ab393ea 0xe0c5a14b498292 0x1ebc58b4b4386f6 0x17cc2fb88950a5a) (w 0x1ebe25183c88bef 0x17de2f888890bee 0x2ca25aec37510f9 0x17de442888b0bee)))) (q (q (q (w 0x22242fb85ef0f5d 0x129c44145ef8be2 0x15ea2f7c5f10bde 0xf242fbc43f0876) (w 0x17c42f784a309de 0x17be4458b291112 0x17c632982ef0c7d 0x1a5a39bc7370775)) (q (w 0x1a2a3d7c6190f02 0xbd459a4b5f898e 0x1dbc3da869b162a 0x1914321888b0eda) (w 0x18f432788950a5a 0x11945a384dd0ade 0x14b4447860f1102 0x1db631e864f112a))) (q (q (w 0x4cc58f8b191055 0x5c5a58b210226 0x1fa426e884b07b2 0x19c443d8b4709ee) (w 0x19c443d81151116 0x223c44084651116 0x52443e4b1f8c1e 0x20ac1bc81bd1632)) (q (w 0x2c7c06d810b01b2 0x119426e84f70fd2 0x183c2ea8881168e 0x143a3b6c76d111e) (w 0x193c3534b1f819a 0x2c9e593882a966b 0x212c00b8a5701f6 0x59456b882a94af)))))) (q (q (q (q (q (w 0x4545a384dd1096 0x724445867110f6 0x183c5a384f70fd2 0x103c28d854f1016) (w 0xf243b6888315b2 0x183c5a341659112 0x59444284ef0edb 0x2d2e0a4836682cb)) (q (w 0x8841a88a17066d 0x15ec2ac8a40942f 0x15f40ee8a4096c3 0x146a5b0cb610872) (w 0x16f25b1c40f0a86 0x79c3e14b65849a 0x194c177864096cf 0x2dae0a4851096d3))) (q (q (w 0x11742348b670b05 0x1ce639c83ba96cf 0x18f432183190cc9 0x222c0b28b2896db) (w 0x13bc5a341658c12 0x2dc60e189d296df 0x28c62258a310ae5 0x2dce23381c100f6)) (q (w 0x1db23a7c74f0775 0x1dbc3af476d89d2 0x5963b681648ebf 0x1d623b6c16f0a49) (w 0x1dbe1d6875992ba 0x2d1a269c0f309a5 0x154c353495d89ce 0x14b4353889496eb)))) (q (q (q (w 0x5945944b778a4e 0x13242c041659116 0x1c7434d4b798afe 0x2c8c5a8889296f7) (w 0x18240b288890c6e 0x2d5e2188b5696fb 0x222c2f785d70866 0x59425183c916fa)) (q (w 0x18e45a94b7f9112 0x6825a9c8891116 0x9cc50b4b8180f6 0x224c43d865315a6) (w 0x222442586690ce2 0xcec1d8484b9116 0x212c2778b28942f 0x5945bf8b530c7e))) (q (q (w 0x2b4e5be86091116 0x28e603d8a390341 0x26d25a9c0590839 0x35418b49b58496) (w 0xc5e100858881ab 0x198217fc1ff05fd 0x166c33145898b36 0xbf60ff82fc8cc3)) (q (w 0x9f213dc1fd04f5 0x7ec11c427d83fa 0x197e2cd865e8473 0x26ca17dc1ff05f5) (w 0x166c33246638b36 0x180e2cc86028ccb 0x181a2dec5970b79 0x166430046078b32))))) (q (q (q (q (w 0x26ce0ff89ba8c03 0x29c24ddc59b1521 0x80452d4a718b36 0x2a462cd8aea94b7) (w 0x99a555c4cd1555 0xecc1e8426783ea 0x10261da840887a3 0x9a2203c3b5080d)) (q (w 0x163c2d9426983ea 0x19362c9864c8b67 0xba2175c1f705d5 0x7cc11542e983ee) (w 0x17b62c885ec8457 0x127a2f4c5910bd1 0x7d4132449f876e 0x8b60f9822c84cb))) (q (q (w 0x1c2a0fcc1f90b0d 0x21cc1a4458783ee 0x1c2e2aa8aec8693 0x2b32202c3b50809) (w 0x1adc0044acd8432 0x1ae635c80088d6f 0x22359c6b30011 0x1b3c06740098d6a)) (q (w 0x1ad6374820c819f 0x832367c6eb0419 0x1bbc10646e98dda 0x836378820c8dd7) (w 0xf9a1ddc7350775 0x1e9433943e78e7e 0x1b663d886d88ce7 0x33a368c7a70da1)))) (q (q (q (w 0x1e6436540cf8f4e 0x1b4e39886d28d97 0x1cf236dc7310db5 0x1ea437a46ed8f52) (w 0x1bc63d486fa8ddf 0xeea367c7ab0d9d 0x1e8c35943bb8f56 0x1ba63d186e88d67)) (q (w 0x2237ac7a30e6d 0x1e4437540098f22 0x1b163b286c48dd7 0x1d0a363c7650d8d) (w 0x1d943a946fb8eca 0x1ade3b286b68e63 0x1b2239ac7650e71 0x1c8c38846c98e46))) (q (q (w 0x1c8639187208e23 0x5a35cc7230d71 0x84c00b41fb83f6 0x80610080168427) (w 0x5a0fec1fd002d 0x84400b41ff83fe 0x1c8e42a80168423 0x5a39bc861002d)) (q (w 0x219400b47399052 0x1cfe43880168e7b 0x5a3a1c86d002d 0x21d400b47539012) (w 0x1e4643480168ecb 0x88200bc7c1002d 0x4c110400f801e 0x5600a82208027)))))))) (q (q (q (q (q (q (q (w 0x7e62c683b903f1 0x2a42110c59514b5 0x166c5554799898e 0x1e96219857a8f47) (w 0x2cfa3d3ca330e8d 0xcc44d947a9827e 0x1ec618b863c8f57 0x222c59587c195a6)) (q (w 0xf2425188890792 0x1c7434c48099112 0x9411b482986c6 0x4c00781fe804b) (w 0x21861c083ac90ab 0x143c432c13f1015 0x1d82434c5270ab2 0x2204201850d1672))) (q (q (w 0xce455881af0c16 0x156440585270d1e 0x225424b84810af6 0x2a9c240857b140e) (w 0x2b4c44688091112 0x220c59287c109de 0x120423986148f83 0x21b617a8b148903)) (q (w 0x1edc36087a910fa 0x193c44a88831116 0x2c9418b864305c6 0x1a6a438cad30f82) (w 0x202c4388875871e 0x225432285270ab2 0x20243e08b250c9e 0x15ec2398b4690e3)))) (q (q (q (w 0x2c94277880910e2 0x156459e869a90e3 0xa4c1d24a5b8a4e 0x4cc55a83731523) (w 0xdcc02b81729557 0x1a6c1bd8b61168a 0x2aac28789f30f5a 0xdcc149827c9557)) (q (w 0x440708aeb86f2 0x1a6c4b7850e95db 0x19c4555887a92df 0x225424b888315da) (w 0x2aae2ac880b0a4e 0x21a2576c96b075d 0x21f452d87ad13e6 0x225424b88831556))) (q (q (w 0xebc35e861c90d3 0x21a4240857a94b7 0x222c59286530c9e 0x18e43228ad31012) (w 0x2c92240c7c110e2 0x120624087c189de 0x150c4458b570a35 0x12064048481094e)) (q (w 0x190a404c4c51589 0x682434c63f098e 0x2aae2278871946e 0x144a562c1330359) (w 0xa7c3014ad38eb6 0x2ce65ba8b2b8d56 0x1aea59ec9490c39 0x27fc2884b3f871a))))) (q (q (q (q (w 0xe1c29a813f0d3a 0xe0c35e83ae968b 0x2d8629a8af696af 0x202a5baca4b0c39) (w 0x16143214b6796ce 0x34418f80f496fb 0x1dd218fc195032e 0x15fa3bac1f90d72)) (q (w 0x2dfe2ac848303ce 0x1a625c1c05304f9 0x2b841b24b858f02 0x54007871495c3) (w 0x125c3204b878026 0x112a5c5c2e31713 0x2e3603d887190e2 0x2e3e03d846910e1))) (q (q (w 0x2df6171849716f9 0x2e4608681150e29 0x146a5c9c247066d 0x150c5aa84a70862) (w 0x2e5e50a869a972b 0xeb2202c49d0809 0x27fc2874b9992d6 0x1a5c4eb84489737)) (q (w 0x1a6a4ebc5db0806 0x199c4494b9d93da 0x176c20186c2973f 0x2e8e3ad850e9743) (w 0x2e96448866d1115 0x2e6c34d4ba78902 0xe1c5d4c13f1737 0x2eb64ab83ac9757)))) (q (q (q (w 0x1d142244baf833e 0x79c4a44bb18c32 0x2ed639a877c9767 0x1e362f487350f19) (w 0x147c06c80590e29 0x2eaa5dbc02d0a36 0x178c4c34bab8a6a 0x285434c45e38bca)) (q (w 0x2eee2ed86189773 0x1ea25afc62116bd 0x14d431a862b16f6 0x18d659586a68c57) (w 0x4cc28f4b2b8cb2 0xce4322868e96f7 0x1cbe39783b0977b 0x2efe09d85350a1d))) (q (q (w 0xa1e2e282870bd9 0x27ba5c3c889170d 0x1d3c24f4bc1839e 0x2f0e201850c8e9f) (w 0xf225e2c9d90add 0x14325e3c55d0abe 0x128c2694bc9892e 0x1aec3c744d38caa)) (q (w 0x2f2e0ea83ac8f1f 0x1fa25e6c5db0d2d 0x125c26d4b7196e2 0x2f3e4a5850d0796) (w 0x2f4626d80dd095d 0x2dc22f4c78b0bd1 0x1cc43b94b7183aa 0x171406581f9093e)))))) (q (q (q (q (q (w 0x27cc3dc8b050a1a 0x1dd20fcc6970f5a 0x1714021801f0196 0x1cc622585110a1a) (w 0x1dce32a84a30c79 0x195e17786570c7d 0x14fe37a87630a7d 0x2c9a3b1c4370179)) (q (w 0x1dd652b8111020a 0x1dfa52bc4a7176d 0x57c2b5477f8d76 0x273c2b84b27950e) (w 0x15c25e9c69b176f 0x2f5e1d68bd593b6 0x2f661c18b990ee1 0x10641de83bf164d))) (q (q (w 0x2a1a593c4a702ca 0x10642904bdb82be 0x10642914bdd82de 0x7543f4452382de) (w 0xde41cc827c97bf 0x19943318b5897c3 0x2f061c08bc096b3 0xbf25f1c3210cc9)) (q (w 0xbf61bc8375062a 0xdd25f2c9eb033d 0x2fa613c8be782ba 0xeaa5f5caad0afd) (w 0x19242f183450592 0x192634e869b0c96 0x192e5f584e70af9 0x2fb62bd8487174d)))) (q (q (q (w 0x2fbe1df83e917a1 0xcda59eca4b1679 0x34407b4bf185ea 0x2e8c0cf40d18262) (w 0x2fce35d87a09747 0xeb25fac6e7033d 0x152c1e44bf78672 0x19143464bf98a9e)) (q (w 0x1ba437e826697f7 0x1bf61f68a9c84cf 0x1fa404481d30f85 0x20ac4e981ad0eea) (w 0x1d1430e4775835e 0x273c34e4bfd8896 0x2ffe29e83870ae6 0xec2600c5f90d4d))) (q (q (w 0x13a41e44c038672 0x13f41e44c0589e6 0x133454e44fd8a0a 0x132421c89508a0b) (w 0xefc2da8a9c92a3 0x1a6c5de83ac980f 0xe0c1d64bbd8706 0x302e0ad851e9813)) (q (w 0x1a32606c383075d 0x1ab2607c65b069a 0x175a608c5f50732 0x2b0c2f986ad06da) (w 0xfcc54e4ac3881e 0x41c0f54c13877e 0x252403d8a42982b 0x136c1e5894a982f))))) (q (q (q (q (w 0x1a5c17086189833 0x1da450a876b1496 0x306e1a6868e85c3 0x2e9a60ec3210cc1) (w 0x10cc5aa4ba7877e 0x27dc2874c1f8862 0x2d5e5ab861e9843 0x308e2de82170cc1)) (q (w 0x2e1a612c7b915e1 0x1ab2613c39d073e 0x14d45b34c298bfe 0x12642024b678a4e) (w 0x12661c189ee880b 0x14bc4058c270d55 0x125c2894c2b8a4e 0x30be26a8164985b))) (q (q (w 0x30c65d28b2509e6 0x30ce0b283ed09b5 0x15ca60dc6531835 0x30d6519876916e2) (w 0x9c44258acf170d 0x21ec60d82f5156a 0x20aa61bc88b0ce2 0x21f461cc1490226)) (q (w 0x143c0998c371877 0x11946198497186a 0x14b46188609111e 0x222c338887b112a) (w 0x1a6a61acb25174a 0x9c41b84a5594aa 0xe0c43e8c3785ea 0x1fa40ea8a5506f6)))) (q (q (q (w 0xce41a88353170e 0x1a4c3228653162e 0x2c942968c350d16 0x30d644a8c31174a) (w 0x2c5261ec4a71865 0x295c593888b1722 0x30fe2568642964f 0x30c461a8b271105)) (q (w 0x30ba593cba5110a 0x21945844c2f87ee 0xe640ea855f10fa 0x2cd43548b77092e) (w 0x17cc0b287e9170e 0x13cc27b8c0f06a2 0x222c338887b180a 0x222426e8c2f0d1a))) (q (q (w 0xef42b141658c9e 0xe7c6198aa70946 0x17d459a86a90c12 0x14244448c1b170e) (w 0x22140b28acf0d16 0x222c338887b0c9e 0x17bc5098b3482cb 0x30f434545ef9112)) (q (w 0x59444185ef09e6 0x2c945d28b270c9e 0x11942ed8b4082cb 0x1cc01087c28bdf) (w 0x15c44058467035e 0x1b043b487a90ade 0x21f45c387611466 0xb8c17a82ef0a1a))))))) (q (q (q (q (q (q (w 0x188431e863f092e 0x19c418b887b0c46 0x222460284f71116 0x1a141fb8403174a) (w 0x16ac2f7888f0b6e 0x2c9444684dd0a5a 0x1674612876680e7 0xbbe23285ef0ade)) (q (w 0x1a6c2d1835f0b95 0x1ee450a84490a22 0x1d9c3b48a2f13e6 0x17be29684030ade) (w 0x21f40ea83830edd 0x125c17a876f8a1a 0x1a3431e863f0672 0x21962968b25174a))) (q (q (w 0x17f4593c2d70c4d 0x4cc0a487749683 0x27cc4ec85110ae2 0x176434b87ad0f6a) (w 0x2d045c382d90c4e 0x17bc22e84670f86 0x100c29682ef111e 0x17be26a8adc85df)) (q (w 0x191432982ef10fa 0x22246028ba510ca 0x1fa4445867110f6 0x100c26e8b2509ee) (w 0x2254039888d062e 0x2cb2039c88502ca 0x13742868a3303aa 0x17e430a42ef892e)))) (q (q (q (w 0xc5c31e82ef16ee 0x1fa44468403088e 0x193c4448c0509ee 0x5940398ba5164a) (w 0x1dbc3f44073910a 0xce41a9849705ea 0x2e94347863d0c7e 0x2f3a177c52d164a)) (q (w 0x18643c98a2f13e6 0x14b420184650bb6 0x2d1c31c8b5a8edf 0x19c443d82ef0d0e) (w 0x16dc2da888b062e 0x2e94223876f111e 0x16ac4468403164a 0x27cc259850c85df))) (q (q (w 0x167c2b787ad03f2 0x1dbc4eb82e10d2e 0x14b420184650bb6 0x1d242d18b3683f3) (w 0xa443ae8af90c4e 0x2d0c286825d052e 0x21f456e82f5092e 0x1fa40ea8a550706)) (q (w 0x21ec1a88353170e 0x223c4458671062e 0x1914329833903f2 0x2e94314868b0d26) (w 0x14b44468403164a 0x1aa20fcc89505de 0xeb430c837b0bb2 0x1dc43b5896b1496))))) (q (q (q (q (w 0xd4c3f481d50ae6 0x309c58e42ef8672 0x11941778b168edf 0x193c34585ab0d1e) (w 0x2e62177cb25174a 0x1aa43b081d506f6 0xd4c2fc850d0fd2 0x18f443d83c9092e)) (q (w 0x222c18b86710ee6 0x2224177888f0b6a 0xce4345888d0806 0x2e940fc864f0d1e) (w 0x193c5678c2b164a 0x2c945d2807303f2 0x1ec2039c165110a 0x19143d841f98d0a))) (q (q (w 0x15bc3b48a150d2e 0x2e42177c4650bb6 0xd8c1c3880b02be 0x4cc2b787710d82) (w 0x10fc21a851a8eeb 0xb645a08b86886b 0x117423386270f86 0xbd443e877510cb)) (q (w 0x19c4321887b05c6 0x1ec4329888b062e 0x22340fc82ef111e 0x301421a8ad909ba) (w 0x2e942538889164a 0x1dd62a68b3485df 0x301421a82ef112a 0x2e945928889094e)))) (q (q (q (w 0x1cc4418165110a 0x4cc26e8b1885df 0x194c4324b178a3e 0x2c5c232888f0f62) (w 0x55c41581bd03f2 0x13dc28f84350fd2 0x7e644484a7180a 0x202a3d8c9d90f0d)) (q (w 0x2e9444a853d03f2 0x220c0b28885164a 0x7e6177852700e6 0x219625384351809) (w 0xbbc29381f9166a 0x1cc4418b251112 0xfb45a341f9974a 0x2c5e26d844705df))) (q (q (w 0x21ea58ec4390791 0x19c43218b378662 0x1a4c44583171683 0xdca58bc4a7162e) (w 0x2c5c5d24b7785ea 0x1cc44181f9164a 0x11945dd407382ca 0x194c178864082cb)) (q (w 0x3014432877483f3 0x2e1c1aa8bde8eeb 0x1aa41cd856290cb 0x1aa258bc64f166a) (w 0x17e459a4bbb8bf6 0x305c3e14bcf8792 0x44c0d781e71056 0x21ec5aa85810ad2)))))) (q (q (q (q (q (w 0x2f7e19c8ba70ce2 0x2d542c08bb30ad1 0xef42848bde9767 0x13fc347888b07e6) (w 0x2c945d280730902 0x30964a28882982f 0x120427f83ed182e 0x305e5928ba500e6)) (q (w 0x2d542c081e70ad1 0xb7c42582a2984f 0x15a431c818f031a 0x2d5426d8c270b02) (w 0x2e1c1f68617077a 0x14242dd8c170ca6 0x2e9c24084ff07e6 0x22345d28073164a))) (q (q (w 0x22543d785d90bb6 0x63660b86450b56 0x6342348c270f85 0x13fc1de8ba70a12) (w 0x2e94039848107e6 0xfb427f8c25164a 0x2c945d280730902 0x212e17a8b5a831b)) (q (w 0x2d0c0dd807b1391 0x9cc41587c31292 0x18e45c881130912 0x13fc1de84db17be) (w 0x2e1c1a987e9112a 0x222c338887b06a2 0x1132139c6530902 0x20ac4b5807b0e9a)))) (q (q (q (w 0x1f0c0d781dd0762 0x2ecc61385810ad2 0x9cc1e583e916aa 0x120427f83bd174e) (w 0xce45928073174a 0x120427f86930d16 0x9ce5928ba500e6 0x28bc4f987b90e61)) (q (w 0x1ebc34b859f0f5a 0x22342ed840313ae 0x18a4424887f04e6 0x6343458645112a) (w 0x1cc5d2848109fe 0x2952398c883164a 0x16040d787af9482 0x295c4a2854707d2))) (q (q (w 0xce43458645112a 0x212624084ff0d26 0x21224ebc1af14a9 0x1cc45928ba5031a) (w 0x79c3d7473180e6 0x11a43e18581035e 0x191444a873108ba 0x63434983390d16)) (q (w 0x2e94039848109fe 0x6bc585418d964a 0x21f443683728e63 0x61c0c78a550706) (w 0x2d023d7c1af174a 0x1ebc2b48ba5094e 0x222c18b8bed13ca 0x1a4c32283390c12))))) (q (q (q (q (w 0x63444785b50d16 0x120427f83bd174e 0x22545928073174a 0x12041f98b54831b) (w 0x1ebe5928073174a 0x15ec2be84890e61 0x1ebc5b382728e63 0x63429388951106)) (q (w 0x2e94039848109fe 0x2cf43954273964a 0x176c2bd87310912 0x1a4c19c8273111a) (w 0x2c9427f8b670f5e 0x2e9403984810a4e 0x9ce0c688951106 0x1cc624084ff17d9))) (q (q (w 0x1cc44478a5704e5 0x120427f818d0a4e 0x6365928073174a 0x2e8a139cbf50ec1) (w 0x6bc089882b0276 0x1514441855b1016 0x1a2c1f985810af6 0x120427f818d0c9e)) (q (w 0x2c545928ba500e6 0x1a2c4458c33092e 0x2e9424084ff0c9e 0x18540c68073164a) (w 0x193c34585b5088e 0x1cc24084ff031a 0x15ec2938b25174a 0x634327868b07e6)))) (q (q (q (w 0x2e94039848109fe 0x76c0d64073964a 0x94c2de418d812e 0xefc32c8aa68e63) (w 0x212626383c88f5f 0x21b6049808d0e29 0x102650f87410811 0xf223a0c2c70d75)) (q (w 0xfcc3454a419656 0x2c5619083729617 0x2f42595cbf90a41 0x158a59ec3bf07a6) (w 0xb2435d4b41877e 0xc0c2c34b67858a 0x1cc3078880970f 0x21f461c8b089767))) (q (q (w 0x125c25382f51106 0x19c431e863f10f6 0x1a5c322888b062e 0x22342ed8769142a) (w 0x5244e94b09912a 0x220c43e87e90a1e 0x125c25382f503aa 0x19c431e863f10f6)) (q (w 0x1914584888b062e 0x1da44f98a150d2e 0x225444685db0ece 0x1cd43cf864c93a7) (w 0x274c5b885708f3f 0x223c5d288851766 0x21ec17a8c3a93a7 0x129c441850f0ce2))))))))) (q (q (q (q (q (q (q (q (w 0xc5c31e863f092e 0x193c3b389f31116 0x2e9444989d31766 0x21b415080bc9613) (w 0x1dbc1fd84ab0d52 0x2b3c553863d10ca 0x13dc18b868f0d16 0x117423887e90f86)) (q (w 0x15c42b781af03aa 0x1cc44088891612 0x274c5d9864f111e 0x1dbe4428ba51126) (w 0x2b5a432c433151d 0x1fa420a882b03aa 0x22040838b910226 0x1dba4e9cb2f00e6))) (q (q (w 0x1b9c4b1476f9646 0x193256bc7b7151f 0x12ec3cf4b0997e6 0x1a5c23583118622) (w 0x176c1708b0f0d3a 0x21fc443860f111a 0x1dac525889309ba 0x1cc4408769142a)) (q (w 0x222c44a888f0c52 0x2f7e4428ba50ede 0x18f25f6c16f1641 0x2fd62518bf38ca2) (w 0x21f44158ad70d2d 0x18f456e81130c8a 0x1a74188869690fb 0xffc26c845a8623)))) (q (q (q (w 0x21b443e84970a1a 0x27c4543487d821a 0x129c1eb84570c86 0x27cc43e8883128a) (w 0x11ac3e183110f5a 0x15cc22e83df08e2 0x223418b85db16e2 0x221c338887b0c1e)) (q (w 0x1374447862910fe 0x220444a8bdf1116 0x1dbc5d2888500e6 0x19c459b863e88af) (w 0x1a3c44583170f87 0x13745d284570c9e 0x2c8c5d988930ede 0x1cc305888088af))) (q (q (w 0xc5417d445788ae 0xb0c16385868edf 0x21f617c8378858f 0x18fa443c4331535) (w 0x2b042ba488d85c6 0x45459749f18c32 0x56c60287151126 0x146c51d851f0816)) (q (w 0x149c4448a57094e 0x1cc440853d1016 0x22542968883174a 0x302a38ac88508ae) (w 0x130c257480b895a 0x2c8e3278b249537 0x18f459484d5159d 0x115c38a8ba51856))))) (q (q (q (q (w 0x2c964458317110a 0x2c945d28b230e29 0x220c03988810c1e 0x1dd44e988929647) (w 0x22144448a5709ba 0x1c545d284570a4e 0x2b0430f44579646 0xf4c25584da8e2b)) (q (w 0x274e4d68372910b 0x295e22b84ef173d 0x115a591c4ed0901 0x2c962bd87c18f82) (w 0xd92597c6291679 0x145426d4b3793ee 0x2b3431c8b4296e3 0x1d44d380531392))) (q (q (w 0x2b7c5ae4acd9112 0x2b3422d83ff00b6 0xf4c26d8c1b1722 0xef4441867110f6) (w 0x15ec2938581035e 0x2e9c0bb848109fe 0x63c4a4882b1112 0x15a40f381dd030e)) (q (w 0x13fc30085810af6 0x5dc5d28481077a 0x222c4448457174e 0x2204307860b111e) (w 0x222c594889500e6 0x129c1e984da9057 0x2e9424087c11107 0x1cc44084571056)))) (q (q (q (w 0x20ae52b88908f83 0x20ac2bd8b2f140d 0x22045d381771122 0x115c3e0888900e6) (w 0x223e22b8b231057 0x1f0432787c30d1d 0xc5c445888f1056 0x2ca403988810c1e)) (q (w 0x151459247c39116 0x2e9c0bb87c10f86 0x2224039888108ae 0x115e32d868e80e7) (w 0x281a3e0c4cd0791 0x1f0e2c0857f09fe 0x2a52415c74b0f0d 0x132c330488188e6))) (q (q (w 0x1c542ba48898d1a 0x223e09f850e9117 0x225601580dd03f5 0x203252bc6671159) (w 0x14b429788af0736 0x2c8e2968498959b 0x1a6a592c27506e9 0x12f41854b298a4e)) (q (w 0x5fc121828b085a 0x97415541818302 0xc2e29e8b3a8517 0x22b225ec38f1019) (w 0x19b44524b3b868e 0x2d7613b83789687 0x30325c8c05703f9 0x30324eec52d13ba)))))) (q (q (q (q (q (w 0x72c4064b319662 0x2e9613c8378973f 0x2f5a5d3c6bd1511 0xaaa5d9c4e3068e) (w 0x51435c4bdf9316 0xc3434d4c0b8282 0x1ad260bc38b075a 0x3032612c2b70572)) (q (w 0x1ada613c383137a 0xf22615c143028e 0x15ec617c5590aaa 0x2f062978bc09863) (w 0x30ce1be833f0759 0x30d615b82b90419 0x30e61ba831506f1 0x228c00a8013109d))) (q (q (w 0x1cec16187409877 0x1d060078c3a8587 0x130e26584c30c79 0x277261dc39b0d59) (w 0x161a61ec1d7057a 0x13245464c41819a 0x5540ee81ac951b 0x31164fa850c9887)) (q (w 0x58c4274c478ae2 0x228c3a04c4982ce 0x312e17c83728e83 0x2f4060825115e5) (w 0x9641fd802095e7 0xa743564021818a 0x93411c4c4d8532 0x213c4d68c3e989f)))) (q (q (q (w 0xbc4329863e98a3 0xdd406f837098a7 0x315e09d81a098ab 0xcec50c84f70fe9) (w 0x293c38e8a829433 0x24c22d471d870e 0x14143454c5987ae 0x2a746118aa68a0b)) (q (w 0x36c01481fe953b 0x316e21884909847 0xe924dec9bd075d 0x317e14c8c5d862a) (w 0x217a630c33506f1 0x36c0ff4c638222 0x14842628b1c98cb 0xc6417d4b1d8a4a))) (q (q (w 0x190a633c6430c7a 0xc643214c69894e 0x2972635c4a70c7a 0xbec3214c6d8506) (w 0xbf2637c4a718d6 0x2e9c60642fd84ea 0x42c42d4ba78596 0x7543f94c718222)) (q (w 0xe040e583ae98e7 0x286650c889e98eb 0xd8263bc43f0c0d 0x42c3f347198e32) (w 0x8a41128a5c98f3 0x1aa421f85628453 0x2e1430d4a5d8d56 0x1a4c34785ab0c8a))))) (q (q (q (q (w 0x31ee5248920970b 0xaa263ec6f10d69 0xafc50b4c7f8e12 0x262e4c582a8942f) (w 0x1a3c567831b06b1 0x30763518c1c9903 0x2982641c719055d 0xaf46064c8586f6)) (q (w 0x2f865f08372990f 0x5da644c2271209 0x15fa645c5810aaa 0x39c0bf4c8d90ca) (w 0x193c58640e7827a 0x175c1b482fa827b 0x1a9c3548433062a 0xda42eb4c8f8be6))) (q (q (w 0x324635386a90a2a 0x18f40718c8f1809 0xd62649c64f0c7e 0xbec6488b1709e2) (w 0x87c10c859918f6 0x323c33a84c31926 0x193c31f863d01c6 0x17d41cc86a898f7)) (q (w 0x26cc189859710aa 0x31ec3478acf0d16 0x193c31f863d01c6 0x1f404387be98f7) (w 0x20cc03c87ca991f 0x19c44714c91991e 0x19c44824c939136 0x11a430f4c95913e)))) (q (q (q (w 0x22a43388928992f 0x27c623289f09933 0x18f2644cc89113d 0x19c44894c9b89aa) (w 0x129c31e4c9d9146 0x3286525861a993f 0x22cc41981391025 0x210409c881e9947)) (q (w 0x14f42b84ca59182 0x32a615f8796994f 0x32ae0d780c51355 0x32ae6558a7f1485) (w 0x32b641686711079 0x32be0398c911956 0x14405f8c911955 0x32ae03983390422))) (q (q (w 0x32c64978671115d 0x241449489810c31 0x2c6c44f4cb38ce2 0x292c659889b1152) (w 0x32440d781a10dc6 0x5cc07a80bf0336 0x32ac00581050052 0x32b42b0813300e6)) (q (w 0x16040c385688337 0xc4c0cd4cab8af6 0x59c08881fe8337 0xa7c1ba8cab0336) (w 0x32ba0cdc9b30bb2 0xd6405f8b550202 0x10741cb80550ad2 0x31ec0cd85d70546))))))) (q (q (q (q (q (q (w 0x183c30885ab0672 0xfcc1fd83bf077a 0x9c43048aa7094e 0x1a3c18988551366) (w 0x18fc31e80e3159e 0x66e64d868b0b2e 0xa642eb8b5306e9 0x10725a9c271053a)) (q (w 0x66c15085d7009e 0xef430784a716a6 0x26cc1388609154e 0x2b3c347831310aa) (w 0x165c31f863d01c6 0x112a0cdcc9b0d16 0xafc30d4b5388ca 0x32ce15f8a42995f))) (q (q (w 0x99613286b70dfd 0x2474009800f0e7d 0x4c00788528dff 0x5ac1bc4cb59176) (w 0x8e611c82b2996f 0x32d23d3c7a70895 0x59c1ba4cb5802a 0x145c26284ae9973)) (q (w 0x3c00987389977 0x1d142254cbd9076 0x20ec00a8cbc8e8b 0x18fc4348662997b) (w 0x32fe18d83708cc7 0x32fa53cca790b11 0x92415943138626 0x29e432f4249849e)))) (q (q (q (w 0x119c23888e68cbf 0x14b4297882494f3 0x3306110863e997f 0x1122661ca2f0895) (w 0x100c2254cc58806 0x33260b58374998f 0x32fc40a853d11fd 0x6b402983749997)) (q (w 0x182418b4ccd82ce 0x15f45588568999f 0x6b4611837299a3 0x334e32786a89847) (w 0x308a66ac6ef0ef1 0x10fc3014c23999a 0x2e263228b88999b 0x335e1de83bf0ad1))) (q (q (w 0x2ada526cccb1499 0x176c41f4cd999ae 0x1aa466686aa99b7 0x33760168116999b) (w 0x8c466fc0910565 0x12241e4423185a2 0x189424744838906 0x158a312c43b07e6)) (q (w 0x2f1c21c8a071426 0xfdc5b24ce1899a 0x1a4a671c68d0d1e 0x198426583bf16ca) (w 0x57c29044cb99c6 0xca673c41919cb 0x83200dc3e50036 0x2d4142801b0d8a))))) (q (q (q (q (w 0x24c39c401b8166 0x11942b94033811a 0xa162d6861a8127 0x16d43134ce9857e) (w 0x1aa467086ac99d7 0x33b6336883c99c3 0x5c2610c13f1841 0x93c313417180b2)) (q (w 0x33c6556857a99df 0x20b2679cced1085 0x100c41a4cf58ce2 0x33e6201851099ef) (w 0x147a67dc48b0791 0x341ec4cfd82c2 0xba267fc4af17a2 0x1be4387822d0412))) (q (q (w 0xd9400e80c90d6e 0x1c5c15482ab06c2 0x98c1d5872512e6 0xaac02183649a03) (w 0x1c94681c9730e2e 0x340613183ab1a02 0x171a681c2631a05 0x14b441a4d0584c6)) (q (w 0x342629386ac9a0f 0x1f8a685c60b0b79 0xfcc3e04d0d89c6 0x1f062c08ab10afa) (w 0xc6431c80e305fd 0xefc1e184929a1f 0x344e20189369a23 0x1ce268ac319066d)))) (q (q (q (w 0xbbc26d4d17821a 0x346618b864285df 0xbfe19b80db05fd 0xf268dc45d0af5) (w 0x19a441e403d87ea 0x136c1f686929a3b 0xdd413a8c649a3f 0x147c5264d2186e6)) (q (w 0x141164d238a4e 0x1de43bd86ef0776 0x162c782410b66 0x26ac3df81d7106d) (w 0x22a4232889a8ef3 0x270e2a389c29357 0x226a692ca930b01 0x11942ba4d27810e))) (q (q (w 0xe040e789de9a53 0x2a362768a8c93bf 0x32ea60ec4cd1839 0x16643024cbb81c2) (w 0x2d962cb8b648c0b 0xca04cc09910d9 0x5442a4033812e 0x134e27584d290ab)) (q (w 0x301a275c3f117dd 0x13cc68f486d8782 0x2db65228b6c97df 0x1eba3a7c3b70e9d) (w 0x164c3cf47af878e 0x10261da84088f3f 0x1f02132c1f504c9 0x292467147c18b2e)))))) (q (q (q (q (q (w 0x178e2c885e2980f 0x2aa114c1f30451 0x134a054c0a90016 0x13cc59e40ab8aba) (w 0x15362a68ac289a7 0x18aa17ec01105f9 0x7545d9462b870e 0x2ece14b86029587)) (q (w 0x338e02c85190841 0x18fa65ac8bb1969 0x295268fc8690cca 0x19144638d2b871e) (w 0x1a2c29385450672 0x19a44628b550d26 0xfb41f483eb117a 0x79c0ba880f035e))) (q (q (w 0xa3c4c343eb83c2 0x34be4ec85709a5b 0x1072698c4031689 0x28545414d338862) (w 0x125c3214d358ed2 0x1dfe3bf85b29a6f 0x237269cc3210d19 0x1ce269dc7cf08d2)) (q (w 0x144a050c0a1013e 0x100c2e54d3d8806 0x35064ff869a9a7f 0xfec01f4bbf977e) (w 0x351606c83729a87 0x172a6a3c2f50cc5 0x17ec35647858f0a 0xbd418b8d1e9a93)))) (q (q (q (w 0x17ec32f8bba9a97 0x353e2ac8a929a9b 0x91e425824717e1 0x3546159832f06e1) (w 0x802366c6cd0169 0x16540078013002a 0x355617688549aa7 0x1c7a6abc4c70cc1)) (q (w 0x1640b9471f8dd6 0x2a726accc5506ea 0x18e466e4d5b899a 0x357e253802c9abb) (w 0x4de09b81350d71 0x148269acd350125 0x10643b64d6182c2 0x2a0c3c08a889ac7))) (q (q (w 0xdd41cb8d548f03 0xbd41b84d6586f2 0x35a60158bf09acf 0x1cea6b5c11906b5) (w 0x197c3544d6d96ce 0x345e08a8d168cbf 0x1a4a28cc5191ab1 0x19826b7c3f307e2)) (q (w 0x1f8a330c2f505da 0x2e2434d4d71820e 0xd446a94b898a1e 0xe541b94d73869a) (w 0x2c5658a8b0c9aeb 0x35de02b805b150d 0x31e26bcc3590d1d 0x43c3f34c798222))))) (q (q (q (q (w 0x1c041d54d7b8212 0x2b9e57386aa9afb 0x28e4525859f192d 0x11a44d181490dc6) (w 0x9ac62a4a3980f6 0x5400781fc9aff 0x4c00788569b03 0x226a6c1c8e1002a)) (q (w 0x20526c2c8e3044e 0x6844d18d878272 0x2fee2d58bfa9b13 0xd8c13181391039) (w 0x362436f89f906c2 0x3636327868c9b17 0x363e46e840311dd 0x2b7a6c3c1491b0d))) (q (q (w 0x19c44954d918806 0x225c13188a69b27 0x54007885e9b2b 0x7243dd4d978026) (w 0x52440341cd839a 0x4ec4074d99827e 0x6e40de87ce9b37 0xaac4cd89a29b3b)) (q (w 0x365e4818d969b3f 0x4c00a800f0e79 0x5437f4da19226 0xaac4f3844a8dff) (w 0x368e03c8d9e93cf 0x36961f683f71289 0x369e1f483f11289 0x36c0ff841505dd)))) (q (q (q (w 0x21942668d5f0c82 0x2b645438da50792 0x25ea6d4c4a70a3e 0x113a6d5c093010e) (w 0x1146364dad810e 0x33a2636c2ad0552 0xeba3cbc2bf0f2e 0x6ec1d64ce9857e)) (q (w 0x9042d94daf8676 0x21c46e4db18b42 0x36d604389c09b67 0x36de15e80791485) (w 0xba432687110f41 0x1f043494711860e 0x1a2a3e0c5030d1e 0xb726dcc59b0b2e))) (q (q (w 0x94416e4dbb849e 0x20f26dec0c1017a 0x2efa6dfc7fb0376 0x19025dfc38f0a6a) (w 0x175413e4dc185ea 0x77c4e54dc38442 0x2a5e10d8a969397 0x34026e2cb370a21)) (q (w 0x19ac334837d0682 0x98c6d14d018cce 0x372629b87349b8f 0x2cfa6e5c3471795) (w 0x2d9c3d04b3f8716 0x11602282688f43 0x373629d85370e75 0x193618687a10c99)))))))) (q (q (q (q (q (q (q (w 0xab23d0c6451119 0x3722022c2a9008a 0x1c64154488d8a76 0xaac00e822c8e33) (w 0xf8c2ba4dc98552 0x6326e7c46f0c32 0x119453d4dd182aa 0x373c296853b0a6e)) (q (w 0x292c4ec8a831512 0x1c9c395872d142a 0x372253dc5db075e 0x29da377c6b50dde) (w 0x10bc2f54a77895a 0x372629685728bd7 0x2aba5dccbb90e4d 0x1a046974dd382a6))) (q (q (w 0x34be34d8a550f6a 0x34bc33d867917ad 0x2f5e0a286ae8cf3 0x17a2697c5030d1d) (w 0x11f42c045e98dd2 0x15f42aa84828dd3 0x2dfc57a8dd58b02 0x37661658c969baf)) (q (w 0x2e6e24b86451735 0x2e2650a8a331711 0x2f926e4c4711b91 0x34226edc1490a5a) (w 0x276430e85730bb2 0x3426395872d1496 0x2bda6eec4b70e9d 0xfdc2de4ddf8eb6)))) (q (q (q (w 0x25540d04de18d1e 0x25543928dae9bc7 0x379e0bb857a9bcb 0x160a6f4c13906c5) (w 0x37ae28186590906 0x37b65f584f90af9 0x15f42bf84fb0905 0x37be32786aa89f7)) (q (w 0x37c61d6832706c5 0x1c5c154832b06c1 0xca438c432b92e6 0xcac39289b1064e) (w 0x5045eb432b8706 0x26c654a89e48e33 0x5dc5ebca950b01 0x2a526f9c5550ab2))) (q (q (w 0x37d62bf85810ab2 0x37de041807f0d6d 0xaaa6fcc0e305f5 0x5245c44dfb9336) (w 0x37f60a48a0d0a5a 0x13926ffc40316d5 0x1a62272c3bb0eae 0x29ec2e4475797f6)) (q (w 0x1ee413185db1a06 0xe0c15f83af0e4a 0x2fee2428cfa94f7 0xd824e3c9c70759) (w 0xc1c3c68cfb84c6 0x10ac25d879f0416 0x1c5c50a869d0d36 0x2c8c392872707be))))) (q (q (q (q (w 0x14b41c183af13ba 0xd840648b868417 0xc64265478d86ca 0x25544b14319980e) (w 0xebc681c725170f 0xc7418d86a89c03 0x36341fb87309c07 0xfdc5e34731930a)) (q (w 0x38164c28d8d1bde 0x303e607865b1bc1 0x86c32d83151999 0x17b63c785ec9bc3) (w 0x33323c7c67f0c35 0xc6c19b4e078cb6 0x21c4d14315862a 0x11f40f38df49c13))) (q (q (w 0x383629a8b889c17 0x30fa707c3031881 0x8bc17f4c3f85ee 0x38462ce861a85ff) (w 0x68a709ca950af9 0x21c4e44e158d7e 0x16841564e17857e 0x13ee0f484fa9c33)) (q (w 0x386e2aa8aad1be9 0xdd43b8837b15d9 0x9d45f34aed8aea 0x38760ae8d6497cf) (w 0x2a461b98a9106f1 0x266e0d1899b055d 0x24b270fcb890dbd 0x1e44e04e218cda)))) (q (q (q (w 0x11b6236873a9c47 0x68a712c4dd13dd 0x1c7c1c84e278dce 0xdd402681988e3f) (w 0x38ae296869a9c53 0x204a716c0791391 0x19145cb4e2f871e 0x18e431d819a9c63)) (q (w 0x38ce2dd86928c77 0xce45744e358792 0x38e615e8e2c9c6f 0x29e43e584650fb1) (w 0x38ee09d8ad494f3 0x198271ec0831855 0x30743474e3f899a 0x390e2dd83c89c83))) (q (q (w 0x1faa693cd271059 0x832533ca671676 0x21c0d14b3b8686 0x36060098d809c8b) (w 0x391e32d83550d1d 0x392600a801302e5 0x2f1c1e485f90d59 0x393635e861a9c97)) (q (w 0x393e16b82d910a9 0x247271dc52f1c75 0x289413e4e51948a 0x247437f4a2586e2) (w 0xaf403e8a608dff 0x39561cc8d489ca7 0x2d3a72bcb750dc5 0x7ec19b4b4f857e)))))) (q (q (q (q (q (w 0x396e336873c9cb3 0x19b44824e5d8e7e 0x24a730c90b1cbf 0x2c6a731cb4f1582) (w 0x3da732c0931582 0x24a069c0d309a2 0xafc07bc4650e2a 0x35626880d49ccf)) (q (w 0x662683cd07108d 0xe3c49e4e698a4e 0x1440b94e6b903e 0x24c4ed89989cdb) (w 0x1f1433887d49cdf 0x23f4335889c9ce3 0x360472483789ce7 0x39de33588229ceb))) (q (q (w 0x315a73cc5270ae5 0x4cc6f14e7b8dce 0x119c61e4de38e4a 0x2ba261ec7c5115e) (w 0xe7c6a44e7d92ae 0x236c09f88129a93 0x27e41c18dfc9cff 0x3a0e33888bc9d03)) (q (w 0x1c6c1d782a706c9 0x19c440d42a78e5a 0x39dc4064e85901a 0x3a1e68e88449cef) (w 0x5ca744c06f032d 0x35d2006c00b001a 0x39d26bac0131aaa 0x5b442b4e7590aa)))) (q (q (q (w 0x3540984e8b82de 0x3a361bd82a281ab 0x1a3a747c149112d 0xe7c7444e918cb2) (w 0x3ce07981949d27 0xaf46e34e958a96 0x39660ff8e589d2f 0x36d274cca691269)) (q (w 0x3a765218e9b8652 0x3a7e44e867111e9 0x238a710ce21127d 0x14b433c4ea18cd2) (w 0x199c334892a9d47 0x7d40f982ae9d4b 0x27e43928df09d4f 0x334a6f8c6df12aa))) (q (q (w 0x2f2754c5f5073e 0x19843474eab80c6 0x1acc36a814e9d5b 0x3e439c414f8196) (w 0x1444202850e8d67 0xd54329868e880b 0x3abe296892e8dab 0x3ac647285db11cd)) (q (w 0xcf644d833d11d5 0x4c00780150e85 0x3ad60e788129d67 0x23da012c24b0049) (w 0x26ca125c9370a5a 0x38e31e863f01c6 0x398a75bc64f180d 0x38d275cc5270bb2))))) (q (q (q (q (w 0xe6442a4e358f5e 0x2d2e1318b4a9d77 0x2bda75ec1b71c75 0x1e145b54ebf8a5e) (w 0x20ac578478584c6 0x3b064ff86969057 0x2d0a761c2911b01 0x364c4554b438cde)) (q (w 0x39ec3b04d939686 0x3b1675f81b71cf7 0x4ec5c74ec7810e 0x6dc6c44ec98806) (w 0x236c41a8815010e 0x27ac62b4ecb916a 0xc8431f49eb8a5e 0x2e405b84449d9b))) (q (q (w 0x23041318930816f 0x39ee73d8b608173 0x3b3e4598087105d 0x249a641c2631905) (w 0x11944f54ed18cda 0x3b4e0db8b0093d7 0x3b5644b866b1189 0x1f8a76bc1d50ffd)) (q (w 0x1fea76cc1c303aa 0x3b763f58edb8ce2 0x54009800f10b5 0x3ace48c8eb29dbf) (w 0x23aa57ec46515f9 0x27aa271c7f109c6 0x23cc76f49eb810e 0x115e1a684569dbf)))) (q (q (q (w 0x7343f081d30f79 0x3b8629e8822839b 0x3b8e409853d11d9 0x315a770cee11285) (w 0x3b9641288ed010e 0x2582773c0310241 0x15c42b984e308ca 0x74c3f144e38ada)) (q (w 0x6f43dd49618382 0x1a724b0c9610f7e 0x33e2774c8ed1d62 0x3d2775c1a10eb6) (w 0x133e0c98197099e 0x328a776c8551459 0x3bbe0d1819f010e 0x172778c4c316d9))) (q (q (w 0x52447f4ef38866 0x25f44c04ef5918e 0x1f1a4bec5750ace 0x67c03c87cd0292) (w 0x4541004ef78346 0x19a43ee4ef9821a 0x1d9c2ba897d1302 0x119c3ed497d92aa)) (q (w 0x98c49b4efb91d2 0x339c47e4efd918e 0x250c293852d1dc2 0x38867528e2099cf) (w 0x24e4770c66d1251 0x238c33688e89dff 0x1d9c2338cc29e03 0x3c0e76889329987))))))) (q (q (q (q (q (q (w 0xd92782c66d125d 0x231474c88230272 0x3b3c0a488da9e0f 0x3c260d1819f010e) (w 0x3c2e3278c9b1309 0x38ee40d8e3b11e9 0x24ec47e89eb1045 0x167c22649eb91d6)) (q (w 0x1132787c61f1e1b 0x28bc1568f118b4e 0x3c4e3ce87930e12 0x251264bc2c1192e) (w 0x11342ba83cb09ba 0x1b8c4aa87490ece 0x27ac04384650342 0x6dc49d860f11d6))) (q (q (w 0x258c40a41b79046 0x26dc1554f159602 0x3c5e3348912936f 0x23e278cc4151cb1) (w 0x54c50d4f1b9506 0x9ee4c8827a9437 0x264647a866911f9 0x2ec06083f5007d)) (q (w 0x338e2198ce287eb 0x34a6a1c2591a85 0x28c05040d38646 0x28e0808c788143) (w 0x36a263cc0ff1af5 0x76c6e94d7b8b2e 0x351606d8d449b53 0x345a58ac2ed1629)))) (q (q (q (w 0x154c59c4d178226 0x304e1e08c129673 0x35323bfc58f0efd 0x16442f44d4d8436) (w 0x17ae2c885ea8bd3 0x38e26e9c1e31bad 0x6fc6db4dd7837e 0x38e60d98ec89b6f)) (q (w 0x34022f6c5910bd9 0x14641ba4205840a 0x132e52484ca8a33 0xc62680c2171a95) (w 0x7d400d43199492 0x2ce632a8b388037 0xc2a609c3f11825 0x119c225430b839e))) (q (q (w 0x43c08481fc9a97 0x3c6678c85209d93 0x9f278ec3cb07f9 0x176c4834f1f8522) (w 0x146c17b81709e43 0x217a791c6430a3e 0x183c20e4f259b52 0x4fc4124f279532)) (q (w 0x3cae0dc87bc9e53 0x1f8a0d9c1b318ad 0x6c440f4b039606 0x6c45804f2d9082) (w 0x2c0c0d88f2a9e5f 0x1c7609f871c9e57 0x4c2798c2f303fd 0x20f201ec581007a))))) (q (q (q (q (w 0x24ba799c81b1602 0x3cb43ff4f358cd2 0x24a416087d49e5b 0x16c42d789869e6f) (w 0x261e11289869e73 0x27cc1b18b8b111d 0x85c17f4b8b8e2e 0x3cee253851a85ff)) (q (w 0x201c41a85350e39 0x1c76420882f107e 0x8b279ec497168d 0x1b3c2c386f70002) (w 0x1644682400183ee 0xc1411e80010b1a 0x2d2c1b282af0512 0x1e0c38282631352))) (q (q (w 0x52436f86e313f2 0x7de5c98b5a8003 0x1efa11ec2e31695 0x3cac5818807038a) (w 0x24c4fa8cf88b1b 0x33e22c8c13f0a5e 0x470446cf827e 0x19a439e4001810e)) (q (w 0x2fc03181ec8def 0xafc1544b038186 0x34160ea87ec9727 0x347c5f882b115f5) (w 0xbd41108cc11a8e 0xc5c58a8d1e8563 0x59c58ac2f51642 0x3cac0ea8c789e57)))) (q (q (q (w 0x67c7434f2b9db2 0x15c43b88f3f8dce 0x5bc0ae8ccb1e83 0x332e37b8b150266) (w 0x332c7a1c66912b5 0x3884795810d0226 0x27646944ccb8ada 0x372c307872d11c6)) (q (w 0x1fec53d8383124e 0x233c488892f1252 0x332c039899f0cd2 0x3cac0898ed89e57) (w 0x28545318c9e9e57 0x372c296872711ea 0x249c2ed83831586 0x19a449789290ff6))) (q (q (w 0x3cac3088317133e 0x15b47a18ccb1c42 0x8046a38e5894c7 0x298e0838a629997) (w 0x372e2968bb71c55 0x35d2795c0ff1079 0x2fc27a2c3750732 0x144724822f0492)) (q (w 0xde41ca839902de 0x3d1e17a82751ace 0x284c7a4c47908b5 0x1054292852109b2) (w 0x9bc6ba4f4b811a 0xd1c6db4d759e8a 0x19a43fd87d5107a 0x21c4e686829e8b)))))) (q (q (q (q (q (w 0x39a2341c2bf08ca 0xe6c03180e581ca 0x276471d81230ae2 0x1ca43968f4b0da2) (w 0xd1c341899911c6 0x19a448987fb107a 0x298c03981131e8a 0x39a608686f6939b)) (q (w 0x38ec41e49cd939a 0x59c0ae816f0cd2 0x1bde06c86f69e9b 0x15b47a189cd1e9a) (w 0xe6c0aa8c22939b 0x73c0ea8ed90fc2 0x273653189cd035e 0x2740298a7915d9))) (q (q (w 0xdcc12e8c8495db 0x41c4e64c8586f2 0xdcc17981fc939b 0x5744034f4d86ea) (w 0x3fc3594f4f82ce 0x262e4c583ae8d67 0x26624e6c9cd1299 0x23d41a3896312ae)) (q (w 0x267c3348e870ff6 0x3d2c34188e29ea3 0x3d143348913107a 0x1cc53181131ea2) (w 0x2662341c107139a 0x3d440394f4592d6 0xdc5e38e929ea3 0x3d12749c0bd1b7a)))) (q (q (q (w 0x15d444587710cfe 0x32a430f4f45857e 0x19f615f867d0d02 0x149c2a88a3f13dd) (w 0x2f1c07983c88d03 0x234749847908ea 0x2abc3dd40f380c6 0x70c0ea8d1d01fe)) (q (w 0x1a0e34181af03ae 0x39a2749c10712b5 0x1acc3f346838d06 0xf2414e80b68d67) (w 0x30405e8dbd178e 0x238c0f1845b07a6 0x2ac22e84651302 0x54c7a88ea51e8a))) (q (q (w 0xafc47a8bc11036 0x244c028804b00b2 0x1cc3418669117a 0x3a92055c9cd14c6) (w 0x2ac340851b094e 0x1a0c3348059057e 0x3a4c5318073139a 0x1a0a055c56d0cd2)) (q (w 0x1f82055c0ab0dee 0x347405bc15301fe 0x1a060ea81c3039e 0x206a37bc6830156) (w 0x73c334873d02a2 0x143c25a840882a3 0x54474344098a22 0x1a0c05581c30dee))))) (q (q (q (q (w 0x3ce0f180f28157 0x3882055c0ab1299 0x54613a837905ea 0x48c2b8837b01c9) (w 0x1c943b38063075a 0x25544be83470da2 0x38ec0cf87fb0dc2 0x19a447a8149020e)) (q (w 0x1fec51f8ac281cb 0x147c08385270aa2 0x3a4c0724683894e 0x267c3348e870d06) (w 0x44c0a8856d1d4a 0x1fea072c0ab14c6 0x23d42978ac31e56 0x5a4334881b147e))) (q (q (w 0x1bde0ce816702a6 0x25f6232861311c5 0x27361d8867f0c3d 0x25f474981331631) (w 0x15b437b8669107a 0x1902072c0e50156 0x41c3f346f78946 0x3960728e6892fb)) (q (w 0x35aa531c1fd06f1 0x25f472c820f0426 0x73c0e1880692fb 0x35ae0e188329783) (w 0x20f2734c5510a3d 0x3a963348e938386 0x1aca795c1af0de6 0x3cac0e186b383aa)))) (q (q (q (w 0x3cac0848ea49e57 0x1f82055c0e50156 0x3fc0a981cf03aa 0x19a4084873c9e57) (w 0x2ae07280ab0d02 0x3a92340c1c30e71 0x2f2055c0e50156 0x2ac4a640e5806e)) (q (w 0x253658a8e208157 0x27ac22d852f1665 0x2764543882311fa 0xe6c26c83af0e5a) (w 0x2b7403a805b06f6 0x32141bc8373108a 0x2c8417a8113062e 0x224c15f894d1c42))) (q (q (w 0x4343b2494d9276 0x23aa4a6c94d13d7 0x276467380930c1e 0x303453d872d126a) (w 0xafc48f88d71286 0x183c74c83649667 0x119439288eb0e2e 0x14bc09f89df075e)) (q (w 0x231444982bf0702 0x167c2d089e8990b 0x1d82673cc9713d3 0x1e1428885a518fe) (w 0xf4c23c845b07fe 0x3d40cc8527178e 0x1f7403a806301e6 0x1dcc32b8dc71b3e)))))))))) (q (q (q (q (q (w 0x248418b89351d32 0x24ec44982bf125a 0x23140a48e210022 0x208c08988450c1e) (w 0x224c4628b33190a 0x1d2478740f39276 0x382404386e31496 0x25544b2465788ca)) (q (w 0x3cc1bd83af0e4a 0x44c422865711d6 0x24b444988c5057e 0x2ac49d894d11fa) (w 0x119404389e681e7 0x44c4758e99108a 0x2a1c1ff84150832 0x224c15f8e2101e6))) (q (q (w 0x27ac055894d1276 0x27ac0a880f38156 0x1b9c4b241518156 0x3ce24a6c5710ee2) (w 0xebc30f837f06fa 0x184c07949e79496 0x31fe2328be481e7 0x255439289e70dc5)) (q (w 0x13846198d6c93cf 0x35b408388029adb 0x21cc4aa872513ce 0x1194496891f11ae) (w 0x35b658c896511d6 0x31fc294852b08ca 0x211407988eb0292 0x24ec0a888c50226)))) (q (q (q (w 0x208a079c0ab11fa 0x2f9433281390aa2 0x11946358c9f158e 0x106429388eb062e) (w 0x129c543851f082a 0x3884089884501e6 0x2ac0a888c51276 0x33a2079c0ab13d6)) (q (w 0x3d1c3b0889312d6 0x2bec24b8d1f0a1e 0xbd44908b0d15ba 0x23aa0a8cd6706f6) (w 0x31fe30789eb98fe 0x14bc7108151062e 0x5bc422882311fa 0x2ac49d816702ba))) (q (q (w 0x54607980570266 0x32142c8861311d5 0x164646281531046 0x27e45198b1f1695) (w 0x1cec35c89650dbe 0x36f40f1880309be 0x2f1c1e484450bfe 0x11ac237845b07a6)) (q (w 0x247c46b887308ba 0x23f4462893b1242 0x23ac5f28893108a 0x195c3b980830fba) (w 0xafc5998d9f1b46 0x12c02c88931d32 0x211418b8e2100a2 0x24d42c8894d02ea))))) (q (q (q (q (w 0x24b409988c511fa 0x544020893b01e6 0x184c4f545ff8156 0x24d42c888450bfe) (w 0x3cc099815111fa 0x32122c8c0ab1276 0x24ec0a988230c22 0x17fc63f88448bff)) (q (w 0x3cc0a881330b22 0x164605588fd1276 0xaa41bf837d130d 0x279c38282a708de) (w 0x259415f86e30d7e 0x224c74c82bf1b3e 0x24b448f88d710e6 0x14ac29488c50266))) (q (q (w 0x14bc4118153108a 0x3cc0a888fd0b22 0x23122ffc0ab1276 0x23ac23288451ada) (w 0x54409985ff0c26 0x54c29585291276 0x1644079852f1046 0x38222ffc0ab11fa)) (q (w 0x183c475846513ce 0x247c46b8873057e 0x195e42288fd118a 0x195c3b9c6111125) (w 0x14ac41181530bfe 0x23f42c885290a5e 0x24ec0798151125a 0xafc53245918156)))) (q (w 0x208c1c088931e0e 0x276427145ff918a 0xd8c38d8613020e 0x31a479182e30a4e) (w 0xc5c2ff8e21094e 0x208c1c088451276 0x4e3918a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,297137347494770285183347638311),(4,14794586003383372562438),(6,981871590655615111),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(13,24846642993039092099235815724867576661325478240270),(16,70427603630808318149271692),(18,11678310537),(22,14497235079),(25,932325396946477086),(28,954875282531164297),(30,4564077006535383658608659358941318),(34,747805852612901954708832616486),(57,1425454),(73,12987016787981905813536),(76,932325396946477102),(80,932341339932188702),(81,10671439896),(84,927837191354318991),(85,9150666025084814041185),(91,6752224488539927314456),(92,8855491099955487432747),(103,15532527832722422530067),(104,534854176828936409132123234440),(105,134700644655253),(106,606655908033303576105819775112),(113,9003105606937009922230),(114,62871558931738411075223692),(115,703177750965524787600633831443),(121,74962256077505792614080544),(123,34155991763780352463994912),(155,123615100178952994481725446),(158,9335174031210079281335),(167,1683603422718953213516427619811334),(168,614090801934632012824680603680),(178,111225787599529900205940815),(184,7490215850328657715346),(186,981886983952629915),(187,1026944424327389391),(192,212523165492200682788326650029407069528578917757329434),(198,932332544577454225),(200,121508719665298),(205,9187577560622870315190),(217,10551947454772330766350),(219,41210997089148328420740565748479680538),(230,702645114417979425),(251,828762948696940718),(252,1121529911972421813),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,36573953943844320935542831),(261,1393959929388056814236432653625223710675165216),(262,14905419600110310195234),(263,92918531571846),(264,95117554827398),(265,99515601338502),(272,1859759),(276,2089335797133173826439968242941962),(277,10846928735012546469894),(278,10847144912192706764806),(280,788223404620783751),(283,95668787273862),(284,55012618834602977764950150),(286,94907281256061970101428255),(291,8965959894120512495790),(292,833262149740863630),(293,9298212975316300472413),(306,163425616307353245215308726278),(307,2150183021712667094620374800023562),(308,10994736881380184383498),(313,190767415156762),(317,6862972516324592582815),(318,1053937981860438154),(322,13577348635934797389872),(323,7383693401798483610300883088785451),(325,1360181098931675150),(339,129357276573792385525563407),(344,9298276039460415529135),(353,2028448957264014187371642673709073),(355,282280554095039643588457807889),(365,833263249520951440),(367,131953275027600),(368,874060931337305936670510252112),(372,11289920813158069854226),(373,11289920815357093109778),(375,128107601871054),(381,837769598330101906),(382,8929066404873044705419),(383,8929061902373466005673),(389,563003285641297949),(392,517249969341432039186687935647780430217282),(393,102816753819818),(394,103916131229862),(395,1917155),(396,76171514204273408931684519),(399,66498742218954119836795020),(405,4611951761045194137642),(414,1117005969499996217),(420,614054529363309102598229131288),(477,14499591248083033849922),(488,1468229558448218118),(499,124523196739434889154707464),(501,557133773543498658208816439354),(506,435805674616520401644369838214),(514,57491443542417847953778846112267059206),(515,12175256455500821782538),(516,470970237928200221631537325737655631298570),(527,8634067138824709456076),(538,130306826453197),(555,1139547609419407541),(566,1010189298781407367250458460177),(576,1094498417932353582),(577,1026944424327389329),(586,1080987070167130256),(588,37782510945687009552105504),(591,1522279351851835410),(606,819740902477504566),(609,133605831155925),(613,76171514204273408931692711),(615,465519862336850895076083253388),(617,1121529362753642697),(625,2765619114574402555456351703973318643968901146),(626,297135835857880420980431011864),(629,133055538405577),(634,125358889861273),(637,1026944424863801489),(638,1121521666105114777),(642,76171514204269013838307544),(652,66800641758581733673123996),(657,8670960626972128403595),(671,2515266406971510306941989988876316),(678,9335110971468977643707),(690,1135030266232520860),(691,12987016787981636993041),(707,282280554095039643588122443794),(708,1117027414004367540),(709,1982691),(710,711654513233231905),(712,614090803078330145394672803872),(729,13282196222757367775272),(734,131957033337000),(753,2535581007851665260734022372622370),(756,277331515939561726010775109666),(757,307042076882487431396084695084),(758,307042983687456028022492430370),(759,1094498968829124791),(760,1121529913046130869),(763,130307229155533),(768,1135039063399416012),(769,1080994218401956012),(770,1135037413930541228),(771,1135039063399170220),(786,1067481219825541326),(789,4612203982417885093917),(794,9335151511563212128460),(797,9187573052623585460403),(804,517282369375258677201055587897399556145186),(805,1085492869623152800),(806,2434178864865948503441732438204450),(815,9335169527061367193780),(816,9298262511619103187123),(817,9298276039463032791218),(818,1135043461982617780),(825,1837534626316075062),(828,4612231007314788188192),(830,4464621021529240887328),(832,5829828728713110102049),(833,5132051334778516949012025143246945),(855,14351864145614343323654),(856,1860046026913169450),(857,55313743318209230297899038),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3023169),(863,3514655),(864,3547451),(865,37782916774058281973399612),(866,3318025),(867,3318029),(868,3350797),(869,3481873),(870,111526358554691710335696904),(871,104576031414278396255363101),(872,3449113),(873,3547417),(874,1121529912375025817),(876,3416349),(877,3547421),(878,3023135),(882,136905573728409),(883,3547423),(884,1013428677307007121),(885,14794739135668052885538),(886,3187015),(887,411078048925814595148352666896638757109794),(888,3186987),(889,788217906391629963),(890,14647165200672710262850),(891,134156727787698),(893,3318091),(894,623997044361353740367232049351),(895,1089970077414260850),(896,1445681871819423758),(898,3481903),(900,3547439),(901,8855450584058294812829),(904,36272091640008663909163026),(905,3383607),(906,1589832797848731696),(907,3383611),(908,117570471193471488694116358),(910,4868357726708106529163214493966366),(911,2515266397298923014271456770277404),(912,3350845),(913,80273610948675),(919,4169432579003828797472),(920,9335174031211018780849),(921,2028448957264014187361744988487686),(922,14942313105852063088706),(923,80273610948709),(924,711649014735487006),(925,15052993570294320398402),(926,80273610948710),(927,1089951383434608754),(928,819754099772031030),(929,1080944184179867760),(930,1661872248267030542),(932,3481935),(933,3514703),(935,34458075586179676921987090),(937,702641815480746012),(939,114857140170669537115316284),(940,2842945),(941,2842911),(943,3514715),(945,62871706699349633019265160),(946,1116972981198831736),(950,986403780672577675),(951,851282596369686674),(953,136355213410350),(954,9335174031210213761241),(955,3383655),(956,123155906691105),(959,297137347494716228791800496162),(960,37783101309053563100954672),(961,3416427),(962,264948790484262715057731133471),(966,52174511276858908223245567086349860904),(967,13577348635934797013040),(968,1053922586415644778),(971,36574175493948579256852512),(972,136355885244595),(975,297140974714950986839901093940),(976,133605830336563),(977,136355885326525),(978,1013428677374484683),(979,1562793056464879630),(980,11585118278274758623261),(981,102266997989522),(983,1139547611030290645),(984,2974049),(988,3383659),(992,1121520014622720153),(993,9335174022963675136160),(1011,684627416971264024),(1028,133605831188693),(1029,1094495670428213395),(1044,37783211994004011390222362),(1045,12359881541468409315402),(1060,1103507267192979656),(1061,8965959894120512471208),(1063,819735405792378934),(1065,837749804301860922),(1066,1026919683100868776),(1067,927821796849270862),(1069,981864992377716826),(1071,1008886590141939808),(1072,1441184320109936669),(1074,1026942225639629000),(1076,133605831123122),(1078,9298280542513911234761),(1080,24181431311140196295327758),(1082,1711436585662906397),(1084,1135006073687965820),(1086,1094477525197996179),(1088,9187505493132019638479),(1089,1094495120471482569),(1090,1094493470600011923),(1091,1026942225236975816),(1092,76171514204269013099806900),(1093,34155991763778153507848224),(1094,122408351372412926619615298),(1095,12765561280206010277917),(1098,14161338506),(1186,133605361385670),(1187,8264925050529462878257),(1188,95667176218673),(1189,12322934001327489499206),(1191,16644964464),(1192,125359158403281),(1193,2031798),(1194,3383583),(1195,2629919),(1196,176473763995674),(1197,1117015863091576921),(1198,1013427028241268936),(1199,157783945510944),(1200,711652313672720417),(1201,1288079525166710815),(1203,10201538584),(1204,16644833376),(1205,3547457),(1206,157783677075488),(1207,7708172360418669915138071471022162),(1208,8264979067335235330075),(1209,3383599),(1210,1585320401054597151),(1211,981886980193509403),(1212,194065950040090),(1213,194065950040078),(1214,1116993322700849286),(1215,1491065),(1216,1080943082252017745),(1217,8855148803293056737310),(1218,1139547611231617208),(1220,15033376864),(1221,2213825487468602114080),(1222,1026940026280878283),(1223,15704465514),(1224,16644784218),(1225,1026937277300465809),(1226,103366643630123),(1227,2515288693821595256373964144181282),(1228,1441214006924009504),(1229,1734183115005916078094),(1230,1080949679992578107),(1231,16644522042),(1232,12987016787981636935697),(1233,10551947470165694996494),(1234,10551974509357457203214),(1235,4868362681491353118093168675512459),(1236,11142315338119512449038),(1237,8855364996965891448886),(1238,1094477525801844870),(1239,14630723674),(1240,75264524628598617919791264),(1241,837771247731761298),(1242,109962371203209),(1243,14508844018487257410519054),(1244,1288082821822488590),(1245,134704738697353),(1246,2213875027614258954266),(1247,37782510797050629058805791),(1248,1771099121151472033806),(1249,8412728727934975844506),(1250,136904768422041),(1251,270246766115545102),(1252,270242368069033998),(1253,1013424278857834649),(1254,111232981865750740873904160),(1255,3121505),(1256,1085491219751624864),(1257,8965964399367460831366),(1258,76168193357941247314985006),(1259,5940414605465745850424),(1260,3514721),(1261,2892097),(1262,37782510941179011878223904),(1263,3579082725449796026397),(1264,2213825487468333629454),(1265,1860030631871299598),(1266,1085491219751575712),(1268,31738103154494604124217358),(1270,3121473),(1271,3579082729847909646368),(1272,34156139369260888915304480),(1273,3383643),(1274,2892123),(1275,2842939),(1276,3416379),(1277,2580767),(1278,707150362641645626),(1279,3121499),(1280,1134987379708313724),(1281,8412728729038447321295),(1282,9335079445721628926112),(1283,1139536065151606984),(1284,139103590367388),(1285,67705712620638843091812430),(1286,1414228693312036890),(1287,16980418780),(1288,136353267761230),(1289,1139536064883155144),(1290,3416445),(1291,11806425144171730042905),(1292,1008925625757204537),(1293,932333094467510411),(1294,932347937941610635),(1295,14315123807345938333762),(1296,16980418748),(1297,16309330098),(1298,8633923006042299809964),(1299,842270997591875723),(1300,2892079),(1301,136354475720800),(1302,1139547611231699122),(1303,3383631),(1304,29319845686895725909377038),(1305,3416411),(1306,1139547611231748312),(1307,2744607),(1308,2292167328366708793777896890294289),(1309,990912328639307915),(1310,138548934582331),(1311,102265051201597),(1312,626472924366164552817562976456),(1313,252227969559552014),(1314,16309330130),(1315,837756402579324955),(1316,16711983288),(1317,3481969),(1318,1135030266030686301),(1319,94905289007684416478355482),(1320,34156139382775536758947882),(1321,8634062630277010899082),(1322,4612208486565724749856),(1323,136351656599606),(1324,102816753819802),(1325,4169450593402606714912),(1326,76473561110659443088392348),(1327,11142315338119445266446),(1328,2213825487468602064910),(1329,6899884008973238616198),(1331,136351656902713),(1332,9150422825756194070571),(1333,990912328639144095),(1334,1715904447336824858),(1335,9335079442422691348680),(1336,1117027414004408500),(1337,8264789916147932979215),(1338,8264852992934283698191),(1339,1094495670428459155),(1340,1080977169931051089),(1341,2535581007247792759327057645002784),(1342,1085491220020134095),(1343,131953073455153),(1344,131951059410991),(1345,14020088508102268911676),(1346,136905573990505),(1347,133605361270938),(1348,13577366650333239574576),(1349,1135011022027169948),(1350,1026944424931451097),(1351,1950108670390173727),(1352,9298001285247925452954),(1353,125359426838732),(1354,1121521666642092236),(1355,136351858401432),(1356,1090000867967975594),(1357,1089990971155439762),(1358,623997044361407790160098787528),(1359,1026944424931451080),(1360,136903694680169),(1361,136903694032953),(1362,833265998635532440),(1363,9187577558973133029576),(1364,4219236424356049666835867795292294),(1365,23879015370781403396653070),(1366,1085492869623087313),(1367,720663361889640587),(1368,123709555318944),(1369,1562802403186180128),(1370,1094477526070542490),(1371,123709823721632),(1372,95667175931953),(1373,1121530462131003561),(1374,1013397337668722827),(1375,1103503417425625244),(1376,3023201),(1377,544988887400284185),(1378,87971601694747),(1379,1094498968963555482),(1380,1139544861244612796),(1381,136905573867689),(1382,57128644878783260614418486),(1383,136905573990569),(1384,8154384215269987958920),(1385,1292583126337929242),(1386,3579082729846030458906),(1387,1715921489766907935),(1388,120410617782426),(1389,6973675491067398676618),(1390,1094498968359362743),(1391,3394610777814538125343),(1392,18136064199188913963876366),(1393,1292566082363932698),(1394,2213875024315052974106),(1395,139104597278893),(1396,1441220603993653277),(1397,8633918497494601515146),(1398,326702146173786853372690145142225066393632),(1399,34155733486843123370377230),(1400,13356005721448725102666),(1401,62871485144761566481203340),(1402,1026944424662892697),(1403,104576031414278396255133725),(1404,32342381650910976496230442),(1405,134702725243050),(1406,10588940058399395668000),(1407,29319698112917294823981070),(1408,1288061931168718877),(1409,4543774787472882811956385713053832),(1410,12765709902292852490266),(1411,1562802403186245664),(1412,2434178864865468816020628893401122),(1413,1121530462131069129),(1414,1099011914909311159),(1415,13577312604388663763017),(1416,1589814654229102662),(1417,29319698112943136233275424),(1418,76171477315259724014502027),(1419,5132066197314388150353245138157755),(1420,3579064711049474465818),(1421,13577312604388730871887),(1422,8412701700842472407194),(1424,8966176068551893532811),(1425,37782510941183409924735008),(1426,846779546028163211),(1427,8892393620597372199057),(1428,1711489362825216060),(1429,8412701696994047139994),(1430,1873550777474809888),(1431,981903479915749491),(1432,37782916774041237999452192),(1434,1139547611231781084),(1435,1562782060006162458),(1436,76473524289237686672859340),(1437,122105197386626057571155993),(1438,1089990971088298185),(1439,15089999657227509891106),(1440,8265136760399987286172),(1441,1491059),(1442,4612172457219889520669),(1443,118761350349000),(1444,29319845736436971480768543),(1445,94904624852840169098043423),(1446,1121523865061089449),(1447,13577312604388260962351),(1448,9187577558973133103304),(1449,12322934001327489499150),(1450,136904298954960),(1451,37783101295536165739692064),(1452,76171477324280667164786862),(1453,828762948696916136),(1454,1058448728716075162),(1455,9187564034979104710865),(1456,104576695564619044209549341),(1457,1058469622188753101),(1458,131957033336999),(1459,15089945614031377539106),(1460,1121529911972389045),(1461,12765561280205473407007),(1462,9298276039463033012434),(1463,1121520016367927496),(1464,995415928669298886),(1465,3579082724901046706193),(1466,1914091971287842864),(1467,1094478076094898330),(1468,123709354016928),(1469,120960977616923),(1470,133597307232307),(1471,123708816728209),(1472,10551893412126692425745),(1473,1053937981860438159),(1474,616559428347343398083389521968),(1475,1860036677842763807),(1476,1032515441575152628765896966170),(1477,8377239354492949303023205873852442),(1478,24181431311140196295327761),(1479,34155069322960886986653713),(1480,94018647244934),(1481,1360149213027319846),(1482,1121529912979316941),(1483,1878069771875614780),(1484,238048294404128),(1485,74054491540395679445123098),(1486,1445724207648047164),(1487,819740897712545809),(1488,309519165923766794971811274812),(1489,3394610782210772688922),(1490,1058448728715903115),(1491,37783101309046964621672465),(1492,309520072064724675183499501597),(1493,4612208486017445355549),(1494,157783945576480),(1495,270246766115545114),(1496,34156139369251542462447686),(1497,1080994218401956011),(1498,13318999627365622546498),(1499,1715924790516842528),(1500,1445724207648178236),(1501,1139544862318100653),(1502,940931153109909574209830871072),(1503,4612208486017445126173),(1504,86871888371745),(1505,12765628834750780817487),(1506,1932097572630626384),(1507,1139536064882999453),(1508,1558361475721683018),(1509,1441205211099496473),(1510,14020088509751939129436),(1511,626472924476876542457211945160),(1512,1089990971088339142),(1513,37783211944482009621430304),(1514,1445708812874612768),(1515,9187505493131415617696),(1516,1589839391898402848),(1517,1094495119531548811),(1518,1058466873409495179),(1519,1445681871819456526),(1520,76473192009122789901680778),(1521,1135043461982617789),(1522,3579082725447983947802),(1523,846779546028187787),(1524,1058449279075721355),(1525,8892357587952868163744),(1526,8966176086144348250251),(1527,136903292166328),(1528,1094477526137757862),(1529,1121529913046376658),(1530,136905506963669),(1531,175934276075552),(1532,1026942225773822109),(1533,1085492868750647441),(1534,34156139261164601313984526),(1535,37782916796570231252451357),(1536,1139544862318362829),(1537,175934275977248),(1538,136904500256972),(1539,1121530463741477031),(1540,1441220604195176480),(1541,123615100291544634567647238),(1542,1441220604195110944),(1543,76473745650139080577949864),(1544,1139539913106481325),(1545,1135044011537080521),(1546,824247253099315344),(1547,14020966716625668972576),(1548,100953275877079429279244362),(1549,1121529912375042229),(1550,134706416558269),(1551,136904298832075),(1552,11621863147636018077725),(1553,846779545021571226),(1554,14315123789751940145186),(1555,4611951757196500664346),(1556,1139531665762648237),(1557,122407096840658888262115334),(1558,1558361475654434842),(1559,1026944424931295389),(1560,8412728726288929980573),(1561,1441184319908610073),(1562,14905419600110645796898),(1563,8966176069101918019757),(1564,102816485294234),(1565,1139540462862295197),(1566,5111617873819429409602721307607087),(1567,1094498968963309715),(1568,282280555164959807612756787240),(1569,1013412731167154318),(1570,1589821252104241226),(1571,29319845736440270149992480),(1572,6899902026121131114550),(1573,1094478076094660755),(1574,139102986313901),(1575,128105319817350),(1576,601707171482019217629267410998),(1577,1121529913046163637),(1578,103366643761299),(1579,10551947455322220896270),(1580,936862535503716487),(1581,8265082710607321956496),(1582,1135011021960085660),(1583,1135011021960126620),(1584,842273747042099354),(1585,1008893737504424032),(1586,12013617286),(1587,8966135548799832473746),(1588,133605831172274),(1589,133605831172277),(1590,3367548648892260790728930442054176270729756678),(1591,8966135553747634798738),(1592,119857438867546),(1593,981868288160776225),(1594,1441184319573041169),(1595,1135039063399309484),(1596,100615985381400),(1597,9335174031210683580598),(1598,11031603344631304355874),(1600,9187577545776375971992),(1601,32340979549720044529565710),(1603,11806479189566281744401),(1604,1008906378531954727),(1605,68917073748281311054004381),(1606,68917073730262514229903520),(1607,711647911263723535),(1608,927828394320977935),(1609,13825917006),(1610,15033876576),(1611,279805884750195533073965260814),(1612,16107618416),(1613,134156727894233),(1614,1876150),(1615,134156727894235),(1616,1914091971288039472),(1617,7600896314770914394139),(1618,8855274911783164182555),(1619,12987070831177165439005),(1620,1661890388665163808),(1621,623989789920938291659305222299),(1622,12215107614),(1623,1657386792527921199),(1624,16912924796),(1625,4169216388078162403342),(1626,837768498281513018),(1627,986391134678106271),(1628,846779545692659851),(1629,133055739748507),(1630,810742502202261534),(1631,1134992874514653275),(1632,134156727500975),(1633,13023838208638473871374),(1634,12322906976431257542726),(1635,12322906976431257542670),(1636,986391685037899935),(1637,623996742166607659126263726214),(1638,9335151511563211866284),(1639,1974499),(1640,76170628652458287555674268),(1641,1139547611231781052),(1642,2957607),(1643,1135028616763613340),(1644,9298172442926029996188),(1645,8633787863964255625246),(1646,7969939295830436675730),(1647,6494042137350181625991),(1648,9335115476167445512380),(1649,128657693171867),(1650,990912328102027403),(1651,279805581670185881383974608910),(1652,1441214007192444960),(1653,9187564045973885362352),(1654,10604142622),(1655,8892393620597372297385),(1656,8892357587952868196564),(1657,16241639454),(1658,100066162171934),(1659,8043492043707663343646),(1660,12765628834750780792858),(1661,11585037196439035723823),(1662,990912328639144093),(1663,73148055839995284340457672),(1664,76171477315285562806427817),(1665,1445705512124678175),(1666,837753100084658209),(1667,9298140884736309698590),(1668,794833976715789493584905240608),(1669,128106997809320),(1670,5829855740962542395422),(1671,134704335896755),(1672,1080981022584717456),(1673,9298212923638247186507),(1674,1103483076057931942),(1675,12282052638),(1676,133606367969458),(1677,123709823844433),(1678,10604191774),(1679,9298276039463032750258),(1680,846779546028163206),(1681,9298167934925336166493),(1682,1026944424058912928),(1683,7600878300365559554063),(1684,12987016787981637378080),(1685,4612208486565456117789),(1686,18112759891526742782501747786997104674),(1687,1121530462734844057),(1688,37782916841612276182507549),(1689,981899631557959818),(1690,309519165923789313519502458912),(1691,133605830836307),(1692,1121523863249158325),(1693,8265069165717538734161),(1694,12765628834200420999194),(1695,13355924648408021327914),(1696,1562817797959680060),(1697,128103306305670),(1698,12617998483),(1699,76171477315281164759933111),(1700,1139543211641249949),(1701,12322861933837510909966),(1702,9335169527061702738093),(1703,1026944424931434653),(1704,465521978879489530049099808910),(1705,124806650757288),(1706,8412557571359201657000),(1707,1135041812513841332),(1708,65893947393870761792094364),(1709,5111783788315420822728589188989128),(1710,606664069463191116814537130130),(1711,133605361385607),(1712,990912328102273181),(1713,1058466323049701515),(1714,68915671624569631903293594),(1715,1094478076094898346),(1716,1094477526137757831),(1717,927828391167115297),(1719,136903225057464),(1720,100615917387800),(1721,1121521114201645228),(1722,76472970648196653763477643),(1723,133605361016971),(1724,75264635254996223537774744),(1725,133606300934298),(1726,2213861516815712436238),(1727,846779546028318867),(1728,1026919682631098536),(1729,927840490828922958),(1730,927841584031326247),(1731,981870484633411611),(1732,86446239585456102966550542),(1733,38884340828257813667862648739894386702),(1734,1139547611231748280),(1735,8265123242997524987979),(1736,32342160285471893740584991),(1737,1982646),(1738,8633913996085943459883),(1739,1008905284121591904),(1740,711654509138894875),(1741,6862891406993494630427),(1742,1008885483583037465),(1743,225322920576877649162462814222),(1744,98967590600806),(1746,133606300934345),(1747,133605361328329),(1748,87421711687819),(1749,34155733486838173420224543),(1750,12322780866295170981919),(1751,1441184869798633497),(1752,1621361843598065703),(1753,8265069139324829949967),(1754,2914801762269296590879),(1755,30789479948305),(1756,16711983320),(1757,1080965627274182828),(1758,594274089419844137426158207116),(1759,86871619977249),(1760,1099011913835569335),(1761,124806113878154),(1762,27808651491857247890653210),(1763,264946673646399610962649014289),(1764,106390084321065885076029457),(1765,37783211944481459865616416),(1766,123315045737123898500644930),(1767,111234162421339913628229664),(1768,932347937874485393),(1769,1026944420635943057),(1770,8412728726285708402833),(1771,32988503203857),(1772,1657386792259280913),(1773,37782510941179011878092831),(1774,34458075581672228735066130),(1775,86744375574962615928217629),(1776,9335174029561348661427),(1777,1445740694684819470),(1778,1292566082095407129),(1779,8412728728488490205391),(1780,11584825526706189361181),(1781,5132066197918555916760076021604497),(1782,9187564041576979857568),(1783,1139547611231649980),(1784,10588701346726209126426),(1785,75264044999739703767072925),(1786,9187505493131415257245),(1787,122406174417886809864421391),(1788,950361788171845811),(1789,1292559484488859662),(1790,8458542304514273450104985848602655),(1791,104576031414278396255363103),(1792,3357577669831595130911),(1793,139104060121269),(1794,76473745663674069051441309),(1795,76473745650166568704188588),(1796,86441553765684210439553055),(1797,9187505493131348123793),(1798,1032515441575152628214060523546),(1799,282280555164973319511150526504),(1800,13577312604388663779376),(1801,9187505493132220924064),(1802,235847391895566),(1803,4169319978017424146463),(1804,11142306355109513519118),(1805,75264524628598619060306077),(1806,68915671624569631903293579),(1807,710651031360953757292124667930),(1808,2031858),(1809,1771099121151472033809),(1810,8006323827735362142240),(1811,238046415151118),(1812,66497856896835771717288075),(1813,14020088509750865256508),(1814,2213825487467930968081),(1815,927827293534535741),(1816,1878135743177261116),(1817,1121515067961442473),(1818,626472924366137524621655081129),(1819,1441253593972998173),(1820,34156102417216046910119953),(1821,65892213012568781613170719),(1822,1002758937318736161087940681743),(1823,9298262516566905512115),(1824,9187568541327712297144),(1825,9187528012779088347305),(1826,1288072927291637791),(1827,1139547609419391129),(1828,564566551012904980684949651611),(1829,76473450448206100000374941),(1830,1445717610041507888),(1831,8892357563211104788625),(1832,15369650290),(1833,2914855805465093472273),(1834,1139543211641364653),(1835,1292595222710714416),(1836,828762946549137542),(1837,80273610948723),(1838,133050705985670),(1839,15033327712),(1840,16242180192),(1841,34156139337732942140399648),(1842,34156139369260889183739936),(1843,34155991763780352463986720),(1844,1139531116342124698),(1845,1135039057962598461),(1846,8043492070650799079567),(1847,34155733486838174024327200),(1848,12214992912),(1849,136354073067610),(1850,564566551271195428713596698780),(1851,136351656935452),(1852,1585388571379499040),(1853,309517351944682983435171766286),(1854,1292601816290426909),(1855,8043708243427744768027),(1856,126039482375448200147853343),(1857,12482723895),(1858,12215091228),(1859,16644292638),(1860,66497856833787026402918545),(1861,8080601748622762098766),(1862,8707655931444491026493),(1863,6863008500583537827867),(1864,1139547609419653304),(1865,86868264493089),(1866,66196547657538609962229900),(1867,32342123247850964247633937),(1868,9150639005139001606187),(1869,23878388113937700028153887),(1870,23878314295435657035898894),(1871,14631223386),(1872,13825417294),(1873,4612231007314721079328),(1874,86869539561505),(1875,166029410197518),(1876,9335174031210683146397),(1877,62870046285209169762017416),(1878,623997043402050974995499638963),(1879,1134963187700703323),(1880,8855491110951476633678),(1881,1080962878159519856),(1882,927827291655487521),(1883,9335174031211018780839),(1884,71637008782007447731953696),(1885,76472970657206052846985384),(1886,436899197539835933),(1887,104576031436796394391986205),(1888,1562817797959811164),(1889,1026919682966642856),(1890,32342344752912628957028366),(1891,32342344752912630030786589),(1892,100616790859914),(1893,5801308950768048777652101878333487),(1894,1094498966950027442),(1895,7600896314764337471503),(1896,15704416362),(1897,1288082823701585949),(1898,136351925583930),(1899,1080947480969617441),(1900,86871619936289),(1901,10200997912),(1902,12215058456),(1903,981883686357368922),(1904,16107069552),(1905,9298086840441269624910),(1906,5801393130689613225708247631265823),(1907,46528334626506628647488815721619783686),(1908,940910601039015841510602686524),(1909,264946977058585738679398121486),(1910,626472924476817994559859818664),(1911,708163969013848120570935509023),(1912,9298276039463033053394),(1913,66800715464475091397607563),(1914,9298140900131283918875),(1915,86446239720610822038487071),(1916,15235211402),(1917,8929151952371149709393),(1918,9298212957725321977899),(1919,16242311280),(1920,16242032718),(1921,16242262122),(1922,16912449651),(1924,708167596529302829295919693855),(1925,1139547611231699128),(1926,12322897975829072568334),(1928,12322888955985366671374),(1929,111527207249060129654824974),(1930,10552519480646496944159),(1931,1876089),(1932,544759813611972031365770264710),(1933,940906973449409311594649436220),(1934,8560262142083443261511),(1935,1053939631262097546),(1936,8634085101539662078048),(1938,67705712670180088998838368),(1939,73148720008353628869181578),(1940,9297861642867312123931),(1941,6752224488539927879713),(1942,8855148809893817745441),(1943,1288061931101593625),(1944,842273747645841542),(1945,10552249264671740616736),(1946,16912449657),(1947,1080943082251624495),(1949,133605428519114),(1950,118761081864275),(1951,1950194988696731674),(1952,74959230424134048345751578),(1953,1117015863091732569),(1954,36574175444400738629181472),(1955,5132051337498636936644635561001099),(1956,7637861884154690543758),(1957,76472970792325035039269003),(1958,6936818045460759527558),(1959,842258351797813276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565408,get4 s2565408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c3b981b71c41 0x16440b4815f108a 0x3cc09980ab02a2 0x54406c876482a3) (w 0x1d92079c0f30156 0x1f7442281091b52 0x73c0eb81c31046 0x662055c0ab01e6)) (q (w 0x44c74340f389a2 0x19a44ad8e3a82a3 0x2c541b9839b020e 0x5442b68e2105ea) (w 0x544086897c82a3 0x430588e282a3 0x18a419281131d0e 0x138e1c18678836f))) (q (q (w 0x6dc05545918a5a 0x1cc4cf8669124e 0x18347108151036f 0x2a3c3b841518156) (w 0x18240a845ff8ae2 0x37432141518156 0x5444d7465785ee 0x1dce5928f4c82a3)) (q (w 0x147a4a6cb151995 0x256e0a88e21094e 0xdcc25687a31b81 0x24ba256c2f5129a) (w 0x138e4cf866909c6 0x38844ad8527095a 0x35dc5f0495b82a2 0x259617a8ab50c12)))) (q (q (q (w 0x2ac4b286690d05 0x18340a88e2112b6 0xe41fe41518156 0x12b453b40398b72) (w 0xb6c12343fd929a 0xf242dc80390c4e 0x2c647434039888a 0x136401c845d1e86)) (q (w 0x1a84724810709aa 0x1e8c68f8f470732 0x59c0ae8d6715f6 0x25f402c804b00ae) (w 0x2c3443480e10b36 0x2ac2b682f515ba 0xc5c71081510266 0x38840db89ae8073))) (q (q (w 0x3abc47a40398072 0xe20dbc66909c6 0x190a01cc0ab0c1a 0x3d02070c0df01c2) (w 0x146c29381071e86 0x31a408981ff00b2 0x384099856d094e 0x54471083170072)) (q (w 0x1eea01cc0ab0c12 0x2abc0a8c1d703aa 0x42435981af01fe 0x91e01c8ea5033a) (w 0x3a94795810912f9 0x2db201cc039048e 0x14942a88419062e 0x70c41d42478a3e))))) (q (q (q (q (w 0xff64b283fc85b7 0xe6c4758ec71045 0xbd449a83730c16 0x11163b2894d1642) (w 0xa2415c83051881 0x26a41b28b4b0a26 0x247c49a8e990806 0x224c04388c50292)) (q (w 0x27e451987050c12 0x23ac70486df0dc6 0x23f422288c50c16 0x21140e180ab064a) (w 0x18a401c88930226 0x4e455542899c42 0x91c4cd88230b4e 0x3a644758ac7010e))) (q (q (w 0xffc20c8415062e 0x24b444984a7150e 0x388414483fd118a 0x44c42281c30156) (w 0x2aa123c0390eca 0x43412382898c1a 0xc161718cfa848f 0xde21fecd471ad1)) (q (w 0x195437b444584ea 0x139c26a8b6c895b 0x19445a845b989de 0x1a0e1a387968cab) (w 0x146a359c4ef1b71 0x13b459e46f78822 0x224e60984928f2f 0x14824adc3330d25)))) (q (q (q (w 0x1c024b2c41102de 0x107a4bec999057e 0x97435846f78dee 0x11cc59c81768d63) (w 0x220c1e4447388f6 0x261e2538a451526 0x281a4f3c51508b5 0x356c55349eb87a6)) (q (w 0x4b44c28cd694cb 0x11a45d34a7783ca 0x226c45387c5112e 0x1eea547c8a9115e) (w 0x7443de4aaf8396 0x2abc3f04afb838e 0x1f640e887fe955f 0x1e061658780962b))) (q (q (w 0x2a0a28ac5150af5 0x191452a4b1f871e 0x2c96349868b0672 0x1a3c5678aa50c7d) (w 0x8641ac8a489667 0x37644544b39843e 0x136a5f0c89b0f8a 0x2c7c46349e793ce)) (q (w 0x310640788bf1182 0x1d0a63fc4a316dd 0x15f2642c16302ce 0x2a4c5024ccb985e) (w 0x36e42668b509ab7 0xfa426d4d6d89de 0x38ee1c787809b47 0x3d2724c9190791)))))) (q (q (q (q (q (w 0x59c55e40d781ae 0x3c1e13c81fc9d5f 0x2aba0cdc6390335 0x71c4074aaf95f6) (w 0x33e447f4f0f8fda 0x23fa791c93711da 0x10cc20d4f299e52 0x3a0e74188969e57)) (q (w 0x143c78dcf1b11ed 0x3ce650a8a331e46 0x164c3a882430dd5 0x127c6068c170502) (w 0x1bae1d6869b096a 0x255447b8e0911c9 0xebc613872504c6 0x34c62ed8d308ea3))) (q (q (w 0x20cc41f88071082 0x3343754f41906a 0x6fc0da87bc8dd7 0x1fc469887f29e87) (w 0x3d040d88f2d0ffa 0x34c633589348363 0x23aa796c1490a1d 0x1d6c7964ea19d42)) (q (w 0x1e9c67c475b92c6 0x1f4c0a4840300f6 0x23cc470883b122a 0x1e9e22e8aad091a) (w 0x30323a2c7451511 0x100c286876112d6 0x1f5c23389dc9e9b 0x229a7a6cf4d120e)))) (q (q (q (w 0x98c1954d319a62 0x20da195c8e51136 0x25864b087f51b3a 0x36764538671124d) (w 0x241a6b5cd6b11b9 0x34ec3c04f518386 0x242448387cf0706 0x3d4e0eb87d68f03)) (q (w 0xe0c5b589ff1505 0x23bc4838d8f106e 0x70c41a4f559212 0x3d667a8883e9eaf) (w 0x37127adc671113d 0x1f827aec4031b32 0x6c47a08f5f8376 0x4fc1c38dc48363))) (q (q (w 0x3d8e0ea8edc9ec3 0xd0c4a184f71009 0xd7c2e485ed068a 0x27cc3dc83b11e46) (w 0x1d9c1bf837d12d6 0x13742b889ef0ee2 0x2c222f6c877126e 0x21ac48b84b50bc2)) (q (w 0x2a0c715869d0486 0x2c8c1c18c171812 0x1dc44b584030a1a 0x1da450a876713e6) (w 0xe0c78d44b58ae2 0x2c265e287b48bc3 0x2c8e47c85e108ca 0x20fa5e2c5910969))))) (q (q (q (q (w 0x1dc43738bc512c6 0x2c245414bc58ae2 0xe0c0e1884108ca 0x15b45918bc51eb2) (w 0x23e46ff88409613 0x37fe0888c64978b 0x203c62089ff16c1 0xb1a78dc8c7117e)) (q (w 0x30cc07387a90ce2 0x25ac36d86c118ea 0x1f2c24b888f0ec2 0x7845a388e30fe2) (w 0x31fc66881af03be 0x149c66b88131d42 0xe0c46d88df0c52 0x7744f242c791da))) (q (q (w 0x23841638c75985e 0x3d8472987bc858f 0x1ef61c1840304c6 0x1ef44c7c98f1269) (w 0x1cc66881af03c2 0x149c667860d1012 0x78472987cc9eb3 0x1cc6688263035e)) (q (w 0x23dc667860d1012 0x1ca7acc3831eb2 0x1d646434f618c1a 0x1ef440e87d7111e) (w 0x98c1c18e528f7b 0x1ef47b2c8f70f9a 0x6bc0f08b47092e 0x149c7ac8c7f19a2)))) (q (q (q (w 0x335c3068073058e 0x100c51e8dc48f7b 0x24dc47f8f291dfa 0x1cc16385270f7a) (w 0x244a3dec35d0c1a 0x2be403e8c830b4a 0x125c1c187d305c6 0x36e42468d1f04c6)) (q (w 0x23cc48a8925148a 0x31d42c0821f0b2a 0xb1c29387bd03ba 0xb1e304860d00e6) (w 0x295439286451715 0x1fc23dec3871812 0x23ac19e8347020e 0x191479e8bbe867b))) (q (q (w 0x1ef419c833d0d1e 0x20cc4098e7f036a 0x3d7219ec8ed11b6 0xb8c70f47d384c6) (w 0x21c0da8d8b1c12 0x36643e9883f103a 0x335c19e8f610706 0x3d8240ec2c70a4e)) (q (w 0x27ec6c447d38fa6 0x3d846c38087149e 0x20d447b8815036a 0xb1c66b833d103a) (w 0x28f43e9481d8a4e 0x207447f8527126e 0x335c1638527067a 0x2ae4613433d8c12))))))) (q (q (q (q (q (q (w 0x20cc472814904c6 0x1f4e03988ed11b6 0x371472981490f7d 0x207613184030706) (w 0x5241c182bd0ea1 0x3d9440e883f0fae 0x1f7c15e8d9e8ea3 0x1d4447f88471dfa)) (q (w 0x6bc0f38c910fa6 0x1e9c306858100e6 0x1d462aa835d0a4e 0x22723d3c9591b5d) (w 0x28345c447d38ce2 0xb1c3048750903b 0xaf410542c7867a 0x76c3f887cb1586))) (q (q (w 0xe0c46488df03b2 0x82e2c8820a83b3 0x36a4060802910ad 0x158421c84411572) (w 0x42c2b28ccf1012 0xefc2b0433d856a 0xcf41054591877a 0x185c314852703b2)) (q (w 0x237c16388dd0aca 0x183403988db1192 0x44c19e832a83b3 0x183403981d9035e) (w 0xaf473841d9858e 0x98c729432b9e9a 0x125c19588f70f9a 0x149c0ed8b470226)))) (q (q (q (w 0x76416385910aca 0xcf61c1860d00e6 0x33ec2e58b7d0a19 0x27cc38b840304c6) (w 0x234410547518f72 0x1a6c2c98751120e 0x30343928727142a 0xcaa4acc3830c52)) (q (w 0x82195c0730226 0xad4313832b0202 0x1834039861712b2 0x1f346d48c708657) (w 0xcac47b82631ca6 0x125c21c843f0882 0x333c4048b470ac2 0x16442b28527067a))) (q (q (w 0x183403981d9058e 0x3d4c483432b8706 0x4045998952867b 0x1eb434d81130c8a) (w 0x3f43c84a0d8ea2 0xcf40ea8da90ffa 0x149c6678a0d120e 0x764163810b0aca)) (q (w 0xcac1c1860d00e6 0x7660808c7281fb 0xb1c19580fd11de 0x1f4661857281fb) (w 0x4440fe432b88ce 0x1fd40e887ce867b 0x182407e415182a2 0x28360898cb081fb))))) (q (q (q (q (w 0xa9c4d140fd81fa 0x3cb43b0875f0dce 0x1b043c6475f8292 0x1c943b08a459812) (w 0x19c415c82b70a1a 0x82c20182630ea2 0x20c4419883f107a 0x125c3af88371072)) (q (w 0x149c3068b4700e6 0x3f42c886170c52 0x26fa105c383058e 0x12ec3cf830d060e) (w 0x15cc2b8869b08c2 0x12ee1c187710f6e 0x19c425d896b1489 0x21c53082b9056e))) (q (q (w 0x108c306807304c6 0xc5c47a88090ac2 0x20d447b88db0cf2 0x82c47788cb11e2) (w 0x3f431485270706 0x38247b0420b858e 0x19e63b086e70977 0x3b623afc14919f2)) (q (w 0x26fe41b8cad020e 0x52420182631b89 0x183403989bf1ea2 0x82c6b585270706) (w 0x23ba4dfc2c701fa 0xb1c10589bf1eae 0x1c5c40e420b81fa 0x3b7a40ec7250e4e)))) (q (q (q (w 0x82a4dfc2d905ae 0x2cdc796420b8c12 0x19e47914a458292 0x211c47f81490386) (w 0x19e6293890f11da 0x19e2527c5b71699 0x82c07e82c70c12 0x82e1c18ee881fb)) (q (w 0xb1e1b187a10d35 0x27cc36087ad0706 0x3a1c0a48f2d0ec2 0x2db424b89530226) (w 0x19e629383171012 0x26423d0c3471811 0x12242c046798cf2 0x3022561c1dd1573))) (q (q (w 0x25ac0da8bbf0cf6 0x223c08987611a3a 0x2d1c4a9881b092e 0x19ee334852719ae) (w 0x1b9c0838dbf12c5 0x233c48886490f6e 0x34740a4881d10c6 0x244c617811307b6)) (q (w 0x19ec494852712a6 0x19ee1c180fd0cd2 0x211437381b51e29 0x125c44781130ec2) (w 0x335c4118b4712a6 0x258a447c67b0a4e 0x6ec38d8af98d7e 0x41c171880306c6)))))) (q (q (q (q (q (w 0x200a59bc1490c82 0x6fc0dd87dd1ba6 0x3cb43b086e712c6 0x24843228b37092e) (w 0x2d6259bc5270706 0xb8c24b86410c22 0x1b044f983630a1e 0x2cdc34d87b70f5a)) (q (w 0x5242aa83830a4e 0x223c4a98113108a 0x3a4a33cc6790cf6 0x19a448281b70226) (w 0x24a0dbc35d12a6 0x3a040e1867b8ed2 0x24ec4a98113108a 0x19e40db890d11d6))) (q (q (w 0xbea0dbc0fd0a4e 0x6dc4c842fb8956 0x7745858df4836f 0x6bc6fa467996a2) (w 0xce41f98c09111f 0x194c08084ce966f 0xd94375836296fb 0x1dc43b486c11e72)) (q (w 0x1bae04989cf0126 0x12cc22f84610e9d 0x1d3e36f89628967 0x2e264208e810386) (w 0x5240e1881d0dd5 0x18a44338931107e 0x2a3c19d8a548dd7 0x77c0f086451dba)))) (q (q (q (w 0x335c6688aa7035e 0x219e6dc835d0a4e 0x27cc28684031b39 0x1914547c69b0f5a) (w 0x319c24b88670cf2 0x3f429383171012 0x36e408581131926 0x3032433c35d036e)) (q (w 0x1edc039896b1502 0x1a6c0d781e10c22 0x2a9c32a864519a2 0x36e407e852719ae) (w 0x175a638c867036e 0x54c1ff8b7d009a 0x83c28683a30c0e 0x18dc1ac89f3042a))) (q (q (w 0x40408887ad092e 0x35bc1f4869b09b6 0x19e42c086450ca6 0x31c42ac8c2f03ba) (w 0x44c07e852710ce 0xd740db8db90216 0x350479648678706 0x2dbc55384970c8a)) (q (w 0x36e42938cd71e82 0x3cb41718d3698e3 0x52436089f306c6 0x82c41987b70f5a) (w 0x1b043d682c698e7 0x524163c76113e6 0x1eaa5e2c841178a 0x2fbc3218c8381b6))))) (q (q (q (q (w 0x2f165d08bc49987 0x20fc0a482c71e59 0x31cc6618497178a 0x149c18b8c71185e) (w 0x6dc6dc80fd06ba 0x19145df42c790ce 0x204c5b78aa7092e 0x1a2a5e2cdb919ae)) (q (w 0x2cde6dc868f166e 0x136c1f4888f12c5 0x1b9c4f98f2d092e 0x191434d87b70f5a) (w 0x20745e28c2f166e 0x3f429388330292 0x223e43381b71b72 0x36645b78b9b154d))) (q (q (w 0x2e6e6dc852719ae 0x79c4208dd90f7d 0x20746fa8a4b0292 0x2cdc2d583f30e56) (w 0x37d259bcdb90d16 0x2fbc1f4833913ae 0x16024ebcdb909b6 0xeac0d783391ade)) (q (w 0x184403982bf181a 0x275c24b8f2d1082 0x1edc3d6896b13e6 0x149c59b86450d36) (w 0x223c5cd8db9185e 0x219c0db80fd058e 0x176c7608cf8858f 0xb1e1c182c690cf)))) (q (q (q (w 0x6bc0ed8a7f1819 0x2df4149827a911f 0x175c308888f0c22 0x143409984031b3a) (w 0x1eb44b589f30a1e 0x191431b869b0f6e 0x2a9c24b835d0a4e 0xf1408581b701fa)) (q (w 0x15842198441087e 0x44c6498b47098a 0xe0c16385650b22 0x35ac740874e84f7) (w 0x3a4a447c8dd1066 0x24c66285c50b46 0x1eb41708a2f0f72 0x2e2454185db08ca))) (q (q (w 0xb867aa86eb0806 0x2e4c15f85a10c3d 0x184412e846500e6 0x175c41e8841106e) (w 0x149c24b86371e5a 0x1c244f98a4b168e 0x1eb43d9843f0866 0x133434d85610f6e)) (q (w 0x223c17085910c8a 0x3f40db82c704f6 0x36e4553427b8a4e 0x16440db827b05c3) (w 0x33e213dc0fd058e 0x9ea163ca8313fe 0x27e46fe427b8706 0x18fa447c6df0dd7)))))))) (q (q (q (q (q (q (q (w 0x1d842c286c1047a 0x5242018cf90f0a 0x1e1666d8840847b 0x1a4c44e8b65066d) (w 0x6bc52a83390ce2 0x2dbc3228cd11a1e 0x149c66b82e10caa 0xe0c07e88f306ba)) (q (w 0x275e0db827b11ea 0x278e392859f13c5 0xb2c2348c0d16ae 0x79c41a87cd00f6) (w 0xeaa4ffc1af03ba 0xce41658645173a 0xfcc6b787cd0d16 0x30bc4ff85810906))) (q (q (w 0x6dc29389d70aaa 0x3f447c88db11e6 0x6de13d88f50706 0xafc4ebc61100e5) (w 0x285460685e113ff 0x15cc3b8876912d6 0x7647ab4a7f91f2 0x23bc232852714fe)) (q (w 0x9ec47c88db036e 0x6ec3ad41b781fa 0x41c0898805108e 0x70c5598b6a83b3) (w 0x19c40ec88ae84f7 0x149c66b8b47092e 0x7660db892f11fe 0x29fe49786691285)))) (q (q (q (w 0x28e2553c1b71419 0x6bc0f387df0596 0xb2c0df8a389567 0x2acc2c084830fbe) (w 0x7642aa8aa7108e 0x24f447f88ed124a 0x7660db892f01fa 0x125c5068b49108d)) (q (w 0x16444878b4708ca 0x23b447f852703b2 0x3f607e81b7127a 0x6de07e84ef1d41) (w 0x76630483170b71 0xd1c0e3813f0f79 0x16e649d87ff103e 0x13bc3dec11312a5))) (q (q (w 0x24d43d087fc941b 0x6d47af41b18362 0x1e844ff8c0c8f43 0xb1c40e8e870362) (w 0x16e41c18a0d1b32 0x264427784f103b2 0x3f42778527036e 0x6de78b89208363)) (q (w 0x3f427781b11a9e 0x7663d68e2a8363 0x2cb22dccb091ea9 0x24344228e810386) (w 0x82c0ea8bb6941b 0x2422105c8dd0fe2 0x7544ee4aa79e42 0x2c2659188ee9567))))) (q (q (q (q (w 0xb1c0ed80951589 0x2564848781120e 0x20cc6b58e811659 0x13240808506858f) (w 0x3a941ae84e28f03 0x149c3c08a0d1312 0x3f42c8899109ba 0x1b0418244e38362)) (q (w 0x19143b880730c7e 0xc165e985710c1a 0x82c3c0c38303aa 0x82e46e87f111ca) (w 0xb8c28689f719f5 0x191431e863f092e 0x100c3a887ad0d36 0x3d8a4fbc9070706))) (q (q (w 0x1d9c2b88a0d8226 0x76c01047518ea2 0xad415e86270fae 0x1d443fe81d512b2) (w 0xc5c4fb86170706 0xc5c105860d00e6 0xe0c04a807283b7 0x44c6ce409593ee)) (q (w 0x149c5068675096a 0x25427b84dd0c52 0x10fc21c856503b6 0x82c26485610882) (w 0x6c427184f7062e 0x25629380fd09ba 0x23bc47b87811611 0x149c10580950fe6)))) (q (q (q (w 0x138c27b81b109ba 0x236a04ac31701fa 0x3d820edc8dd058e 0x2f0c41f420b93ee) (w 0x1cc31e8e09092e 0x27cc313860d0d0a 0x1dc43b382b50dce 0x82c76c85710932)) (q (w 0x82e29384dd03b6 0x23dc7ab83830609 0x76c2dc820b11de 0x18a42938317012a) (w 0x158421f843909ba 0x138c27b81b10992 0x44c44f409581fa 0x1e320edc9050ce2))) (q (q (w 0x17a2105c361064e 0xa3410581f513fe 0x302460b869d0486 0x164c4b586c1142a) (w 0x27bc5e987710ed2 0x82e1c185bf0ae2 0x13dc26e8527141a 0x254211862903b6)) (q (w 0x13240d8856109c6 0x27fc48441db81fa 0x6ec40e8c0d0c12 0x20dc3fa83830292) (w 0xa3627b852711de 0x149c26e84230415 0xb1e70489d68417 0x76c1468ed90415)))))) (q (q (q (q (q (w 0x18a427184f7012a 0x3f426481b10ac2 0x236c23288f8812b 0x76e2018af08363) (w 0x25407e84ef14fd 0x70c5838b6a8417 0xc1604a8a7e851b 0xad431e86850c4d)) (q (w 0x125c30b85ed062e 0x23b449b84030a1a 0x15c43b389f311fe 0x137427b880503aa) (w 0x12dc24f44998a4e 0x22bc3aa833b0246 0x252c00f81130d72 0x211c24c893d15de))) (q (q (w 0x5340a4814b0a1a 0x18a449b8f230806 0x23fc47688d910ee 0x27cc51787710da6) (w 0x20140ea85710ece 0x7e29384dd09ee 0x23fc08982c7108d 0x7542b887710dce)) (q (w 0x20144768671115e 0x24bc26e852709ee 0x108c21f8305003e 0x254448784c90ac2) (w 0x25410580fd124a 0xe043348822803f 0x1d6c4194095947e 0xe0467440fd91b6)))) (q (q (q (w 0x263c6c889908297 0x16320a6cea11d0e 0x5360a681af1572 0x82e24481e90b01) (w 0x534163c10712a5 0x282450385270f7a 0x53600f835d0ab6 0x39cc73b86cf1a61)) (q (w 0x73c73b430593e6 0xe046e244999456 0x363c131849f827e 0x3d1225ac907102e) (w 0x6d441b44b78cfa 0x190a271cbc1102e 0x263a2dccc6701b6 0x149c7508e871b22))) (q (q (w 0x3a1c0e189688bd3 0x1ef40a685e90bdb 0x70c743414d9322 0x39c2008ddc8bd3) (w 0x1b64287851102fe 0xeb4392872713e6 0x206c51f87fb068e 0x14461ae86691222)) (q (w 0x1b640bf80e71bb9 0x3c5456f86df0802 0x200c41183810eb6 0x39e3148511123e) (w 0x39a04ac35d0129 0x125c5a3810707b6 0x254c7438ea10eb6 0x39e29387bd1b32))))) (q (q (q (q (w 0x39c200c55b12d1 0x2d02073c991003e 0x18240554511877a 0x39c0a68953022a) (w 0x25a45048a0681cf 0xb1c2c6414d86ba 0x14442c084830f7a 0x7c0a683bf0782)) (q (w 0x7c20080e7035e 0x5343de85e8829b 0xcc459940e781ce 0xc5c3e18a770c7e) (w 0x36e44c28a0707e6 0x1eaa0a6c64f0d16 0xc5c177863f0956 0x193c345898506ba))) (q (q (w 0x380a163c01f01ce 0x44c63d83590b9a 0x1d841c08b988b1b 0x36643ad850f100e) (w 0xe045d68b008b9b 0x16342e68815106a 0xfcc3e18a77035e 0x1a2c6dc8527140e)) (q (w 0x261419c864f159e 0x144430482e08b9b 0x173624b864f0b9a 0x17a64848d3b0e5d) (w 0x20da33ec1010b19 0x275a367c8ef0eb6 0x3f442087519cde 0x23e207ec3390eb6)))) (q (q (q (w 0x1b3c07e88db0ea2 0xd4c7ad40fd8672 0x241441b81bb0fea 0x31ec7548d528d9f) (w 0x1b3c76c835506a6 0x2f1c2da867d01fa 0xbbc24b85cd0ab6 0x36e44c28527058e)) (q (w 0x39c327868b159e 0x13b450340e7803e 0x15c4182876681fb 0xb1e08384991422) (w 0x141c26e8527096a 0x183403984c90a22 0x7c0738a0901fa 0xc16304899106ba))) (q (q (w 0x20ca24cc01f0802 0x382474344b58bfe 0x15c43b886e7096a 0x137429384f51db2) (w 0x254c08980730abe 0x8f441d44b58c1a 0x12d42cd88e1122a 0x183403989530226)) (q (w 0x39c00f85270932 0x8f63048991060a 0x25a407eca0901f9 0xb1c1ae801f01ce) (w 0x144428384dd0a4e 0xd7400f80fd0992 0x19fc41142c781ce 0xafc4ef83ab0c3e))))))) (q (q (q (q (q (q (w 0x25ac525861100e6 0x11942b787710ed6 0x25a44a78ea1012a 0x8f426e8527058e) (w 0x39c1ae801f01fa 0x2aa163c01f0802 0xb1c4a98305822a 0x299c1d8423d847a)) (q (w 0x100618b8a2c858f 0x193c24cc3171935 0x12d6073823d003e 0x15bc75a84651dad) (w 0x4fc5c545078ae2 0x1cc0898eca8b9b 0x2274373835d0c1a 0x1dc44b58bcb0676))) (q (q (w 0x137440a81c90ae2 0x29741bd88ef0a4e 0x13bc00f864f0992 0x39c11e84f70fe6) (w 0xf342d783e68bff 0x2d9c08d873b08c6 0x182448483af075a 0x1b5c0bf80ed01de)) (q (w 0x4fc0e38b8b0e4a 0x23743fa8817120a 0x137448088cd10ba 0xdec27b864f09de) (w 0xafc0ea89ee8237 0x17343f0881f027f 0x141c3b3861100e6 0x193c26e811b0c12)))) (q (q (q (w 0x23e208dc37b09ee 0x13742ff89ef13fe 0x1fcc40a81c906f6 0x108c08d88ef09ee) (w 0x193c2648a5d0ac6 0x13bc293801f096a 0x1ca08dc0e7047a 0x3924308837b027e)) (q (w 0x182448187f91442 0x12d408d855f178e 0x8f427784f709e6 0x7c07384dd0992) (w 0xbd45ac401f8a4e 0x46e4a980e7961a 0x4fe4cf83170c1a 0x13145a341c9803e))) (q (q (w 0x4fa0e4ccd70392 0x4fe00f81c90992 0x1ee45b6858503b5 0x31045d087ad092e) (w 0x231c40788c1071e 0x3b920e4c8b3117e 0x209449b88471bbe 0x3abc3dd423d91da)) (q (w 0xf9e0e381cb0fce 0x1d4c7a78abd15f5 0xf9e0ce83e70fc2 0x118e3f181c7100d) (w 0xf9e085811107cd 0x39a231c7a108c5 0x72418b89530562 0x4fe293801f027e))))) (q (q (q (q (w 0x25720e4ce2f11d9 0x335c09f84b5898a 0x7c4cf413f8aca 0x143c79f87608a0f) (w 0x39c2ea8ab50266 0x184429387bd12a6 0x15dc5a38497035e 0x159409f84b50a0e)) (q (w 0x159425a8cd119ae 0x1354320458599ae 0x254c17a8b590b9b 0x12d428386110b0a) (w 0x4fe66b8565027e 0x26422c2c1b51049 0x38dc347413f827e 0x25ac3d6869b0c8a))) (q (q (w 0xe3c286876113e6 0x22fc463880f0806 0x2a422ffc8b51166 0x2ccc31c867d834a) (w 0xc5c62984ef03be 0x1d843738e448cff 0x367420186cf8a1a 0x6bc33f8cad1926)) (q (w 0x125c2778c7f19a2 0x3a7c306848116de 0x1a6c1c78f4e8cff 0x1b9c3d6823d033e) (w 0x4cc287876113e6 0x1d466a18626847b 0x14411e89bf15a2 0x4540d281eb02e6)))) (q (q (q (w 0x2c340838a910c8a 0x15a421f867f05ea 0x17fc306848118a6 0xc5c5b784970956) (w 0x33440d78db9155a 0x149c00f84ef18fe 0x69666b8565027e 0x8f64598f1b105d)) (q (w 0x1f1c2ffc4691c75 0x22fc463880f1182 0x38c4393467f9166 0x1d564f68ce88ea7) (w 0x1a5c64c85db1b39 0x78433e867e8f03 0x16f44ad82388cfb 0xe9414c82150566))) (q (q (w 0x5cc028805706e2 0x19f411e8a91001a 0x18e4329861509de 0x2dbc25584ef05c2) (w 0x7840cf8834847b 0x2a4409985ff0f9a 0x23e458f87b70dce 0x23fc45a881511ee)) (q (w 0x194c31c823d11b6 0x149c0d782e116de 0x4fc2778cd7003e 0x195211ec1a50aca) (w 0x33422ffc4ef1b72 0x335c0d285ff047a 0x6962b2813f09de 0x89c3e2423d8c12)))))) (q (q (q (q (q (w 0x394c4c585ff8faa 0x2a046498e85071e 0x285c03e87008cfb 0x22bc40287df044e) (w 0x19f4476892f127a 0x77c0f08a810226 0x335c2b28481035e 0x21045ce8ce88cfb)) (q (w 0x2a4233fcbbf071e 0x231a380c27902e6 0x1c0445a880f0cfe 0x6bc00f85270cfa) (w 0x335c2b2848104ba 0x18e431b85d70c22 0x8f417086450ca6 0x221c2b48cd1087e))) (q (q (w 0x2dbc25a84970956 0x4fc2778db9034a 0x17209fccd70aca 0x36c66e41a58136) (w 0x12065f389d2847b 0x53a25acc171849 0x143467c804300ee 0x1d9c51789f30896)) (q (w 0x1efc20184670ae6 0x10e41f8831104e 0x15c203bc9ad15d5 0x1d9c286844b0966) (w 0x1b8c4aa8a330e92 0x5640fe414f8dbe 0x12ce6b38b7700ae 0x7c306811b133d)))) (q (q (q (w 0x36da33ec3171012 0x1a4c3e3867f8672 0x31d42da81e7105e 0x13bc6178aad1bea) (w 0x44c44b47019176 0x39123d0c8bd0ce2 0x70c7758143029e 0x22dc3d0882f1d9e)) (q (w 0x22e403984030e02 0x18a429388b3117e 0xc5c404813f003e 0xdca0a7c60d0cfa) (w 0x7945bb8c4b1aba 0x2794655868b031e 0x30bc5568c750b6a 0x15662ac84ef1b72))) (q (q (w 0x19141b9837b1c55 0x32c45a38b330c72 0x311c4f984dd0f5a 0x32546ce84030a1a) (w 0xcec3e24701862e 0x25ac20183b10656 0x15c43b88d9d1dba 0x189c15a8e4f192a)) (q (w 0x190c31e84dd0d0a 0x314c3808497168e 0x149c0398c93062e 0x10e41e285910c1a) (w 0x20242ac8561087e 0x4fc0aa8101062e 0x542380c67d029e 0x2e0c1bc8c651b52))))) (q (q (q (q (w 0x6b461183970222 0x4040898701035e 0x53c2ac860d02aa 0x4fc18b88090cfa) (w 0x1b3e3678cac8e03 0x1b9c64889b90085 0x3b7431387711c9e 0x137427b86850ae2)) (q (w 0x125c5a386430c7a 0xc5c6ce84030d9e 0x149c0398c93192a 0x16446298179003e) (w 0x158421f8439078a 0x4fc33e814f0ab2 0x183438083171012 0x32540e18cac8087))) (q (q (w 0x19f40a785590086 0x1c0418b8809027e 0xe5c0098aea8087 0x293c08a84b30312) (w 0x10c17a8add09aa 0x314c2ac8561078a 0x4fc33e860d029e 0x189a021c3171012)) (q (w 0xe5c34383710522 0x13545278edf1096 0x227417a8add161a 0x10e421f860d0ce2) (w 0x264462985590ac2 0x202402188b511ea 0x10e09f801f062e 0x1f9a0a7c1590401)))) (q (q (q (w 0xea454445599b52 0x1ee44ec87930126 0x6921d4c4650f0e 0x28642f441a582aa) (w 0x5640fe83708bd3 0x12065f38481135a 0x1fc40ea8bd5142d 0x19f646e88e71136)) (q (w 0x243a0a7c15d029d 0x33a449e4685954e 0x5740ac88568d9f 0x1d563aa8a828e03) (w 0x20dc15f80871485 0x1bba3d0c9091432 0x163c184828f0652 0x3dc7378e6319d2))) (q (q (w 0x1e822c7c1f3057e 0x1e8641b87f50376 0x267c24083fd12a5 0xff600f813f062e) (w 0xc5c3d18b0d12a5 0x20741fe811a903b 0x7c18b8809133e 0x18fc3d5868e8237)) (q (w 0x27cc3d686970c8a 0x330c24b84ab0a1a 0xff629384ef185e 0x76a3d5c671112d) (w 0x28bc3dc894b0b46 0x20bc0e180930ece 0x100c29387ab0226 0x231c46088b3117e))))))))) (q (q (q (q (q (q (q (q (w 0x100c2ed83fd116e 0x22fc46388c1117a 0xff618b88bb1166 0x1c0430a82751569) (w 0x324c08a865710ae 0x26b41bc4701862e 0x27cc3d687808f57 0x18e41b981330a1e)) (q (w 0x41424b8b330c8a 0x1e0618b8481005a 0x136c3228497151d 0x37d41f983e90d16) (w 0x149c3c0837b031e 0x32c42778db9185e 0x7c1fe87010c2a 0x1c0609f80430236))) (q (q (w 0x2ad43c0c27503f9 0x195c25986150312 0x1c0440ec317022a 0x10c00f811b07fa) (w 0x18e41704701827e 0x9d40d24825968e 0x26b40858a62834b 0x6960aa8111034a)) (q (w 0x4cc3d686b106e9 0x176c20188670d2e 0x1de414083ae8d63 0x45c00c823104ca) (w 0x11c321887d10aa 0x125c1db80cb04ba 0x25ac3dc8ba10b92 0x1edc3d6837b072e)))) (q (q (q (w 0x219c34b86b10266 0x32642ed84990c8a 0x32c415283170806 0xc5c62984f71b3a) (w 0x15cc2cf8e928033 0x1d243b38cc50c32 0x27cc2ed84651496 0x100c2868c990eba)) (q (w 0x32c424b8c951b3a 0x3cac0d28019168e 0x324c22083c50b22 0x1c0418b88090ac2) (w 0x10c08d801f07fa 0x10c30a8527027e 0x6243c083788033 0x32e17a81150966))) (q (q (w 0x46c1fe881d0031 0x6600f813f0086 0x4fc3e986570195 0x7c00c88b511ea) (w 0x660218615062e 0x70c04940438c22 0x4540a7894c8197 0x15544a980e7021a)) (q (w 0x46e0218507027e 0x53e26284c9168d 0xde41c985d51a3d 0x32c41641a586e6) (w 0x32e44d88a9113e 0x1582118cc910555 0x359a1fec3c5078e 0x39c0d285d50312))))) (q (q (q (q (w 0x642c8813f029e 0x13346e040e785ea 0x39c4a941a5898a 0x39e28380430236) (w 0x3a0a08dc1bf1485 0x18e41bc4499803e 0xfa405384db04f2 0x19e46fa8ac30052)) (q (w 0x30bc0ee81551886 0x3372053c4ef1b72 0x312c1b985d50336 0x63c0c381e506ea) (w 0x36dc738419b89de 0x120c6b78339195a 0x30bc2aa819b1bea 0x29c03984ef1b72))) (q (q (w 0x39c24c80430c12 0x339a021c13f0032 0xafc0f387c708d2 0x1f1c19c811a814f) (w 0x13bc6dc84831ade 0x46c0538df48237 0x155430488c1057e 0x20bc61788bd1166)) (q (w 0x6430880731d9e 0x10c09f8db90226 0x29e00f80e709de 0x62455a8b2103f9) (w 0x43408a80a70966 0x10e00c813f0086 0x29e5198a1512dd 0x2e4c4828e930b1d)))) (q (q (q (w 0x1da40658c990ce2 0x32c405387270e06 0x7f411d81111926 0x97413c82711b02) (w 0x191432986370bae 0xb8441284970956 0x89c45440a7968e 0x2bb464a40cb9252)) (q (w 0x4441008da902a2 0x21f42eb818f035a 0x46e0aa84dd06ea 0x46c13c810b0679) (w 0x46e64c8073057e 0x3b6464c8dab1959 0x13dc33e811b0f42 0x1cc29380a709ba))) (q (q (w 0x2d1c31b82e0814f 0x75419d8e6e8237 0x4fc30480a68337 0x10cc21f83fd01ce) (w 0x53c2b084990c22 0x29e00c80430b22 0x13340fc8acf1af1 0x133417041f9898a)) (q (w 0x16442b08c05067b 0x182400c43fd87fa 0xaac51480928aab 0x20bc767825d0386) (w 0x149c08d81130bae 0x184403982bf1166 0x31f4022458f9182 0x17941a1833f0b42)))))) (q (q (q (q (q (w 0x398c73780f70e12 0x15bc3f68d050ee2 0xafc2c784dd09ee 0x16fc293861100e6) (w 0x119445e88b910a2 0x10fc21988b31182 0x231c45b855507fa 0x642c880e7003e)) (q (w 0x175a022c043014e 0x46c08681151e0e 0x359c0c48ab48237 0x4fc08d85ef0baa) (w 0x1824219843f0b22 0x10c05381a50ac2 0x10e022801901ce 0x2c8442d40459d3e))) (q (q (w 0x22d4086811513fa 0x6400f8045027e 0x7842c040198086 0xb2c52140438912) (w 0x1b44394404580f6 0x201c0e587be814f 0x227c0e1882c81cf 0x4fe67b883e8237)) (q (w 0x1cc20a6c4ef0299 0x38e441b4189849e 0x205c48389090f9e 0x135417041a591de) (w 0x193c30683170c7a 0x644a9814d0a22 0x7e626481f887fb 0x21542db8cef1b19)))) (q (q (q (w 0x10e430a8317145a 0x158c35283950732 0x126459c81f914ba 0x644a9814d0c9e) (w 0x3aec52e41f987fa 0x126418b814f145a 0x144400c89530c9e 0x15566a98eec87fb)) (q (w 0x2614567835507f9 0x5340fc84f71b72 0x7e600c89530c9e 0x45c2e8800d06ed) (w 0x29dc640858d19a6 0xfcc255863b0f86 0x26143458acf05de 0x193c24c84ef140e))) (q (q (w 0x254c0fc8c7b0b2a 0x5442f443558032 0x7360e689ee86ef 0xdde26e8a8106ee) (w 0x2240d3808f0f55 0xddc044c0c515a2 0x10e429385ab04b2 0x5444f0408f8882)) (q (w 0x2a0444f8905044e 0x6b403a81cd034f 0x2a040f885cd06d6 0x22426e837b00e6) (w 0x17540478d8d04aa 0x1cc29386090312 0x110421c837b0c22 0x354c56784f70ac6))))) (q (q (q (q (w 0x53c52e83950732 0x31ec24c83550a22 0x254c00c864f03f2 0x16ac01083768113) (w 0x32444f781a6811f 0x363412a80c51502 0x7b43048189011e 0x137427b808909c6)) (q (w 0x10e42208d53159e 0x158c1bd83950732 0xd54288814f14ba 0x1264293861100e6) (w 0x254c0fc8c7b0c9e 0x5740c940898032 0x414094812d03fe 0xa845168b3305f2))) (q (q (w 0x16d47028ccd062e 0xe6c5108c050d16 0xc4c6a9408f8c9e 0x23c63d85f50ba2) (w 0x193c2af8e051596 0x2c5c1cd8a21178e 0x2242af855d0ab6 0x22600c849912a6)) (q (w 0x2ddc6b381151721 0x23e32b8b0d0f46 0x4a62838089062e 0x6265bb80571acd) (w 0x69e1cd81150965 0x67c0e6c95719d1 0x7e641988e703e3 0x1ffc72283471759)))) (q (q (q (w 0x3a1a113c93b1082 0x33a439289551c8a 0x1cc23181f9044e 0xdec0998113020e) (w 0x18442ea8d67156a 0x141c0948609011e 0xdec4e4408f8112 0x30da113c0870253)) (q (w 0x69c04742a18732 0x23e00c80890a0e 0x13744b58bf71309 0xdec2868c470ec2) (w 0x53c31e8a5d092e 0x203c28881cf062e 0x22fc201864f0a4e 0x53445b88b3116a))) (q (q (w 0x53600f8019011e 0x261418b83311459 0x2240a6855f180a 0x7c45d8019011e) (w 0x20bc7678a42829b 0x3c3c4608113057e 0x1a2c19c83530b6a 0x193c07e8a07130a)) (q (w 0xafc71240fd9176 0xdec30488c105c2 0x14440e7814f14ba 0x149c40780fd116e) (w 0x1844039801f0c9e 0x640478089029a 0x2b2c60d8cb481fb 0x157c7548bc7180a))))))) (q (q (q (q (q (q (w 0x53407e88bb0c9e 0x640478089003e 0x35cc26a8984803f 0x4f46e083170542) (w 0x224047801f0c9e 0x3d0c07340198032 0x2d1c0a78cfe803f 0x19bc49f40898032)) (q (w 0x295c455408f8cd6 0x4340fe408f811e 0x13ac5b740e7822a 0x149c485849716aa) (w 0x4ec57b8ebf0a26 0x388447d88e90806 0x23ec09d81b504e6 0x1aac18d86fe81fb))) (q (q (w 0xf2432c8acf0d1e 0x53648e85f90bf6 0x21b4044ca9f0111 0x53e48e84ef16aa) (w 0x13e432c814d0d4d 0x283c5e7414d877e 0x9ce5198b60834f 0x85412786050c4d)) (q (w 0x206c1c388bc8543 0xd56720857a8627 0xdde0cf89631b35 0x68a1fec07b0345) (w 0x3484461444180f2 0x141e1928d928933 0x21c15f8e9b1965 0xc8e191868e8a27)))) (q (q (q (w 0x27220cac0630329 0x13aa2aec07b0596 0x1604503855f8a8a 0x1cea2c6c91d0afa) (w 0x36ba2c7c4df09c2 0xc741ac459192d6 0x167e0898842863b 0x182c304893301fa)) (q (w 0x2d542ad85451042 0x5322e6c5071156 0x16342e68aad0af2 0x2dba0a6c4ef123a) (w 0x247423d8aad16be 0x1636277814d10da 0x5342c6860b029d 0x53e086873e829b))) (q (q (w 0xa428388ab011a 0x163628388ab182a 0x17362838c151155 0x174648e8a0714c9) (w 0x17441e989e709a5 0x17322eac4ef16aa 0x5342c685d508fa 0x16bc19f85e28b1b)) (q (w 0x187c30e83b10b62 0x1b8c4aa8a4b0e4a 0x175630980728b9b 0x25042e681a300f2) (w 0x11740bb84b10f5e 0x13bc43788d5123a 0xb2c0f28801035e 0x53449c81e70fb6))))) (q (q (q (q (w 0x151c26944b19256 0x13bc48e8b551862 0x12c6421858d0962 0x160423b8d6d02ed) (w 0x247427784b10afa 0x345434744b1829a 0x120c3ed458d869a 0xbbc22e84c7192e)) (q (w 0x1a3c34983550b56 0x24ac0a68939123a 0x12c4474808709de 0x2a6449945cd9086) (w 0x113c30d85c107fe 0x6ec5178a4b14c2 0x1c943958293053e 0x1bfc40085a10b4e))) (q (q (w 0xd441a98d7d0756 0xafc2e68339069a 0x24e428388ab010e 0x12c44748843029a) (w 0x271a227c37b1256 0x22ac1a988010376 0xce41bd88430a0e 0x173619982b28b83)) (q (w 0xa6414985c100ea 0x1cc1a683510dfe 0x170628388ab089e 0x2c741cd896515b5) (w 0x12bc17f8337183e 0x355c2de8b650792 0xbbc1f980dd098e 0x1a4c1aa8321183a)))) (q (q (q (w 0x113c03985c10d1e 0x53428388ab123a 0x3382227c4ef0962 0x2a741e485c18876) (w 0x1ca2f1c91d1ade 0x1b9c6748f2f0932 0xe3c34d87b712d6 0x15142a389411042)) (q (w 0xfb40838bd11002 0x174465d81af022a 0x178c5aa85810a4e 0x1a4c32282ef098e) (w 0x24e428388ab0d1e 0x13bc2588843029a 0x25547974499889e 0x208457488c30e4a))) (q (q (w 0x2b242a389411522 0xfb465d833117a2 0x113c25882ef0d0e 0x20040dd834d0672) (w 0x141c455849906a6 0x13bc2e883bf1086 0x255c62b444f829a 0x184444880871332)) (q (w 0x23ec41080fd1266 0x113c28285450ab6 0x23a40a68939123a 0x6ec19c84ef0962) (w 0x22ac24c83531002 0x1f6a07ec8430a0e 0x1cba227c489008a 0x1ec16583b113c6)))))) (q (q (q (q (q (w 0x2d4426384830fb6 0x2d5422e844f16de 0xd4c40081bb01fa 0x23a449584990672) (w 0x22ac48e88430962 0x3f60a689390a0e 0x53628381131155 0x53a07ece2101fa)) (q (w 0x22ac048c08b0122 0x9d417f444f8a0e 0x26d401f82b306a2 0x43439f8067017e) (w 0x113c08a85071156 0x247427b8c0509e6 0x1732227c5071156 0x22ac1a686ff04da))) (q (q (w 0x41c58144998a0e 0x1a4c2de83fb0226 0x3f428388ab0932 0xbfc13a82b287f7) (w 0x22ac1fd8351045e 0x1bc0f643fb8a0e 0xfec0a7406f817e 0x24428388ab022a)) (q (w 0x141c455860d089e 0x113e30589388123 0x1e4c2b9842f0c39 0x22aa217c46b0ece) (w 0x2ea258c507020e 0x3d2c4a045d183da 0xaa42d08b570bc7 0x1054235805d04ba)))) (q (q (q (w 0x23ec50f867300c6 0x258c38c8c0b1042 0x235448d891d1e5e 0x1f6c041807510de) (w 0x4cc04388e900f2 0x242c28381c3033e 0x16942e345e581fa 0xaa449985dd1256)) (q (w 0xdd22f4c25d04f2 0x1e744b58ce906f6 0x177430789328bdf 0x11ac2f485ef0c3a) (w 0x3d222f4c0fd1216 0x10543b68b2b09b2 0x4dc0a1882111f6 0x17a450f873b0d5e))) (q (q (w 0x1cfc09985e51186 0x25cc3dc810d033e 0x235448d891d12aa 0x3f448581c310de) (w 0x20c03a88010cea 0x45403c87db00fe 0x22ac421808711d2 0x2a8430d407f8a0e)) (q (w 0xcfc1a1820d051e 0x266467487350672 0x246c3928793085e 0x3f4485886f11aa) (w 0x255403f81a2826f 0x13742588801026e 0x3f448588430386 0x16d4424407f9c42))))) (q (q (q (q (w 0x113209bc6930d1e 0x182c47445e5810e 0x196c13f86fe8bd3 0x2cfc34786bb1282) (w 0xebc19c833f0686 0x17be437891b0762 0x290c32dc0870bd1 0x3f448581c30672)) (q (w 0x196e32d88428cf3 0x23437f82d71605 0xf24177865d08fe 0x17bc39d8423026e) (w 0x196c0d189550e4a 0x70c46a891b123a 0x293c07e890b1086 0x1a3c40085071156))) (q (q (w 0x11b223fc6930b6a 0x1b2c39280b50bde 0x68c08f86e312aa 0x11fc3ed80791b6e) (w 0x1cfc33c86931a86 0x210c0e18115021a 0x200426e8a4f1216 0x1fc49c8e21020e)) (q (w 0x235428388ab01fa 0x14ac2b9407f9236 0x1fc7b0446d88be 0x119430988e888ff) (w 0x196e1a18b3e8bdf 0x3f448585ef1271 0x10bc696861c8bdf 0x255419f83431496)))) (q (q (q (w 0x68c52189c90dc6 0x235448d865d8386 0x24e407e890b10de 0x11fc2f7884308fe) (w 0x20022f7c07f00e6 0x141c45585ef020e 0x109c161847e8bdf 0x15d42b983cd09be)) (q (w 0x1d243b38d4b089a 0x68c40086e312aa 0x21bc46a891b020e 0x3f448585071156) (w 0x15d2161c8431256 0x1b2c3b380b5023e 0x1b8c4aa82cb008a 0x68c3ed8efb11d2))) (q (q (w 0x242c03a808b013e 0x1ec2f7411f81fa 0x123a23fc8430596 0x2446b78b1d0862) (w 0x4cc48e814911f6 0x1b9c1fe87db1632 0x24e423289750ee2 0x210c30988e90c1a)) (q (w 0x22ac08981071db2 0x24607e890b0a0e 0x9d433ccc610565 0x2c6409980911186) (w 0x454086873f023e 0x210c08388011db2 0x119428388ab0226 0x3f4485861311d2)))))))) (q (q (q (q (q (w 0x19e2048c60d1272 0xfea33cc27502de 0x11fc2de87db1ade 0x131c5e8867905fe) (w 0x1a4c34782ef09b2 0x24426e84e109be 0x1cfc08f861311d2 0x43442188011db2)) (q (w 0x242c0898107022a 0x24e428388ab01fa 0x28dc5a940918c1a 0x53e08a814e823f) (w 0x3b9a1fdc5071156 0x1adc362847f818e 0x21414785af041a 0x187430f83090686))) (q (q (w 0xebc1d881a307fa 0x25ac37386d31496 0x2c644ba87710ed6 0x66233ec4650386) (w 0x4cc41080630646 0xebc0cf837b02f6 0xb344b586e70dfe 0x3dc3ed879d0a4e)) (q (w 0x16ac129807b0c3e 0x137c27086930cba 0x246c232867d09ba 0x24415a886f11aa) (w 0x3f448588430386 0x41c400804111d2 0x22ac0a6861307f6 0xb0a07bc92b0a0e)))) (q (q (q (w 0x3bec37f807b0602 0xb5416782d30fb6 0x184c47480f71272 0x53442181c30122) (w 0xec2048c0fd1216 0xcc41b840f79a12 0xd3437f826d0732 0x141c455809106a2)) (q (w 0x1f6c0458498829b 0x119407b82b50596 0x75419c860d1272 0x3f448583531002) (w 0x22ac048835107f6 0x3de30988e90a0e 0x210c0bdc1390341 0x25542e680750136))) (q (q (w 0xe7c5e588210e4a 0x230c07b837b0532 0xce41fd826d029a 0x7541a8834d0dfe) (w 0x22ac04883531002 0x3de07e890b0a0e 0x2c405781130bdd 0x1b24076818300c2)) (q (w 0x15cc215858f0f3e 0x1b6450a89d90d3a 0x137c52a87270e5a 0xc2c29e8ae909c2) (w 0x22ac46a891b071e 0x3f448581d50a0e 0x2b43098efa815f 0x1f6c16684988163))))) (q (q (q (w 0x1bfc07e890b0162 0x22ac0488351069a 0xa640cc40b18a0e 0xccc25082b301ea) (w 0x1a4136801109b6 0xefc37e40ed82be 0x17420a80ed07b2 0x149c29688fb02be)) (q (w 0x24742ba857309ba 0x2c07e890b03aa 0x9b4057882100d2 0x9fc07b89410082) (w 0x19d419c83531002 0x2441a8834d0dfe 0x1a605885071156 0xad4461837b1aa1))) (q (w 0x25ac1d88c09075a 0x75419c80690ee2 0x3f448583531002 0x1bfc13680f71282) (w 0x22ac0488351069a 0x698a0e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,297137347494770285183347638311),(4,14794586003383372562438),(6,981871590655615111),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,133605495619790),(13,24846642993039092099235815724867576661325478240270),(15,86871888756769),(16,70427603630808318149271692),(18,11678310537),(22,14497235079),(25,932325396946477086),(28,1116993321895403617),(30,4564077006535383658608659358941318),(33,1013428676904345745),(34,4169319975817394249745),(52,9187568516033978392690),(55,37222603058982389799470212240630726792),(57,1425454),(59,73450877460084016599351430),(63,599210735790257346260511359023),(68,8412728729038245970120),(71,16644980918),(72,1121529360471679090),(73,12987016787981905813536),(74,136349911326779),(76,932325396946477102),(80,932341339932188702),(81,10671439896),(83,2629913),(84,927837191354318991),(85,1117024661265236065),(91,6752224488539927314456),(92,8855491099955487432747),(101,1080963973643624487),(103,15532527832722422530067),(104,534854176828936409132123234440),(105,134700644655253),(106,606655908033303576105819775112),(107,954879131560116373),(112,133605830647955),(113,9003105606937009922230),(114,62871558931738411075223692),(115,12282323082),(121,74054823978158554413744268),(123,1139547611164172402),(126,16242188402),(141,1008906382692761633),(143,10588940058398791647246),(148,851206719999827982),(155,75264524628593670587252920),(158,9335174031210079281335),(159,8634058098081557733406),(165,11806425146370753298461),(167,133053189013618),(168,123155504037921),(178,111225787599529900205940815),(184,7490215850328657715346),(186,981886983952629915),(187,1026944424327389391),(189,10551803340134145040398),(192,212523165492200682788326650029407069528578917757329434),(196,1094478076094898315),(198,932332544577454225),(200,121508719665298),(202,66496823744058005491163275),(205,34155733486838173957218329),(210,4868357728522675850205876942798927),(211,76473745663681218024734920),(216,8855419053355559501905),(217,10551947454772330766350),(219,2031845),(228,1135020366264647741),(230,1292595219489218592),(236,15200680130468276559932),(237,109412398870107956041179215),(248,4169234402476671885338),(251,828762948696940718),(252,594273484366215126405733416986),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,36573953943844320935542831),(261,1013428676904296593),(262,14905419600110310195234),(263,92918531571846),(264,95117554827398),(265,99515601338502),(272,1859759),(275,6973225070624206225439),(276,2089335797133173826439968242941962),(277,10846928735012546469894),(278,10847144912192706764806),(280,91281500151110780208930858),(283,95668787273862),(284,55012618834602977764950150),(286,7969939295831846011032),(291,1116993323237687393),(292,833262149740863630),(293,9298212975316300472413),(306,163425616307353245215308726278),(307,2150183021712667094620374800023562),(308,10994736881380184383498),(313,126035128862778712060583965),(317,29319845736435871566487583),(318,1053937981860438154),(322,13577348635934797389872),(323,7383693401798483610300883088785451),(324,1116993324646973537),(325,1360181098931675150),(326,29319845736440269612998687),(336,623994626214584623076549796009),(339,129357276573792385525563407),(344,9298276039460415529135),(355,11807033199947459985440),(365,125904685375521),(367,131953275027600),(368,1121530463741739208),(372,11289920813158069854226),(373,11289920815357093109778),(375,128107601871054),(381,8966067981611013931187),(382,8929066404873044705419),(383,8929061902373466005673),(386,136355549470817),(389,563003285641297949),(392,517249969341432039186687935647780430217282),(393,837755300987322429),(394,103916131229862),(395,1917155),(396,76171514204273408931684519),(398,1103483625746530456),(399,66498742218954119836795020),(405,29319845682389375690997777),(414,9187559534128457752776),(420,614054529363309102598229131288),(426,75264561508571018922795192),(443,10552375365460568571935),(468,898782251622495135889449672765),(477,14499591248083033849922),(488,1468229558448218118),(499,8301877093721261146145),(501,557133773543498658208816439354),(506,435805674616520401644369838214),(509,16241475698),(510,1288072926284996625),(512,1139547611231764658),(514,57491443542417847953778846112267059206),(515,12175256455500821782538),(516,470970237928200221631537325737655631298570),(527,8634067138824709456076),(535,15200626076826045120544),(538,130306826453197),(544,1288055334098952209),(546,842270998598467723),(551,133054799429744),(555,1139547609419407541),(561,86871888822305),(566,12986944727088460570656),(569,76473524262212790373720271),(575,381160117260342301880228387401457503174662),(576,8965964399368870273158),(577,1026944424327389329),(586,1080987070167130256),(591,3394610777814538207261),(598,139104530112690),(600,16241598578),(601,8965964399369407144070),(602,64475265903537215234865248325052153888),(603,4464621025927287398432),(605,86447087842960514755067935),(606,819740902477504566),(609,133605831155925),(613,76171514204273408931692711),(615,465519862336850895076083253388),(617,1121529362753642697),(625,123155906789409),(626,297135835857880420980431011864),(629,133055538405577),(634,125358889861273),(637,1026944424863801489),(638,1121521666105114777),(642,76171514204269013838307544),(643,1982519),(648,1008927827197239452),(649,4169319975268645077023),(650,8302021240249109840075),(652,66800641758581733673123996),(657,8670960626972128403595),(671,2515266406971510306941989988876316),(678,9335110971468977643707),(682,76473745663674068514472104),(684,48060594291948071934803992),(686,4169319978016417505297),(687,9335142496116747673801),(690,1135030266232520860),(691,12987016787981636993041),(706,1134992876326101023),(707,282280554095039643588122443794),(708,1117027414004367540),(709,1982691),(710,1121515066753458342),(711,123314123386405014953541657),(712,1950091627691499545),(719,133053188816926),(729,13282196222757367775272),(732,1094498968359354550),(734,131957033337000),(736,9335079436924797649084),(744,4543695553870128572376666044727432),(746,1695790),(752,940906974040123966614305194043),(753,4908907690937944645582118418612338),(754,12322785372643577421855),(756,133057081131086),(757,307042076882487431396084695084),(758,136354475524129),(760,1121529913046130869),(763,130307229155533),(767,819734300173066256),(768,1135039063399416012),(769,1080994218401956012),(770,1135037413930541228),(771,1135039063399170220),(786,1067481219825541326),(789,4612203982417885093917),(794,9335151511563212128460),(797,9187573052623585460403),(804,517282369375258677201055587897399556145186),(805,1085492869623152800),(806,2434178864865948503441732438204450),(810,75264598469619758963269832),(811,133605830877331),(813,123617277192007762168791065),(815,9335169527061367193780),(816,9298262511619103187123),(817,9298276039463032791218),(818,1135043461982617780),(825,1837534626316075062),(828,66195588530440015264727179),(829,15348200029416728420384),(831,101707979939857),(832,5829828728713110102049),(833,36574175493948578652749849),(834,9298240005718076661856),(855,14351864145614343323654),(857,16711983329),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3023169),(863,3514655),(864,3547451),(865,37782916774058281973399612),(866,3318025),(867,3318029),(869,3481873),(870,111526358554691710335696904),(871,96723363809115567907266592),(872,3449113),(873,3547417),(874,1121529912375025817),(876,3416349),(877,3547421),(878,3023135),(882,136905573728409),(883,3547423),(884,1013428677307007121),(885,1032515439619671655611281924127),(886,3187015),(887,411078048925814595148352666896638757109794),(888,3186987),(889,788217906391629963),(890,14647165200672710262850),(891,8634067138824709456011),(893,3318091),(895,1089970077414260850),(898,3481903),(900,3547439),(901,8855450584058294812829),(904,36272091640008663909163026),(905,3383607),(906,1589832797848731696),(907,3383611),(908,117570471193471488694116358),(910,4868357726708106529163214493966366),(911,2515266397298923014271456770277404),(912,3350845),(913,80273610948675),(919,4169432579003828797472),(921,2028448957264014187361744988487686),(922,14942313105852063088706),(923,80273610948709),(924,711649014735487006),(925,15052993570294320398402),(926,80273610948710),(928,819754099772031030),(929,1080944184179867760),(930,309519165923712745178675937294),(932,3481935),(933,3514703),(935,1873547476724875295),(936,72846488431829688402387078),(937,1445790178949693500),(938,37783101309053561758670880),(939,114857140170669537115316284),(940,2842945),(941,3394610782212584636447),(943,596719441095838764395118460959),(945,62871706699349633019265160),(946,1116972981198831736),(950,986403780672577675),(951,851282596369686674),(953,6936818045462168944774),(954,9335174031210213761241),(955,3383655),(956,123155906691105),(959,297137347494716228791800496162),(960,842269349062525062),(961,3416427),(962,8855491084563197567006),(966,52174511276858908223245567086349860904),(967,13577348635934797013040),(968,1053922586415644778),(971,1089994819513213129),(972,136355885244595),(975,297140974714950986839901093940),(977,136355885326525),(978,1013428677374484683),(979,2213857004418918203417),(980,11585118278274758623261),(983,1139547611030290645),(984,2974049),(988,3383659),(990,2031775),(992,1121520014622720153),(993,9335174022963675136160),(1011,684627416971264024),(1028,133605831188693),(1029,1094495670428213395),(1044,37783211994004011390222362),(1045,12359881541468409315402),(1061,8965959894120512471208),(1063,819735405792378934),(1065,837749804301860922),(1066,1026919683100868776),(1067,927821796849270862),(1069,981864992377716826),(1071,1008886590141939808),(1072,1441184320109936669),(1074,1026942225639629000),(1076,133605831123122),(1078,9298280542513911234761),(1080,24181431311140196295327758),(1082,1711436585662906397),(1084,1135006073687965820),(1088,9187505493132019638479),(1089,1094495120471482569),(1090,1094493470600011923),(1091,1026942225236975816),(1092,76171514204269013099806900),(1093,34155991763778153507848224),(1094,122408351372412926619615298),(1095,710651029405472784137509625887),(1097,623997044361407779714067169424),(1098,14161338506),(1186,133605361385670),(1187,8264925050529462878257),(1188,95667176218673),(1189,12322934001327489499206),(1191,16644964464),(1192,125359158403281),(1193,2031798),(1194,3383583),(1195,2629919),(1199,157783945510944),(1200,1008893188151312417),(1201,1288079525166710815),(1202,990912328303599755),(1203,10201538584),(1204,16644833376),(1205,3547457),(1206,157783677075488),(1208,8264979067335235330075),(1209,3383599),(1210,1585320401054597151),(1211,981886980193509403),(1212,194065950040090),(1213,194065950040078),(1214,4169216388078565064718),(1215,1491065),(1216,1080943082252017745),(1217,8855148803293056737310),(1218,1139547611231617208),(1219,8966131050149752463564),(1220,15033376864),(1221,2213825487468602114080),(1222,1026940026280878283),(1223,16644915306),(1224,16644784218),(1225,1026937277300465809),(1226,103366643630123),(1227,2515288693821595256373964144181282),(1228,1441214006924009504),(1229,1734183115005916078094),(1230,1080949679992578107),(1231,16644522042),(1232,12987016787981636935697),(1233,10551947470165694996494),(1234,10551974509357457203214),(1235,4868362681491353118093168675512459),(1236,11142315338119512449038),(1237,8855364996965891448886),(1238,1094477525801844870),(1239,14630723674),(1240,75264524628598617919791264),(1241,837771247731761298),(1243,14508844018487257410519054),(1245,134704738697353),(1246,2213875027614258954266),(1248,1771099121151472033806),(1249,8412728727934975844506),(1250,136904768422041),(1252,270242368069033998),(1253,1013424278857834649),(1254,111232981865750740873904160),(1255,3121505),(1256,1085491219751624864),(1258,76168193357941247314985006),(1259,1925166),(1260,3514721),(1261,2892097),(1262,37782510941179011878223904),(1264,2213825487468333629454),(1266,1085491219751575712),(1268,31738103154494604124217358),(1269,9335079445721964470471),(1270,3121473),(1271,3579082729847909646368),(1272,34156139369260888915304480),(1273,3383643),(1274,2892123),(1276,3416379),(1277,2580767),(1280,1134987379708313724),(1281,8412728729038447321295),(1282,9335079445721628926112),(1283,1139536065151606984),(1285,67705712620638843091812430),(1287,16980418780),(1289,1139536064883155144),(1290,3416445),(1291,11806425144171730042905),(1293,932333094467510411),(1294,932347937941610635),(1295,14315123807345938333762),(1296,16980418748),(1297,16309330098),(1298,8633923006042299809964),(1299,842270997591875723),(1302,1139547611231699122),(1303,3383631),(1304,29319845686895725909377038),(1305,3416411),(1306,1139547611231748312),(1307,2744607),(1308,2292167328366708793777896890294289),(1309,990912328639307915),(1310,138548934582331),(1311,102265051201597),(1312,626472924366164552817562976456),(1313,252227969559552014),(1314,27808651527886044909617183),(1315,837756402579324955),(1316,16711983288),(1317,3481969),(1318,1135030266030686301),(1319,1121528812863414441),(1320,34156139382775536758947882),(1321,8634062630277010899082),(1322,4612208486565724749856),(1324,102816753819802),(1325,4169450593402606714912),(1326,76473561110659443088392348),(1327,11142315338119445266446),(1328,2213825487468602064910),(1330,623997044361407790160434364616),(1331,136351656902713),(1332,9150422825756194070571),(1333,990912328639144095),(1334,1715904447336824858),(1335,9335079442422691348680),(1336,1117027414004408500),(1337,8264789916147932979215),(1338,8264852992934283698191),(1339,5050921698178590426483416756396185),(1340,1080977169931051089),(1341,2535581007247792759327057645002784),(1342,1085491220020134095),(1343,16913465468),(1344,131951059410991),(1345,14020088508102268911676),(1346,136905573990505),(1347,133605361270938),(1348,13577366650333239574576),(1349,1135011022027169948),(1350,1026944424931451097),(1352,9298001285247925452954),(1353,125359426838732),(1354,1121521666642092236),(1355,136351858401432),(1356,1090000867967975594),(1357,1089990971155439762),(1358,623997044361407790160098787528),(1359,1026944424931451080),(1361,136903694032953),(1362,833265998635532440),(1363,8855491120847081283680),(1364,4219236424356049666835867795292294),(1365,23879015370781403396653070),(1366,1085492869623087313),(1367,85772108693537),(1368,123709555318944),(1369,37782510941179011878223897),(1370,1094477526070542490),(1371,123709823721632),(1373,1121530462131003561),(1374,1013397337668722827),(1375,1103503417425625244),(1376,3023201),(1379,1094498968963555482),(1382,57128644878783260614418486),(1383,136905573990569),(1384,8154384215269987958920),(1385,1292583126337929242),(1386,3579082729846030458906),(1387,1715921489766907935),(1388,120410617782426),(1390,1094498968359362743),(1392,18136064199188913963876366),(1393,1292566082363932698),(1394,2213875024315052974106),(1395,139104597278893),(1396,1441220603993653277),(1400,13356005721448725102666),(1401,62871485144761566481203340),(1402,1026944424662892697),(1403,104576031414278396255133725),(1404,1932094271880691743),(1406,10588940058399395668000),(1407,29319698112917294823981070),(1408,1288061931168718877),(1409,4543774787472882811956385713053832),(1410,12765709902292852490266),(1413,1121530462131069129),(1414,1099011914909311159),(1415,13577312604388663763017),(1416,1589814654229102662),(1417,29319698112943136233275424),(1418,1080947483117223969),(1420,3579064711049474465818),(1421,13577312604388730871887),(1423,14020088508102268911645),(1424,8966176068551893532811),(1426,75264192533107112520679456),(1427,8892393620597372199057),(1428,1711489362825216060),(1429,8412701696994047139994),(1431,981903479915749491),(1432,37782916774041237999452192),(1434,1139547611231781084),(1437,122105197386626057571155993),(1438,1089990971088298185),(1439,15089999657227509891106),(1441,1491059),(1442,4612172457219889520669),(1443,118761350349000),(1445,94904624852840169098043423),(1446,1121523865061089449),(1447,13577312604388260962351),(1448,9187577558973133103304),(1450,136904298954960),(1453,828762948696916136),(1454,1058448728716075162),(1455,9187564034979104710865),(1457,1058469622188753101),(1458,131957033336999),(1459,15089945614031377539106),(1460,1121529911972389045),(1462,9298276039463033012434),(1463,1121520016367927496),(1464,995415928669298886),(1465,3579082724901046706193),(1466,1914091971287842864),(1467,1094478076094898330),(1468,123709354016928),(1469,120960977616923),(1471,123708816728209),(1472,10551893412126692425745),(1474,616559428347343398083389521968),(1475,1860036677842763807),(1478,24181431311140196295327761),(1479,34155069322960886986653713),(1481,1360149213027319846),(1482,1121529912979316941),(1483,1878069771875614780),(1486,1445724207648047164),(1487,819740897712545809),(1488,309519165923766794971811274812),(1489,3394610782210772688922),(1490,1058448728715903115),(1491,37783101309046964621672465),(1492,309520072064724675183499501597),(1493,4612208486017445355549),(1494,157783945576480),(1495,270246766115545114),(1496,34156139369251542462447686),(1497,1080994218401956011),(1498,13318999627365622546498),(1500,1445724207648178236),(1501,1139544862318100653),(1502,940931153109909574209830871072),(1503,4612208486017445126173),(1507,1139536064882999453),(1508,1558361475721683018),(1509,1441205211099496473),(1510,14020088509751939129436),(1512,1089990971088339142),(1513,37783211944482009621430304),(1515,9187505493131415617696),(1516,1589839391898402848),(1517,1094495119531548811),(1518,1058466873409495179),(1519,1445681871819456526),(1520,111230030769542853118722102),(1521,1135043461982617789),(1522,3579082725447983947802),(1523,846779546028187787),(1524,1058449279075721355),(1525,8892357587952868163744),(1526,8966176086144348250251),(1527,136903292166328),(1528,1094477526137757862),(1529,1121529913046376658),(1530,136905506963669),(1532,1026942225773822109),(1533,1085492868750647441),(1534,34156139261164601313984526),(1535,37782916796570231252451357),(1536,1139544862318362829),(1537,175934275977248),(1538,136904500256972),(1539,1121530463741477031),(1540,1441220604195176480),(1541,123615100291544634567647238),(1542,1441220604195110944),(1543,76473745650139080577949864),(1544,1139539913106481325),(1545,1135044011537080521),(1547,14020966716625668972576),(1548,100953275877079429279244362),(1549,1121529912375042229),(1550,134706416558269),(1552,11621863147636018077725),(1555,4611951757196500664346),(1556,1139531665762648237),(1557,122407096840658888262115334),(1558,1558361475654434842),(1559,1026944424931295389),(1561,1441184319908610073),(1562,14905419600110645796898),(1564,102816485294234),(1565,1139540462862295197),(1566,5111617873819429409602721307607087),(1567,1094498968963309715),(1569,1013412731167154318),(1570,1589821252104241226),(1571,29319845736440270149992480),(1572,6899902026121131114550),(1574,139102986313901),(1575,128105319817350),(1576,601707171482019217629267410998),(1577,1121529913046163637),(1578,103366643761299),(1579,10551947455322220896270),(1580,936862535503716487),(1581,8265082710607321956496),(1582,1135011021960085660),(1583,1135011021960126620),(1585,1008893737504424032),(1586,12013617286),(1588,133605831172274),(1589,133605831172277),(1590,3367548648892260790728930442054176270729756678),(1591,8966135553747634798738),(1595,1135039063399309484),(1596,100615985381400),(1597,9335174031210683580598),(1601,12483764403),(1602,8855279415932480438384),(1603,11806479189566281744401),(1604,1008906378531954727),(1605,68917073748281311054004381),(1606,68917073730262514229903520),(1607,711647911263723535),(1608,927828394320977935),(1609,13825917006),(1610,15033876576),(1611,279805884750195533073965260814),(1612,16107618416),(1614,1876150),(1615,134156727894235),(1616,1914091971288039472),(1617,7600896314770914394139),(1618,8855274911783164182555),(1619,12987070831177165439005),(1620,1661890388665163808),(1622,12215107614),(1623,1657386792527921199),(1624,16912924796),(1626,837768498281513018),(1627,986391134678106271),(1628,846779545692659851),(1629,133055739748507),(1630,810742502202261534),(1631,1134992874514653275),(1632,134156727500975),(1634,12322906976431257542726),(1635,12322906976431257542670),(1636,986391685037899935),(1637,8412728726288392781981),(1639,1974499),(1640,76170628652458287555674268),(1641,1139547611231781052),(1642,2957607),(1644,9298172442926029996188),(1646,7969939295830436675730),(1647,6494042137350181625991),(1648,9335115476167445512380),(1649,128657693171867),(1650,990912328102027403),(1652,1441214007192444960),(1653,9187564045973885362352),(1654,10604142622),(1655,8892393620597372297385),(1656,8892357587952868196564),(1657,16241639454),(1658,100066162171934),(1661,11585037196439035723823),(1662,990912328639144093),(1663,73148055839995284340457672),(1664,76171477315285562806427817),(1665,1445705512124678175),(1667,9298140884736309698590),(1669,128106997809320),(1670,5829855740962542395422),(1671,134704335896755),(1672,1080981022584717456),(1673,9298212923638247186507),(1675,12282052638),(1676,133606367969458),(1677,123709823844433),(1679,9298276039463032750258),(1680,846779546028163206),(1681,9298167934925336166493),(1682,1026944424058912928),(1683,7600878300365559554063),(1684,12987016787981637378080),(1685,4612208486565456117789),(1687,1121530462734844057),(1689,981899631557959818),(1690,309519165923789313519502458912),(1692,1121523863249158325),(1693,8265069165717538734161),(1694,12765628834200420999194),(1695,13355924648408021327914),(1697,128103306305670),(1698,12617998483),(1699,76171477315281164759933111),(1700,1139543211641249949),(1702,9335169527061702738093),(1703,1026944424931434653),(1705,124806650757288),(1706,8412557571359201657000),(1707,1135041812513841332),(1708,65893947393870761792094364),(1709,9335079445721024921760),(1711,133605361385607),(1712,990912328102273181),(1713,1058466323049701515),(1714,68915671624569631903293594),(1715,1094478076094898346),(1716,1094477526137757831),(1718,9187559536327816552648),(1719,136903225057464),(1720,100615917387800),(1722,76472970648196653763477643),(1723,133605361016971),(1725,133606300934298),(1727,846779546028318867),(1728,1026919682631098536),(1729,927840490828922958),(1730,927841584031326247),(1731,981870484633411611),(1735,8265123242997524987979),(1736,32342160285471893740584991),(1737,1982646),(1738,8633913996085943459883),(1739,1008905284121591904),(1740,711654509138894875),(1742,15704965226),(1743,225322920576877649162462814222),(1744,98967590600806),(1745,118761350373577),(1746,133606300934345),(1747,133605361328329),(1748,87421711687819),(1749,34155733486838173420224543),(1750,12322780866295170981919),(1752,1621361843598065703),(1753,8265069139324829949967),(1754,2914801762269296590879),(1755,30789479948305),(1756,16711983320),(1757,1080965627274182828),(1758,594274089419844137426158207116),(1759,86871619977249),(1761,124806113878154),(1762,27808651491857247890653210),(1763,264946673646399610962649014289),(1764,106390084321065885076029457),(1765,37783211944481459865616416),(1766,123315045737123898500644930),(1767,111234162421339913628229664),(1768,932347937874485393),(1769,1026944420635943057),(1770,8412728726285708402833),(1771,32988503203857),(1772,1657386792259280913),(1773,37782510941179011878092831),(1776,9335174029561348661427),(1777,1445740694684819470),(1778,1292566082095407129),(1779,8412728728488490205391),(1780,11584825526706189361181),(1781,5132066197918555916760076021604497),(1782,9187564041576979857568),(1783,1139547611231649980),(1784,10588701346726209126426),(1785,75264044999739703767072925),(1786,9187505493131415257245),(1787,122406174417886809864421391),(1788,950361788171845811),(1789,1292559484488859662),(1791,12013789322),(1792,3357577669831595130911),(1793,139104060121269),(1795,76473745650166568704188588),(1796,86441553765684210439553055),(1797,9187505493131348123793),(1798,1032515441575152628214060523546),(1799,282280555164973319511150526504),(1800,13577312604388663779376),(1801,9187505493132220924064),(1802,235847391895566),(1803,4169319978017424146463),(1804,11142306355109513519118),(1805,75264524628598619060306077),(1806,68915671624569631903293579),(1808,2031858),(1809,1771099121151472033809),(1811,238046415151118),(1812,66497856896835771717288075),(1813,14020088509750865256508),(1814,2213825487467930968081),(1817,1121515067961442473),(1818,626472924366137524621655081129),(1822,1002758937318736161087940681743),(1823,9298262516566905512115),(1825,9187528012779088347305),(1826,1288072927291637791),(1827,1139547609419391129),(1829,76473450448206100000374941),(1830,1445717610041507888),(1831,8892357563211104788625),(1832,15369650290),(1833,2914855805465093472273),(1834,1139543211641364653),(1835,1292595222710714416),(1836,828762946549137542),(1837,80273610948723),(1838,133050705985670),(1839,15033327712),(1840,16242180192),(1842,34156139369260889183739936),(1843,34155991763780352463986720),(1844,1139531116342124698),(1845,1135039057962598461),(1846,8043492070650799079567),(1847,34155733486838174024327200),(1848,12214992912),(1850,564566551271195428713596698780),(1852,1585388571379499040),(1853,309517351944682983435171766286),(1854,1292601816290426909),(1857,12483739706),(1859,16644292638),(1860,66497856833787026402918545),(1861,8080601748622762098766),(1862,8707655931444491026493),(1863,6863008500583537827867),(1864,1139547609419653304),(1865,86868264493089),(1866,66196547657538609962229900),(1867,32342123247850964247633937),(1868,9150639005139001606187),(1869,23878388113937700028153887),(1870,23878314295435657035898894),(1871,14631223386),(1872,16644685902),(1873,4612231007314721079328),(1875,166029410197518),(1877,62870046285209169762017416),(1878,623997043402050974995499638963),(1880,8855491110951476633678),(1881,1080962878159519856),(1883,9335174031211018780839),(1884,71637008782007447731953696),(1886,436899197539835933),(1889,1026919682966642856),(1890,32342344752912628957028366),(1891,32342344752912630030786589),(1892,100616790859914),(1894,1094498966950027442),(1895,7600896314764337471503),(1896,15704416362),(1897,1288082823701585949),(1898,136351925583930),(1900,86871619936289),(1901,10200997912),(1902,12215058456),(1904,16107069552),(1905,9298086840441269624910),(1908,940910601039015841510602686524),(1909,264946977058585738679398121486),(1911,708163969013848120570935509023),(1912,9298276039463033053394),(1913,66800715464475091397607563),(1914,9298140900131283918875),(1915,86446239720610822038487071),(1916,15235211402),(1917,8929151952371149709393),(1918,9298212957725321977899),(1919,16242311280),(1920,16242032718),(1921,16242262122),(1922,16912449651),(1924,708167596529302829295919693855),(1925,1139547611231699128),(1926,12322897975829072568334),(1928,12322888955985366671374),(1929,111527207249060129654824974),(1930,10552519480646496944159),(1932,544759813611972031365770264710),(1934,8560262142083443261511),(1935,1053939631262097546),(1938,67705712670180088998838368),(1939,73148720008353628869181578),(1942,12765561280206010277919),(1944,842273747645841542),(1945,10552249264671740616736),(1946,16912449657),(1947,1080943082251624495),(1948,69291121041790809157195973726378098714),(1949,133605428519114),(1955,5132051337498636936644635561001099),(1957,76472970792325035039269003),(1968,1974318),(1969,100065759469601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565408 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb4410837b099d 0x242c40081d515d2 0x25541fe40af81fa 0x2bc076c7250163) (w 0x1f6c0f788e91086 0x27c02880490136 0xce400880690116 0xd4c40081d5069a)) (q (w 0x242c28388ab0122 0xfec07b894101fa 0x2460b08d6480d3 0x41c4218ed91485) (w 0x242c28388ab0226 0x1a471040af81fa 0x3de6fd81a280d3 0x3fc400414d80f2))) (q (q (w 0x22ac0e181d51086 0x9b607e890b0a0e 0x11742ec8751017d 0x169c2d285e50b8e) (w 0x24e4304892b1266 0xad415e82bf0fb6 0x1e0c38287490556 0x39144cd86df0dc6)) (q (w 0x9740348891010e 0x53c0268053022a 0x141c455826d0962 0x1bec61584068587) (w 0x171c2e5828f041a 0x30ac7a588fa859f 0xa3c2ed820d1282 0xd0c167859d0c36)))) (q (q (q (w 0x67c1d883af0612 0x1afc3928793085e 0x1c0c38389730f06 0x21bc46a891b123a) (w 0x15c02080fd1216 0x22ac2588801029e 0x183c499892b0a0e 0x3dc041814d0fb6)) (q (w 0x23a43058939057e 0x2244136825d0586 0x2f1c61d42cf80d2 0x4ec0a488211186) (w 0x25047a588fb09a6 0x24cc48e85d90bb6 0xb5630589390c1e 0x1ab45798bc703d9))) (q (q (w 0xebc22e837b08b6 0x134c52587250c3e 0x67c7a586e312aa 0x17642ed82d51282) (w 0xaa42d285a114a2 0xafc0a687db059e 0x24ac71089331272 0xb0c474860f0c16)) (q (w 0x14c026805700b6 0x22ac48e819d029e 0x1a444880fd0a0e 0x167c258826d04ba) (w 0x22aa02bc5071156 0x3912161c5070b3e 0x8fc15442cf95fa 0x138426f807e85ab))))) (q (q (q (q (w 0x1a444880fd1216 0xd7c09a871e80ff 0x2a241848c6d0506 0x292c1d883af0552) (w 0x16842d8896b0e12 0x2c6444587710ed6 0x11fc6fb41358aea 0x230a191c0830d8a)) (q (w 0xc8c106837f06ea 0xc241a1837b0266 0x1b4c1d883af033e 0x235448d896b0dce) (w 0x9b4034889110de 0x200403f80ad00ae 0x67428388ab020e 0x38442e343238586))) (q (q (w 0x23ea1afc25f0bbe 0x2474615888d0bc6 0x4cc43788d51236 0x12fc063873287f7) (w 0x26640538122818f 0x29c19f8b3a814f 0x235448d83fb018e 0x20c0a7804110de)) (q (w 0x1dc42b8808711d2 0x224415f807f0646 0x22ac083880100d2 0x242c161819d0a0e) (w 0x482053c26d01fa 0x37dc39a803101d6 0xcfc1a1820d0d8a 0x255436887250762)))) (q (q (q (w 0xd7c053819f0dc2 0x11ac19187890f3a 0xafc03f813508de 0x242c43788d51236) (w 0x2b40ce826d01fa 0x24cc04181071002 0x23a428388ab0c1e 0xb0c0348891010e)) (q (w 0x21c474892b089e 0xc616180691122 0x29e091830f1869 0x104416781371271) (w 0x3d2c29084d511d2 0x25040af8e690672 0x14dc47d88210246 0x24742948539097e))) (q (q (w 0x20040a780691122 0x1b4428388ab020e 0x15c42938e210dc2 0xc40d189550ece) (w 0x9b407e890b0586 0x272414180f6818f 0xcfc1a18c35041a 0x2bc05383ac81d7)) (q (w 0x2244437891b01d6 0x22ac083880100d2 0x1c9437086d10a0e 0x9b401881a312aa) (w 0x113c47440a78586 0x29c39a846108de 0x15d42b88429018e 0x3f448588d51236)))))) (q (q (q (q (q (w 0xc40d189550ece 0x1a6a053c2c304da 0xf2432c89411b9a 0x1cd42da86450846) (w 0xe9c349868f0d76 0x247419c833f01d6 0x285443788d51236 0x9b401881a30dbe)) (q (w 0x242c26f84e109ba 0x24e415b82b901fa 0x2004053807f057e 0x67428388ab020e) (w 0x388403488910586 0x242c22f85e8815f 0x112c2f440c781fa 0x242c0638573084e))) (q (q (w 0x1d9c371874901fa 0x9b401881a312aa 0x29c03f82bf1272 0x141c45581071002) (w 0x1a444882c3033a 0x17ec03282a2818f 0x2cfc18089410dfe 0xdec063858f0d76)) (q (w 0x24e452780af075a 0xad415f82b9056e 0x388405384dd00fe 0xc40d189550e4a) (w 0x246c0a781071002 0x141c455886f11aa 0x1a444880fd1216 0xb0c0ce805704da)))) (q (q (q (w 0x15d43058efa8063 0x22ac083880100fe 0x67407e890b0a0e 0x68c4aa8767057a) (w 0x224401887db00f2 0x15e161826d00d2 0x159c238807f0035 0x67407e890b1236)) (q (w 0x8fc6eb8309029a 0x1b2c6db82bd1382 0x68c4aa87670dc6 0x224401887db00f2) (w 0x6e161826d00d2 0x6e00d80571271 0x30a018c9551c89 0x9143bf405780de))) (q (q (w 0x1be16a86ee80d3 0x2a6203fc1671749 0x23475540a78876 0x30e19d83ac815f) (w 0x33a2063c2810d75 0xafc4f740eb871e 0x146454c40fd8a5e 0x48e296850c8243)) (q (w 0x4d617980d906f1 0x53e0b680dd14a5 0x91622d860f19c5 0x85411c426d8af2) (w 0x76a11ccc5d18be 0xf2c2f242c38f62 0xb5603d87d8859f 0x15ea180c4330839))))) (q (q (q (q (w 0x2d1c0448cf116be 0x371c41b430f8c16 0xd9a191c7cf120e 0xc5a1afc26305c6) (w 0x120c2bf43fb8c1e 0x7742be440783c2 0xbbc345441d8ab6 0x15ec22e844a8853)) (q (w 0x3bac37185270e92 0x368221dc4030342 0x284c355444f8cda 0x126633688bc88ff) (w 0xdde78a83771169 0x1e9a258c68716b5 0xafc47344bf8376 0x281c01b80d08a33))) (q (q (w 0x159e165861c8a73 0x204a2bcc3991851 0xdec1cb83ad036a 0x171e20187448b3f) (w 0x15c218fcd11063d 0x100c5b945cb8a5a 0x177e4b681a08b9b 0x3a722f1c31b1a71)) (q (w 0xc7434945e5810e 0x21c5ef431d8d16 0x24a2f4c2bf1332 0x11c42b945ef8a5a) (w 0x82e280820a8cbb 0x37aa280c4fb140e 0x391c34786590a72 0x16ac6ec453983d2)))) (q (q (q (w 0x1a7610d8e068cfb 0x2892358ce030cbd 0x86c3048ccf1d9a 0x2a7c2be42f185e2) (w 0x1b262438a9e8d8b 0x5c628d81710a3d 0x1b465aa84ef0111 0x3bfa369c1b510c1)) (q (w 0x2ad477f46fb9ace 0x1d0c64284448dfb 0x2eb237fc109021e 0xd44759470186f6) (w 0x2eba38fc94f069a 0x21041bd81330376 0xce437f837106f2 0x1ffc38f826b0662))) (q (q (w 0xac477f46ff86a6 0x9ac1b886ff0732 0x2b72158c3310e3e 0x9dc5f88895062e) (w 0x2224349427784ea 0x43408a87428dff 0xac45f88efe8e3f 0x9d402886fc8e53)) (q (w 0x9cc36f46fd8e3e 0x6d41cc819f127a 0x23e4190881f1d66 0x301c498813302ba) (w 0x184447383790cf2 0x9d44a782b10c26 0x8bc19a88410e3e 0x9ce37e81130e52))))))) (q (q (q (q (q (q (w 0xa647598321180d 0x8bc4a782b104e6 0x1c7c13a86fb0e52 0x84410782dc84e7) (w 0xb7627886e88563 0x1bee47c81491181 0x181237ec4a71b25 0x205a352c29f0d4a)) (q (w 0x17144684729871e 0x6a398c3b50772 0x1af45a747338cda 0x11c472b81a08d7b) (w 0x10c43b1473f80f2 0x1af635e8ce88e8b 0x2ada3a8c70b091d 0xcec521476383ba))) (q (q (w 0x156c0f2857e8eff 0x37e06f8e6c8f13 0x11023d0c2791971 0x257c5c04441837e) (w 0x6fc2ae47a78596 0x211c04587df0f57 0xa9401489d518ca 0x23b449e80db06f6)) (q (w 0x1bfc12982b30c26 0x8bc30683a305ea 0x1f523d8ca4910aa 0x15763998f010aba) (w 0x20cc3e9c9f1106d 0x1f6e3bc855d0f0a 0x13bc3ed808b1cb9 0x16ac08984dd0052)))) (q (q (q (w 0x16dc139861106f6 0x184c3b987b10dfe 0xa4179827500a2 0xbd41768331042a) (w 0x1a3c6ab82ee8f63 0x27c19882ed0dfe 0x157467947db85ea 0x1f6a400c37b0abb)) (q (w 0xfdc75647b18f62 0xbd437f85bd077e 0x183419883f785da 0x45479847b18f62) (w 0x2f40c381ec8fb7 0xa7414d83750d5a 0xbb41cc80571d86 0x8c6540823080af))) (q (q (w 0x20f448281bd0ff5 0x1fd40dd8836837b 0x27b4715429b9db2 0xafc544481d875e) (w 0x2dfc0f38e129043 0x94c1fb4825985e 0x2fc14a827c9087 0x281444087c2852b)) (q (w 0x5dc44087ae8f87 0x15142ab84209093 0x15e62ab857890bb 0x33ca053c431014d) (w 0x182c780443185ea 0x23d40da80791dd6 0x1ccc781881b0faa 0x149c03982a305ae))))) (q (q (q (q (w 0x4cc0b7804b02ba 0x9bc6ba86ad0c1a 0x292410a85fb0732 0x189c16c87d485af) (w 0x1d9c4ba845d08ce 0x182c7808e4512aa 0x30146df89050bf2 0x16dc399810709de)) (q (w 0x189a16cca4f09ba 0x26ec01d85f9090a 0xee12d83f9025e 0xec16982d900e5) (w 0x21542db8a4f0d1a 0xcd417682f505ae 0xcc452487db0016 0x241201dc6090862))) (q (q (w 0x3c041ff87d50656 0x348c054805d0e66 0x1cc0f684d50042 0xdac1cb810709c6) (w 0x215403684ef04de 0x188c310860b0b6e 0x1f6c524860d180a 0xcc417a803b0dfe)) (q (w 0x17f4151402185da 0x301403686230042 0x1bfc2db885504de 0xcc452482f50076) (w 0x160a010c7db05da 0x1b60d784e30c42 0x182054ca7d16dd 0x8342b9842d0d8e)))) (q (q (q (w 0xcfc36d89d90306 0x1edc3da811d0686 0x1a6c5e98d2b1bae 0x241440d853d071e) (w 0x24bc43189110ff6 0x1b405481070e66 0x1914039827f0b6a 0x355c71f8e1d0d1e)) (q (w 0x10c402080210d1e 0x1bfc2db885504de 0x183417a82ed0076 0x863ed83311492) (w 0x206c3ea838f1bad 0x198201dc733125e 0x82036ce3f01e6 0xe3c3aa40218226))) (q (q (w 0x1a8c26a8aba8153 0x14843b68d751426 0x2c3b980550f62 0x2592079c7db02de) (w 0x1a4c3468c05183a 0x19e414c885504a6 0xbd40b7877301e6 0x29243ed800b05da)) (q (w 0xb442ae40f38662 0x9cc1bd829910aa 0xcc4524802105ea 0x9d4159811305da) (w 0x20f208ec3350fb6 0x69423287331632 0xb4434984dd1e02 0x2f94679412f84a6)))))) (q (q (q (q (q (w 0x149c78081a508ca 0xfdc14e82cd0d5a 0x2f9c099812f10aa 0xbb4159811d1a42) (w 0x2924089800b066a 0x1f6c13a82730662 0x47601082f501e6 0x14404588010ee5)) (q (w 0x44c3ed800b023a 0xa6c17a802104e6 0x12ba08ec1130c22 0x1a4c177812f898e) (w 0x3cc08e84ef0d1e 0x1cc179833105ea 0x210c15940f3820e 0xbb417a86ff0f62))) (q (q (w 0x9d401083350662 0x34c01e411d8fb6 0x301423185390d1e 0x21546ba857902ba) (w 0x44c3ed800b05da 0xf619881af1492 0x1964349825901a1 0x6bc2318d2f0a06)) (q (w 0xdd42218bb281a3 0x156c0ae86ad032e 0xbb401e80d117d2 0x6bc08980210fb6) (w 0x224c2c1403d8662 0x65c0358063180a 0x352069c15d185e 0x34c2318d2f0a06)))) (q (q (q (w 0x6bc52485bb04b2 0xbd401e86ff07ee 0x8408987db05da 0x41c14d403d8662) (w 0x2f1a01ec113007a 0x65c267812b1c66 0x1852069ca490326 0x9e454c40d597d2)) (q (w 0x60e219843f0c2a 0x60c35685f30c29 0x3b1440d4183980a 0x1ccc78188f5107a) (w 0x6967808c91034a 0x3cc12dc2a50c29 0x2fc0d2427f8042 0x17cc721885485a7))) (q (q (w 0x1a4c356827f1822 0xbb40c1868f0cb2 0x8452480f3054a 0xb5e19882f50fb6) (w 0xb4a090c2790241 0xb4e349825304b2 0xbb442a8d4300ad 0x215415182df020e)) (q (w 0x12c2b1843905a6 0x2c1ba805102de 0x1a7c09086930cb2 0xb5c52481830d1e) (w 0x8407982a501aa 0x1f6c08982ed0662 0x2b440d2405785ea 0x16ec12c83c91426))))) (q (q (q (q (w 0x14c1b78d7504a6 0xb5c34f812100ae 0x60c34786930cb2 0x29243ed82f501aa) (w 0x3cc08982a50662 0x1341ba40578042 0x20cc0e489c881ab 0xec3e988408307)) (q (w 0x324454e818309ba 0x181c05f83c31502 0x85412985bb04b2 0x2a642ec862507ee) (w 0xdd402880590096 0x16ac13f827917d2 0xbb417a80570dfe 0x44c1988a490fb6))) (q (q (w 0xee01e802101e6 0x186c02bce6b075d 0x1b8c4aa8a4b0e4a 0x23b40e48b848307) (w 0x60e0c18e4511ce 0x4ec758852311b5 0x67c722881311da 0x187c22e8b54834b)) (q (w 0x2554525872500ae 0x15e0c181a50dc6 0xb3a0c1c2bf1279 0x1d245aa84db08ba) (w 0x15c28c8e450dc6 0x1a3c6ab86ff0b56 0x356454c405789de 0x17643c282790a46)))) (q (q (q (w 0x211c1c782bf170a 0x3cc02b8841100e 0x38fc6ab803d0042 0x44c01d84ef0d1e) (w 0xcc417a82ed0fb6 0x13440ae8e28807b 0x1a3c3308e3f007a 0xec3ed833109de)) (q (w 0x18520d2c2d7007b 0x13fc347869f0242 0xf40d2855b140e 0x843ed82f50076) (w 0xa941988a490226 0x2a6430a403b81e6 0x1a3c6028433087e 0x185201eca49183a))) (q (q (w 0x4bc34741a597ba 0x2a2c1fb41c99536 0xcc417680210076 0xf242098a9884ff) (w 0x1a84151c5bb0c2a 0xbd413f8d750cb2 0xa9452480210fb6 0xec1b5836901e6)) (q (w 0x9fe19886930d1e 0x21044198e67106d 0x207c75e88f8859f 0x3af446d42d39212) (w 0xb4c70b881311ba 0x201c07e883485a7 0x138c1698841106e 0x6941bd827f09ba)))))))) (q (q (q (q (q (q (q (w 0xa9401d8369007a 0x1f6c010811301e6 0xb3a07ec2f50662 0x3c0213fc8371a0e) (w 0x236c46e852d1b56 0x9fc77f8e1711da 0x1854053848e84ff 0x6bc3bc8063018a)) (q (w 0x16ac12c825304fe 0xe6c6b286ff0b76 0x292417681a501fa 0xda41b5803d06f6) (w 0x44c07982a50076 0xbd419887db0042 0xf40d7857c814f 0x3cc152803b06d2))) (q (q (w 0xbd405384ef0042 0x14d45ce40c58662 0x201c423883519d2 0x1a3c32280571082) (w 0x314277870b09de 0x355c28f866106f6 0x29c17684ef0d1e 0x3cc1528369007a)) (q (w 0xcc43ed80210226 0xf601d836b05ea 0x1a3a02bc4f91d21 0xa8c34940c589de) (w 0x15c06286a109de 0xdac053803d1aea 0x3cc152803b06d2 0x1f6c19882f51492)))) (q (q (q (w 0x341c41b403b8042 0x391451b8dac807b 0x20d415f881c814f 0x3ce4208837108e) (w 0x2ea07ec2db1205 0x3594031825904a6 0x6bc271877902ba 0x34ec48441a58b2e)) (q (w 0x2ec3bc427f94f2 0x57452642a3835e 0x38fc2be42cf82de 0xa8c169c0c509de) (w 0xbd437f825904a6 0x13402981af0226 0x29243ed826f10aa 0x138a151c2ed0662))) (q (q (w 0xa8c06980d181a2 0xdbc137804d10aa 0x44c3ed82ed05e6 0x13619881af1492) (w 0xdd40ae87c309c5 0xcc416940d3835e 0x64c095868e8547 0x1de40ae806300da)) (q (w 0x34c151829b09c6 0xec08987db009a 0x1360d783311492 0xa8c3bc808d0349) (w 0xcc417682f50dfe 0x6bc01d81130fb6 0x35d2036c04d06d2 0xbb4036839b01a2))))) (q (q (q (q (w 0xcc452481130fb6 0x9b2026c04d06d6 0x16ec1f68d75134e 0xd542bd869f140e) (w 0x15c3e1869302ee 0x15e52480c509de 0x16ec1f682451ae9 0x2f92036ca491ade)) (q (w 0x3984399883d1302 0x20f40a687d481a3 0x4cc1ba825d0e66 0x9645688a8101a2) (w 0x1b468583c904a6 0x1a4c524861300e6 0x1b6293868f0cb2 0x346005816f1e31))) (q (q (w 0x4ec09981971035 0x3cdc482873f03de 0x2c0c41e88f50faa 0x1ccc77f82530886) (w 0x2f4468583c908a6 0x1cc0058d43167a 0x34408385d90c26 0x1a4c32c806d0d5a)) (q (w 0x15c0268a490d1e 0xbd417683310042 0xbcc3ed81130076 0x135c2e0845a80af) (w 0x15c60283bd081a 0xcc43ed803b1492 0x17421e845a80af 0x1b6602840d09ae)))) (q (q (q (w 0x1ccc41e8dd70fa9 0x103402e806701a7 0x1a4c3d785bb0792 0x184c039837b00da) (w 0xda41b58a491aea 0x84089803b00ae 0x15e17a83310fb6 0x1cc036c37b01a5)) (q (w 0x14c046809f06ea 0x1f6c17a805700a2 0x1b202bc1130076 0x14c1ba808d05ea) (w 0x44c03987db00a2 0x1b602b811d0076 0x30ac02e841511e9 0x1bbc106806304ba))) (q (q (w 0xe2c1c681330faa 0x67c22080831036 0x1b9c71380eb075e 0x186c3ce896b0e12) (w 0x218c48882bf0bb6 0x3c0c497883d119e 0xfdc11d87331dfe 0x16ac02687db064a)) (q (w 0x1cc17683310dfe 0xec30782f50226 0x1b40108057023a 0x2c03283f48043) (w 0x13629685cc8077 0x1f3c4a389611c45 0x11a42264057833a 0x186c1f0806880cb)))))) (q (q (q (q (q (w 0x1f7c0a6884680db 0x18bc71540839dfa 0x28cc50a83631e5a 0x268c0a486df13f2) (w 0x15140b940d38a5a 0x1ac43568b770cae 0x77c0f2826f052e 0x189c3438a971a3e)) (q (w 0x18fc6b382971d86 0x47617a821516b6 0xa6431386871a3d 0x2d6c08e829f0732) (w 0x47617a863f042a 0x95c68f86a10c4d 0x4ae31f824f06a2 0x181468084ef19e1))) (q (q (w 0x7dc12686270d42 0x28946c1812b17e2 0x18341788609023a 0x333c4348aad0c7e) (w 0x47630588e105ea 0x289455f8df50f45 0x347c2bc8af48257 0x8545ad8689152e)) (q (w 0x4745f585810256 0x238431f8869155a 0x18343058ccf05e2 0x6208ec2f50c12) (w 0x17ec3568b770a2e 0x842095cadd0732 0x333c32b8189022a 0xe5c7718a548327)))) (q (q (q (w 0x1fc40ea819306f6 0x4ac4768d1f06a6 0xbc410a8b5b0672 0x182c08e88dd0c1a) (w 0xbd4667863f0c8a 0x3a8426a8a4e823b 0x1834178811d1b06 0x4763058ccf15ba)) (q (w 0x4ae09a82931a89 0x20d44038e0d108d 0x1c9439389550342 0x35140fe4193875a) (w 0x3b6441b41a59ace 0x370c56e40f381e6 0x4409a80dd0256 0x3a2c19c8d6883bf))) (q (q (w 0x383439288db0b3e 0x6d40cf86df12aa 0xdec40988ed1066 0xbd41cb8a910266) (w 0x29ca0f7c21b0732 0x5dc16780f317ca 0x64c22d845d1326 0x5bc02c805109b2)) (q (w 0xd4c23181150422 0x21a46a383390c8a 0xc5c5ad8add0c7e 0x7bc309860f00e6) (w 0x87410a837b03be 0xbd41cb8a910266 0x3ce089821b0732 0xc8418a8cc1046d))))) (q (q (q (q (w 0x183c0fc4193842e 0x7be110831700e6 0x2a043e78e2d106d 0x185422d899302ee) (w 0x2ac7a385d700e6 0x4f426c859b0d42 0x12b40f78add0c7e 0x16402883a508c6)) (q (w 0x474079837b02ba 0x4cc17a81930226 0x1ca0f7c10706da 0x1f9c30981bb03e2) (w 0x7bc3a1873910ae 0x77c08e8133020e 0x29d20f7c11306f6 0x88c5f883510156))) (q (q (w 0x2a044b08a611316 0x136422d899302ee 0x21a42cd8d81020e 0x1cc30a8add0c7e) (w 0x16c5908275062e 0x2ad412e81fd00a6 0x3cc1bd81df03de 0xbd40c98113023a)) (q (w 0x4540d240f3822a 0x12c2079c0f30312 0x196423f41938b76 0x8419b41ef877e) (w 0x3460688e5883e3 0x7de119835103e1 0x138a0fcc07b0fb9 0x70c48742339cd2)))) (q (q (q (w 0x93e327863c8477 0x31e2129c60d05e1 0x6240d240b7816e 0x7be1e381ee834b) (w 0x35b212cca3b0ded 0x440a7426d877e 0x9be0f482dc829f 0xea149c1bb0efd)) (q (w 0x36e4282403b842a 0xb4e5108ce08547 0x3c2216bc19d1ddd 0xefc32a42d9833a) (w 0x95e12b82a085b7 0x29da0fac1f504cd 0xefc3a842678a06 0xb762348c968543))) (q (q (w 0x48216fcdb914c9 0x164c204412197d2 0x78426b86e885db 0xbc623e809708b6) (w 0xb6a01cc6750071 0x6fc02242db878e 0xbce1a68c0e808b 0xb72150c3c30541)) (q (w 0x1e8409042dd80fa 0xaf44af81a08243 0x13dc6af432180f2 0x53615e814c86ab) (w 0xda61cc83951aa5 0x68a1b6c16f0889 0x14c439a411f823e 0x6435343f58a66))))))) (q (q (q (q (q (q (w 0xfde2cd8599123a 0x1194204c5db17fd 0x10b610e8a948827 0x842218cc830c81) (w 0x241221ec115021a 0x223c4d2443f9d26 0x19ac3f544438706 0x52445944459006)) (q (w 0x34f223fc83311b6 0xbe432144858292 0x344c47f448f8956 0x1cf4338884e8963) (w 0x13461388316899f 0x13e636f87831a7d 0x13fe6f7829f1669 0x141609981e31d11))) (q (q (w 0x200a149c2930fe9 0xb2c3df451992ce 0xa4c44f45239082 0x14c66d988368527) (w 0x239a299c52d11d9 0x231a29cc841010e 0x157651e880f071e 0x912299c53311b5)) (q (w 0x27ac26d40df81be 0x17061c18b308b3f 0x11f41788c8d0dd1 0x10645ed42f199b2) (w 0x17e654a86928b9b 0x230219ec4c90679 0x80432145fd88ca 0x106428f8c6501b2)))) (q (q (q (w 0x181679d84a7005a 0x15c42ba84611b99 0x301477c89528c0f 0x31a418b8605081e) (w 0x164099836305c6 0x129c4898f3b0a3e 0x254c6028d5e8c43 0x106406d8ef903fe)) (q (w 0xd8c0998a8715b2 0x18f4320831705c6 0x1884293869b0c8a 0x28544fc8913094e) (w 0x11c14081f48c43 0x7d2023c36306c2 0x2112003c587000e 0x44c0fac7e3068e))) (q (q (w 0x44c6b84623820e 0x6061ef81808c4b 0x9f60c4827d1acd 0x20921efc1611385) (w 0xeaa244cdf50912 0x1ecc4b58a4b0f1e 0x123415043ab8f6e 0x3494549847d0906)) (q (w 0x12ac68c42a196fe 0x74431242f785ee 0x1efc13182bd14c2 0x1d4050803300e6) (w 0x1a6c20088468c5f 0xba41028307108a 0xb8c06480090e1a 0x1c5c50a836106ca))))) (q (q (q (q (w 0x262c3928727003a 0x98c15e83af14c2 0x20fc31488271062 0x211c305871c8013) (w 0x20ec54f8a07185e 0x7ac2ad8846840b 0x183c00481070706 0xcc05087bf00e6)) (q (w 0x111c079882f064a 0x45439c80410a4e 0x211a004c1af021a 0x3a1c6068339130a) (w 0x3cc41782bf1332 0x14343b0896b19ea 0x116c24b883507fe 0x149c22384db128a))) (q (q (w 0x182c420861300e6 0xce2c081af107a 0xf4c10280f319e9 0x183c039883d0066) (w 0x20ec0bb84470c26 0x20bc2ae862e8067 0x20fc22380f305ee 0x30bc503860f195a)) (q (w 0x28641d8a9f0032 0x3a1c277826d0065 0x19c4004882c8067 0xef423b883d1a4a) (w 0x2641d80330142 0xce432281af1a55 0x3a1c349868b1a4a 0x13b46d38da5100e)))) (q (q (q (w 0x2a7c2a18547108e 0x20ec00480190a8a 0xd4c69740098a4e 0x13bc4e880888067) (w 0x20ec2bb830e8143 0x24743883b0142 0x6d440c40a199e6 0xfb45e842059076)) (q (w 0x334c2a9821d140e 0x31342a28299053a 0xec43ac8af684db 0x1ccc780881b107a) (w 0x20f451f8e1685d3 0x1cc3998f011dfe 0x182479386110242 0xc1e2a285570ab6))) (q (q (w 0x3c0a200c73311e9 0x156c293830705d2 0xc72174c5450802 0x6bc17489cb0226) (w 0xfa419c83d30b02 0x9b45e88693140e 0x87410a82b519a6 0x154c1488299053a)) (q (w 0x3c72136cc4d0a8a 0x2d403285ab005e 0x292c36587491bb2 0x203a017c2cb08d2) (w 0x361c45a813b1b32 0xba63278ace816b 0x1f12183c1bf0f4d 0x3a3c44e431d837e)))))) (q (q (q (q (q (w 0x15de174855489db 0xef41df85890c69 0x18be19c8bae8b13 0x11a42b34655866e) (w 0x196601083708acf 0x19861cc86ad052e 0xb426d845307b1 0x1e6453885890af6)) (q (w 0x3044573821b0cc2 0x1ab414b83710bf6 0x44c06f44538732 0x12bc10e859f09ae) (w 0x31541ba83710aa6 0x156c2a282970732 0x154c10e817708a6 0x4bc2cf40df88a6))) (q (q (w 0x197c354842d0256 0x15e410e821b01be 0x37e22985450732 0x17d413881211e4d) (w 0x114c2a283990af2 0x185413586588243 0x4841cc821b0cbe 0x6ac159412b81be)) (q (w 0x31540b98615066a 0xaca0b9c37506e2 0x1441b88615066a 0xa7414b817306ea) (w 0x151409080df0256 0x37e1cc84530ab6 0x154c5038aad19d5 0x35342fd842d04da)))) (q (q (q (w 0x15e410e845301be 0x40c54b40df8732 0xa5c0fe8cd31ad2 0x37c6b3818903be) (w 0x13742e540df8732 0x15cc0c085708243 0x1c943b383af075a 0xe0436f89550db2)) (q (w 0x5ce54380188257 0x17120c0c62910d9 0x187a0d5c4250856 0x9b61f183e50d9a) (w 0xba46dc831b0aa9 0x12fa14bcdef130a 0x38c347429d8292 0x1f840e787f481c7))) (q (q (w 0x10960e3881687cb 0xa5a216c20b153d 0xcf4241445389fe 0x72c3fd87d50416) (w 0xcf630b8913038e 0x1f441e80430fa9 0x183c4934043810e 0x206c497838f0eaa)) (q (w 0x244c54a8581035e 0x12fc3058928897f 0x1504293891302ee 0x12fe2a385450a86) (w 0x1f540f08e451079 0x1c943958955005e 0x24bc2c081af01d6 0x244c54a80431036))))) (q (q (q (q (w 0x3ac3a9868a805f 0x149c017833d07e6 0x206c2a2892f071e 0x2a5425f88e30a8e) (w 0xbe4898a9f0a86 0x27942da81af1649 0x2a541c7802f1252 0x150c54f892f1036)) (q (w 0x149c48985450a8e 0x10e18e882c805f 0x124462d84390a35 0x389a075cda7094e) (w 0x3c7c14a41e180f2 0x24bc1c7881a852b 0xcf619c81f0863b 0x241445e8a7b125d))) (q (q (w 0xb82248c8cf1222 0x340c60444bf8c16 0xeb415a8e8c89af 0x41c23145538762) (w 0x162610586c48af3 0x157205bc1d5016d 0xb22cfc37b06ea 0x199c41145c59de2)) (q (w 0x26644ed8d288c2b 0x197e5d388408cb3 0x9fa330c32512a5 0xab2335c45d16aa) (w 0x19e6160861f1b62 0x44405181d3002d 0xf8c30f41d38216 0x37c2346c2c10cf2)))) (q (q (q (w 0x333c2dc469f8706 0x13bc2c046a9894e 0xc4c31087688d63 0xc941ae86a88c43) (w 0x1a3a354c66f0036 0x182c00c44318862 0x19bc00d86a90d8b 0x128c32884308d53)) (q (w 0x27cc1c181d88d9b 0x3a7c29684030a1a 0x38c24b84a70c8a 0x18246678d9d0b72) (w 0x19bc00d8453125e 0x241430588e306ba 0xc944a986a916aa 0x3d8c62341d98ce2))) (q (q (w 0x129c74f852d0806 0x137430588e3092e 0x13a40d3892f09ee 0x13cc354866f0036) (w 0x18246ce867112a6 0x6c66785b9064a 0x1b6e192835d0cde 0x2412377cf631209)) (q (w 0x254c3548b550db6 0x7660ec8671064a 0x2d1a36dc3251ec5 0x2ab424386f78946) (w 0x13a437b46ff89de 0x368c5a346f7877e 0x183464380728e13 0x75c2b9877112d6))))))))) (q (q (q (q (q (q (q (q (w 0x1aa4229892f0a5a 0x39c437f890508ba 0x254c30586f717f6 0x244c0ec866f0036) (w 0x30a385c671064a 0x1dc44b580c38706 0x1b6c49785750e1b 0x13cc27b81a71dba)) (q (w 0x1174354870b09ba 0x244c0ec86ff120a 0x254c30586f70ce2 0x69e192866f0036) (w 0x2fec0d380eb1d3d 0x182c0ec86ff0dee 0xc9433889531226 0x146a075c66f0036))) (q (q (w 0x69e3848951131a 0x149c2a786210add 0x1dd4207892f1e76 0x119448984dd180a) (w 0x3ac64c867111c6 0x254c25385b9062e 0xc94337801b06ba 0x24c1ff8b1083b3)) (q (w 0x3ec0ad81bd02e6 0x15ac2e6873d0216 0xf2c29383bd146a 0x357c3028b4705de) (w 0x119418b81d9128a 0x32641ae88e30b72 0xc94253895301d6 0x19c4482866f0036)))) (q (q (q (w 0x129c1fd85b8837b 0xc941ae81bd03b3 0x2fd20dec66f0036 0x254c0de86f707f6) (w 0x6f6337801b064a 0x151c0d78d2b1035 0x18142c083390a4e 0xc5c0d38bef125e)) (q (w 0x7641e486450c9e 0x2e5416d84310b72 0x6c25381bd09de 0x254c075835d0cde) (w 0x69e3388913064a 0x206c18985351751 0x11441e41bd86ba 0x1a2c32281bd0ec6))) (q (q (w 0x32646b783f30672 0x24bc4718e9f01d6 0x39c4384849708a6 0x69c00c8b550906) (w 0x19bc00d89530dee 0x76619286711226 0x20f476e83830539 0x19140de81dd03ca)) (q (w 0x1c2424b81d916a2 0x244c0758b550afa 0x64229892f1d3e 0x254c337801b034e) (w 0x3d8a0dec671064a 0x6f44828e930202 0x11a0ecc671064a 0x33a454182c9064e))))) (q (q (q (q (w 0xe0c4ee83ad182e 0x19c448880eb1932 0xc940d38e9f0a5a 0x1da44b586c1142a) (w 0x76404980478ee2 0x6f448284650a5a 0x3ac64c8453125e 0x6433888e31d3e)) (q (w 0x19bc00d8953034e 0x30c76e41bd864a 0x15bc3b8896b09ee 0x13740d38e9f0a5a) (w 0x238c0758c9908ca 0x254c0de84ef120a 0x1bba061c671064a 0x254c27b867109de))) (q (q (w 0x178c17d41d9864a 0xc5c2d5824f0c7e 0x193c2ec85f313e2 0x30c6588b351bde) (w 0x13bc602890503b2 0x238c00c81bd09ba 0x32641ae866f0036 0x244c192895301d6)) (q (w 0x1dba061c1a70ce2 0x193c127863f0956 0x30c1ae83fb037b 0xc944a9866f0036) (w 0x37bc5e38a5c853b 0x244c27984e9053a 0x6c32781a70ce2 0x15b419289530cde)))) (q (q (q (w 0x38e1fd80e2853b 0x193c061835d053a 0xc944a9866f0036 0xbee27780e2853b) (w 0x6c327829d120a 0x19c44a9835d0cde 0x258a14ec0c3064a 0x20f474981490d3e)) (q (w 0x24bc19281a71d3e 0x6a189c671053a 0x254c1ae866f01c6 0x3b72071c0c3064a) (w 0x13dc0ec85710e1a 0x241429680e309ba 0xd74337801b05f6 0xc940d38e9f12a6))) (q (q (w 0x19c414e892f0186 0x1edc4b58c0881c7 0x149c0d783390d2e 0x244c6f385810d26) (w 0x19c414e892f0186 0x254c07186510c8a 0xbee337801b064a 0x19c414e8c09125d)) (q (w 0x40436d43278672 0x254c34983270626 0x14b434b87b712d6 0x69c74f82fb120a) (w 0x24bc0718645064a 0x367217dc671053a 0xbec189c5db0c1e 0x24bc06180eb1932)))))) (q (q (q (q (q (w 0xbee1928671053a 0x2e14193c2bf0ba9 0xc4c19289531932 0x30c0758c990706) (w 0x1a1c338829d125e 0x38c192895305f6 0x1174023857285f7 0xbec0bb89050a5a)) (q (w 0x6c4a980e30ca2 0x3a7c06189130cde 0xa744978325034e 0x241473881d70ce2) (w 0x244c17d81771326 0x38c32880c30ce2 0x19bc00d832512a6 0x24141c18dca808f))) (q (q (w 0x11c26e84ef03b2 0xa7449780e30c8a 0x19c44a981a71d3e 0x2e9c3dd4047864a) (w 0x38e0de8dee8187 0x1cdc3918a7b0f21 0x15ca0d3ca010e86 0xe6c6b341bd8e2a)) (q (w 0xa760f382a083b3 0x334475848511f9 0x90c2c3861318d2 0x98453482e30606) (w 0xd941b183af075a 0x25544fc8a330e4a 0xc9449f891f0dbe 0x24d41ae8845062e)))) (q (q (q (w 0x38844228629033e 0x23ac14e81f8819b 0x208c1448613121a 0x2db20fcc9210702) (w 0x23f42538ac71cd2 0x4cc09c81491046 0x1f742ec85668543 0x292c2ad829d0d5a)) (q (w 0x1b8c48688eb1276 0x68414486130c1a 0xdec422892103f2 0xe0c4a183811046) (w 0xc5c15080cd022a 0x1b2469240cd908a 0x26c454f41f98c96 0x2eea144cded0a86))) (q (q (w 0xa862fd86270d0e 0x147c1ff85271461 0x39e428d42fb8a4a 0x21c44aa83ff0ece) (w 0xbee17d81330342 0xff2189c42b132d 0x19a440141b98372 0x1cac33b8ca087fb)) (q (w 0xdac356442b8d32 0x10c6277851886d7 0x33c4255c4a30e11 0x1ccc274ca7d0af6) (w 0x153e3fd84310ff2 0x18941ac860904ad 0x1fa473e8e4484af 0x1f840d787f10c1a))))) (q (q (q (q (w 0xce412b80190a8e 0x121c34585f90ca6 0xef42da886d13ca 0x10c43fc854f0112) (w 0x95e3058519100a 0x95c27485450d89 0x1fea12bc4310ff2 0x95e12b84878e66)) (q (w 0x153e76d81130fd5 0x346a2b3cda7153d 0xe9c3f0861f0ab6 0x95c3ff84310702) (w 0x1eec3fc829c8adb 0x153c23187e3037e 0x1f8c4b187f28adf 0x25542b787ed0a9e))) (q (q (w 0x2a7c5bd819e8aeb 0x25542ba84a71106 0x153c3f184310ff2 0x200a2bac56f090e) (w 0xce44c2856d0b5a 0x303467483b1100a 0xafc2ba87250f26 0x1ffc243856f0fda)) (q (w 0x17543fd843104ae 0x15d664186928adb 0x22400c8da518d2 0x117424180c28b0f) (w 0x30e229857b100a 0x18443fe83170b0e 0x15b43f88e4500e6 0x2554334880305b6)))) (q (q (q (w 0x1fb42a787e30ff2 0x10c412b87ff0ade 0x30a2c3c4870ff6 0x1ffc21887f905b6) (w 0x15bc24387ed04ae 0x1eea061c7fb07fa 0x20142418383060e 0x146416d845316aa)) (q (w 0x1ff430287f30292 0x1ffc21887f90186 0x1fb42a787e304ae 0x30e2b687f1090e) (w 0x5fc32484c10c99 0x3034604869b0272 0x151c40287e10aba 0x22400c83db0a8a))) (q (q (w 0x1eb42b680c30a4e 0x15bc2c387250dae 0x1f943f684870c52 0x10c43fc87f70fde) (w 0x153c3f182570ffe 0x33a44eb87fc8113 0x255450a87251506 0x151c231819f0dbe)) (q (w 0x153c3f182570ffe 0x3cc76e40c38a4e 0xff600c844702ff 0x30e40280890186) (w 0x121a260c5070fd5 0x151c1fe40c38186 0xdb43f343fd8112 0x141e6af810d05ea))))))) (q (q (q (q (q (q (w 0x337411e8b5d029d 0x1fc405380730a0e 0x2a1c1e583d307fe 0x1fcc4a284a7153e) (w 0x1fe43f084630276 0x4cc044854f0fc6 0x30c24383fd0862 0xe3c1fe87e08187)) (q (w 0x30e24388050186 0x2c62c860f10b9 0x356c079811703d6 0x642238477110a) (w 0x156c5038545090e 0x10c43fc80c30aae 0x1112061c0890a9e 0x53e21880c308a6))) (q (q (w 0x1ab42fb85cf1765 0x120c0f5839b03b2 0x1fe40a782f5095a 0x15ec044854f04ae) (w 0x53e06184310afa 0x2fa408a810d0fcd 0xe6c35685f70c06 0x95c3fc848303d6)) (q (w 0x10c42be857b0a9e 0xff604480df0186 0x95c1fe87af1c41 0x53c260814f0862) (w 0x11f42558482829f 0x30c218857b0ff2 0xb743a68f0c87fb 0x18443f487fb03c2)))) (q (q (q (w 0x1f8c1fe87bb00f6 0x117412b87ff0a9e 0x15ec0bf857d035e 0x78604484310186) (w 0xffc2018d610fe5 0x7ac165807b17fa 0x1ff42ed83fd0f76 0x95c3ff817f03c2)) (q (w 0x2014044854f0fc6 0x53c2bd845d0afa 0x22624384310186 0x30e1d783ab0855) (w 0x184c1108c9f0031 0x5fe2b38018829f 0x10e4449855f0925 0x14a42958a1e83c3))) (q (q (w 0x43c084855884af 0x1fd476c83e51dba 0x1b341e443ab82a2 0x31ec00d43e5980a) (w 0x10ae634801a87fb 0x226a218c6eb0035 0x147a222c7c500f6 0x2b8c0bd44778a8a)) (q (w 0x124e321801a890f 0xb961c282e506c5 0xe1600c8da5153d 0x12ae5248c051c69) (w 0xd6a260c0f30e65 0x6427d4507820e 0x146627886e90b12 0x118c00f8205035e))))) (q (q (q (q (w 0x74432f420589c6 0x1f8c42387bf105e 0x1efc0dd87ba8a9f 0x7440df87e28ab3) (w 0xe0c1b145598ab2 0xb844a9455f8292 0x17fc03e8d848adb 0x161e68688448adf)) (q (w 0x6a253c4a70035 0x18f400d45898c7e 0x173e320801a8b73 0x6a2f1c9ad0035) (w 0x18a425745f78c6e 0x17fe327801a895f 0x6a251c4a30035 0x18e400d44a5894a))) (q (q (w 0xbd617a801a8c43 0x6a31bc6510035 0x2a1c00d42f985f2 0x162e314858a8c73) (w 0x6a31ecadd0035 0x2db400d463f958e 0x190e59a801a8c83 0x6a324cb690035)) (q (w 0x18a45e8464d972a 0x1946404801a8c9f 0x6a329c8690035 0x251400d465f97ea) (w 0x1a1e3ba801a8cef 0x13aa34fc6291825 0x306c00d44eb8c52 0x1ab6425801a8d53)))) (q (q (q (w 0x6a261c4c30035 0x18a426946c59106 0x1b26405801a89a7 0x6a366cc6f0035) (w 0x4f400d46d798d6 0x1b6e629801a827b 0x6a17ec62905f9 0x18a415146e998a2)) (q (w 0x1bae3148cba8547 0x6a265c6290995 0x28b400d46638cc6 0x1c2e6a3801a8ddf) (w 0x6a386cd1f0035 0x327c00d47159abe 0x1cce6b4801a8e3b 0x6a39bcb0d0035))) (q (q (w 0x2fc400d473f9ace 0x1d4e680801a8ea3 0x6a3acccd30035 0x35ec00d47639aee) (w 0x1dce6d3801a8edf 0x6a3bac6291531 0x261400d477f9bde 0x17c62f8801a8f1f)) (q (w 0x388218cc6290631 0x18a478047998c52 0x1e9e75b801a8f47 0x1e5a17fc62905fd) (w 0xb6c00d47978c52 0x195e32b801a85b7 0x6a3d8cc3f0035 0x261c00d44ad895a)))))) (q (q (q (q (q (w 0x1f0e7a3801a8f67 0x6a133c2670035 0x18a404740e181c2 0x6600c801a811f) (w 0x6a240c4810035 0x62400d47d39e76 0x12ce259801a8313 0x6a16fc62905bd)) (q (w 0x1dc00d463b8c76 0x1f6e55a801a80ef 0x6a3f0c62919fd 0x28d400d424f849e) (w 0x1fb6785801a8fd3 0x6a13bc2770035 0x3cc00d425384a6 0x47608e801a81e7))) (q (q (w 0x6a0e4c6290391 0xd5400d41a5834a 0x77e0ef801a86ab 0x4ba3feca230035) (w 0x2fcc00d412f8c52 0x26004801a9003 0x6a27fc4ff0035 0x155400d4297852e)) (q (w 0x15de2bb801a8aab 0x6a302c6050035 0x9f400d417382e6 0x1006314840084fb) (w 0x6a174c2e90035 0xbdc00d45cd8b9a 0x123e247801a85ef 0x6a221c4430035)))) (q (q (q (w 0x76400d40e381c6 0x336066801a83b3 0x6a37fc6ff0035 0x2fb400d445388a6) (w 0x17162e2801a9007 0x6a239c4730035 0x13a400d46f78dee 0x159e2b3801a89d3)) (q (w 0x6a0a7c14f0035 0x18a40f0417f82fe 0xf961f2801a83c3 0x6a1c2c3850035) (w 0x81400d45198a32 0x6e36a801a840b 0x2302216c42d09f5 0x19c46244629933a))) (q (q (w 0x59c0ce873d1a2e 0x294a36ac11102c6 0x13743484807894e 0x19c4085873c8d23) (w 0x44c42748098222 0x202608888090216 0x63c11c86a3029d 0x26c08884a714d6)) (q (w 0xde408982fd0de6 0x1b54404827506ea 0x32642ed8a5a829f 0x6bc15a8d9d1962) (w 0x13746e58c948d47 0x3a7c60386930c8a 0xacc62789531962 0xf1400982490d46))))) (q (q (q (q (w 0x184c306841b04fe 0x7740c5839700ba 0x6bc04d82391b52 0xde40a78c390de6) (w 0x184413a837506f6 0x44436a88090226 0x9243f689528317 0x184c1fb82210026)) (q (w 0x26c0a78c3905fa 0xdd40c583990226 0x26e36a880904ea 0x53e16882cd0025) (w 0x18720c5cc210f51 0x85c179406d80da 0x9260ea83aa8473 0x444792427f9b2e))) (q (q (w 0xbce2328b1285a3 0x270a047c4ef011d 0x20320abc1dd02ae 0x19a445242fd838e) (w 0x1a8e080811a8837 0x40445185010235 0x46c17e87ea8237 0x106e20d88ac85fb)) (q (w 0x228c0ea889f0912 0xbf408d87eb035e 0x107217ec0430237 0x74444f87eb09e2) (w 0x46c3e282fd03ae 0x46e08d87c5173e 0x2de424682e10835 0x13ec10584c9099a)))) (q (q (q (w 0x228c0e7889f035e 0x71c3f581cb0f8a 0x13c4668420b901a 0x227c21681af0416) (w 0x228c0e587c5039e 0x46c40681c70fd6 0x228c6e986a28237 0xa641d141c78236)) (q (w 0x71c08080428397 0x71e281801a8087 0xa720e7c2e30b9d 0x46e08d820b9146) (w 0x1fac08d81d10f89 0x1a7c665411b8086 0xe8e24b85b885fb 0x1fac08d81d5113d))) (q (q (w 0x79c6ea40438086 0x132627789528237 0x13242be8df30031 0x228c0ee895302ae) (w 0x23c20e82fc899b 0x7744a98df5099a 0x322c2be408f9146 0x30341c18bb885fb)) (q (w 0x19142ff88af0bb6 0x258c44e441d8086 0xb6c4aa8de70a8e 0xb2c606872509de) (w 0x23c41680431146 0x22a410587c51686 0x156c4248b54899b 0x225c45184cd115e)))))))) (q (q (q (q (q (q (w 0x1dfc1bd87aa899b 0xffc29044fb8ab6 0x28bc44e844b0a8e 0xc1c39281330292) (w 0x20b40218383181a 0x1a8e1658469011e 0x20b435184fb115d 0x82c3e28b43011e)) (q (w 0x23c416820b088a 0x225c45484cd1136 0x13362a38018888b 0x13ee45184ef09d2) (w 0x111430584451686 0x13c42be444592a6 0x2d0c6f984cc8d47 0x13bc2be46d59146))) (q (q (w 0x254a36ac9530daa 0x13ee3058b4309f6 0x228c27782db1bcd 0x1bce5a1895309f6) (w 0x63c0c389950299 0x23c41680430de6 0x21ec36a820b0f8a 0x254a0c3c4450c26)) (q (w 0x2a8c5f044458bfe 0x2c439287930762 0x20b4021895309de 0x61c44d82cb011e) (w 0x82c3e284fb1152 0x61e222871c811f 0x19843ac83991179 0x3ac338866f0bf6)))) (q (q (q (w 0x82e2458b2681d7 0x70400b44458b6a 0x183c00c41c190be 0x2bcc1fc84da8917) (w 0x42c63143f9817a 0xeac0ea842489f7 0x8ce23b8232884b 0x11de67482bf1c99)) (q (w 0x36e36680db0855 0x228c366cc0512a5 0x2fa36ac4a715b2 0x119c45487c51c9e) (w 0x15ca379c8a308ca 0x1ea602186f31622 0x19042fc83391a55 0x23c2a2880d115e))) (q (q (w 0x15402787a9113e 0x213c1e583ef1136 0x1b5438a86770d8a 0xf2429383ff0ee6) (w 0x18fc28f863915b2 0x1b5c25380430ede 0x10ac17c871d0c8a 0x18fe451831701b6)) (q (w 0x150c21a836b15b1 0x129c2778a930c82 0x329a1b5c4c30856 0x20b40c388af12f2) (w 0x147c535880d0266 0x1374253804319fa 0x36c33b836b113e 0x358c31f41879146))))) (q (q (q (q (w 0x2b646028715109e 0x36c21582f9094e 0x2b5444f42f99146 0x20b438a84dd06d6) (w 0x10c0b7816b0dd2 0x10d629388a301b6 0x10d217cc2f90835 0x2c4a17cc2f90266)) (q (w 0x226c44f84370de6 0x130c1b5898d0792 0xf541eb802709ba 0xf2c37480290e2a) (w 0x147c0c383ff02de 0x1b5c06d82f90fa6 0x129c45180430856 0xc5c20786cc804f))) (q (q (w 0x1c543e980271146 0x61c06c884e830f 0x129c3e9851f00b2 0xd8c32281ce830f) (w 0x10c44b838717a6 0x2f9441641cf915e 0x5cc09981cf02d6 0x2fe45098865101a)) (q (w 0x1b042328527094e 0x2a3444f8d290ee2 0x137444d88a3030e 0x13cc20d41cf8086) (w 0x9c66788a9039e 0x9a0e7c02707f6 0x1943e242f987f6 0x1b8c44f8749085a)))) (q (q (q (w 0x33746938b011b56 0x5a444b880d105a 0x3644278d630b9a 0x21ec18b85d302e6) (w 0x226c66782211152 0x1c5433b83cb05f2 0x9c0c38527039e 0x9e4518043094e)) (q (w 0x292c0b285db0ead 0x1963b48a150ed6 0x36600b81d710bd 0x5964b587ad1779) (w 0x1c720c3c6b3036d 0x864227859b0b2a 0x113a0e7c21f043a 0x75e10f821d0432))) (q (q (w 0x16540eb87371939 0x37e472842f98b36 0x1fe21b5c21f0ffa 0xd4c39283391796) (w 0x33ec0db87171492 0x240c3fe836b05c6 0x19b445d8383030e 0x1cc30489151b42)) (q (w 0x86443c82f90c1a 0xfda17cc21d043e 0x28841d085510c16 0x87c1ae81d70d4e) (w 0xbe42cc821d0b36 0x283c0e78562870f 0xe1c45d8a210736 0xbe40c383c7078a)))))) (q (q (q (q (w 0x2914089883a839f 0x23cc245891504c6 0x149c1bd83a10aa2 0x87c03986a71442) (w 0x22ec2cc821d0b36 0xbe61b58e51092e 0x28841d0855107ed 0x166c10f86130d4e)) (q (w 0xbe617c8599043a 0x86407e810104fd 0x3f60c3821d043e 0xbe21b5c5270125) (w 0x2acc47942f983ae 0xb8427b871d0ff2 0x183c47081b708ca 0x240c2cd83c10b2a))) (q (q (w 0xbe443c88bb030e 0x87c10c8073057e 0x75c0e78919043a 0xce434843878c22) (w 0x25ac4ec8c090ae2 0x3f454187b70f6a 0x6dc38e88f30a5a 0x240c2cb859b0b2a)) (q (w 0xe0c0e78919030e 0x87c10c82f910f2 0xe1c48a88bb043a 0x75c39b40fd83ae) (w 0x327407e859b0b2a 0x217a0c3c50101fb 0x1de404681b78d02 0x2d543058008839f)))) (q (q (w 0x19b407e81771d0e 0x3140fa41d7907a 0x2a1442240c58672 0x148c06286670e5e) (w 0x15ec22e847d0ab2 0x131c2628a7d1082 0x135408381d70946 0x75e67684a2818b)) (q (w 0x1bba10ccc450ae5 0x211c10ec78f0662 0xc5c309807314f6 0x45441888390156) (w 0x87e41f860b1082 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,297137347494770285183347638311),(3,18943649122957368540276134029824450600),(4,8855450586803382140958),(6,981871590655615111),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,121510666289266),(13,1121515066619011186),(15,86871888756769),(16,136901748514995),(18,11678310537),(19,120408737988662),(22,14497235079),(23,9187491980134247612463),(24,1860030079967690783),(25,1121530462734835865),(28,100614307520609),(29,53199119357152700186869899),(30,9298167939323516395550),(33,12214255649),(34,508950192360513553),(35,483383),(38,37782879903088132489469969),(43,4543690600296139803908523778424863),(50,7160307139843803676287237167374396),(52,297137347494716231541116469282),(54,61146921975065661993044060364001869858),(55,411078048925822023393198867443441444667426),(57,1425454),(59,70729060313450380912541810),(63,1058448728715944075),(65,5111746632279486936597428240244768),(68,15100739608),(71,123707273224246),(72,68916852234211894783967389),(73,12987016787981905813536),(74,136349911326779),(76,932325396946477102),(77,12550791327),(80,1013431425616298014),(81,10671439896),(83,2914918868504595922975),(84,37783101309053560886132765),(85,1117024661265236065),(87,62871780292669494613074056),(88,1860030078961049617),(90,8043618172539943247899),(91,6752224488537108783132),(92,8855491099955487432747),(97,37783396483989134968750112),(98,8301985206502409093150),(99,123616354638624696568184866),(101,1080963973643624487),(102,5030616992958813142537373668040736),(103,15532527832722422530067),(104,544759813611985542716354347142),(105,2535585955985303143781221217329166),(106,846779544618770571),(107,954879131560116373),(108,8264798949741574537249),(109,1017933924792713330),(111,1139534413333717165),(112,124255217016946),(113,76473745587108477205397618),(114,62871558931738411075223692),(115,12282323082),(117,139104395567159),(118,1445698913242963985),(121,102816619053134),(123,1771099123350495289358),(126,229),(141,1026944424595398801),(142,1085470326815342670),(143,34155733428288628478697486),(144,12987485177736650776608),(145,12765709902292852555850),(148,851206719999827982),(149,47688082829932397457917331615655370778),(151,1103501769634365555),(154,102816619511955),(155,75264524628593670587252920),(158,9335174021861613166706),(159,8634058098081557733406),(165,11806425146370753298461),(166,211692274378334225),(167,8412526042863006523531),(168,123155504037921),(171,1026944424796741789),(178,1072180602568011019820156280864),(184,66499000698567076326113426),(185,995408780903792754),(186,981886983952629915),(187,1026944424327389391),(189,10551803340134145040398),(191,8412728729037776207986),(192,9298280541962477576307),(193,1135039055814598703),(195,139103321661585),(196,846779546564911218),(197,37782326473739374294351901),(198,932332544577454225),(200,121508719665298),(201,75264672225056010184048814),(202,66496823744058005491163275),(205,34155733486838173957218329),(210,846779546564870258),(211,41875550224929795667250472380984057888),(213,1630361895557537869),(216,8855419053355559501905),(217,10551947454772330766350),(219,8264852994036614610977),(220,1288072926217838609),(222,34155991763780352531103776),(224,67705232996282978609143839),(227,1121520014421336178),(228,9187460449436949430387),(229,1135011022429913265),(230,1292595219489218592),(231,67707483562114764608946209),(233,716151514850926625),(235,117112149622814),(236,9334894775044075135090),(237,109412398870107956041179215),(239,102816619323506),(240,616566683415326498249984049267),(247,1139547609620979900),(248,1121499123901980838),(250,1116979579207491614),(251,1121499123834757255),(252,8892357587952800989344),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(258,86871888511009),(261,8892393620596902437009),(262,14905419600110310195234),(263,92918531571846),(264,95117554827398),(265,99515601338502),(268,29319845736436971480891424),(270,9335174021863559323762),(271,38884300389745668493327323192470274078),(272,1859759),(275,6973225070624206225439),(276,2089335797133173826439968242941962),(277,10846928735012546469894),(278,10847144912192706764806),(280,91282754745888277596069930),(281,9335038905074752634913),(283,95668787273862),(284,1139547611030020277),(285,1135030259721445407),(286,7969939295831846011032),(290,8154397743114857177230),(291,1116993323237687393),(292,123155503652897),(293,9298212975316300472413),(295,1139547610090717298),(297,132503701987442),(299,117269494288334069109948482),(300,1053963273782313099),(301,131957100494895),(306,163425616307353245215308726278),(307,616562149795915475600954040434),(308,10994736881380184383498),(310,279801350429790208583092281358),(311,123708950913169),(313,1080966727188471920),(315,6899911046515867869298),(317,29319845736435871566487583),(318,70729097265501268822294642),(319,8264952087524081336353),(322,13577348635934797389872),(323,7383693401798483610300883088785451),(324,9187564041576979849376),(325,1360181098931675150),(326,29319845736440269612998687),(329,67706561197861987200262158),(330,579418808948415062281202778248),(331,9335174018565024350322),(333,123155906756641),(334,125359426347153),(336,626472924402940925382088851629),(337,9298280537015010918515),(339,129357276573792385525563407),(344,8855234388181939994758),(353,106692315775975040398090319),(355,11807033199947459985440),(359,9298167922280885215325),(360,8264857503684092895328),(361,1139540462124204220),(362,8855085735304879136783),(363,86445796998759650079014943),(364,86446239810705904330080287),(365,1121528263711826034),(366,4169432591649756012561),(367,76171514195255766464135283),(368,1121530463741739208),(370,11585073224685896048666),(372,1139547609419292786),(373,11289920815357093109778),(374,57491484122092335728539755907505143818),(375,128107601871054),(376,5111731788788256146312184233951377),(377,34155733468823776722993184),(378,102816619585650),(379,128655142576242),(381,542281209391555010140188172302),(382,8412728726288862544029),(383,6863017558368448749683),(384,995415378242396298),(386,136355549470817),(387,4169319978016350355473),(389,563003285641297949),(391,9187564041576979824840),(392,517249969341432039186687935647780430217282),(393,2515288693821595278891962281033762),(394,103916131229862),(395,1917155),(396,76171514195235423015723123),(398,138548934918205),(399,39881302521181481559271841915175305356),(400,2213820975621899239441),(401,38884462527692584542482336373040078880),(403,13892460593),(405,29319845682389375690997777),(414,1121499123834732601),(420,614054529363309102598229131288),(426,1121516714007257202),(431,11585361481450729627674),(436,1139535512979595432),(437,12987503185538090393632),(438,986391134678147211),(443,10552519497145680920607),(450,8597209682773582397554),(465,134155586125907),(468,898782251622495135889449672765),(469,123155503128600),(477,14499591248083033849922),(488,1468229558448218118),(495,8412728727936787808413),(498,9187505481586006507634),(499,8301877093721261146145),(501,557133773543498658208816439354),(506,122407429003680743806222365),(508,519997688058791453318951583884),(510,9335174026812032729202),(512,14630674522),(514,57491443542417847953778846112267059206),(515,8412728728488221335697),(516,309519165923789306921090285597),(521,309519165923789306371334471709),(526,5050926636938846930977585092804656),(527,8634067138824709456076),(530,123155772538913),(532,1121530462131077326),(533,124259512238194),(534,1026944424796692625),(535,15200626076826045120544),(536,1032479775902164654429017956383),(541,4564076983260720467581598351704078),(542,12282339466),(543,123155906347041),(544,157233317142545),(545,37783138157505163081015310),(546,9187564045973415370897),(551,98967590600819),(553,1139547609688113266),(555,1139547609419407541),(561,86871888822305),(566,12986944727088460570656),(569,76473192193796215496368242),(571,4169450606596746240032),(575,8043708259925788049435),(576,6936818041062914310258),(577,1026944424327389329),(578,104576031409769848825667615),(579,148570637919755583192276615182),(580,9187505493128194007185),(583,124257364500594),(584,623989486508427838791505797152),(585,124258908258418),(586,1080987070167130256),(588,12483190842),(591,3394610777814538207261),(593,14295916658),(594,120410819158130),(595,14698569842),(597,9335174029559335420073),(598,139102516559986),(599,981901281160478835),(600,9298212975317508284491),(601,6936818045460960821362),(602,64475265903537215234865248325052153888),(603,4464621025927287398432),(605,86447087842960514755067935),(606,819740902477504566),(607,1121530462131052744),(608,102816618963022),(612,15101272246),(613,76171514195235423082831987),(614,1013431426018943090),(615,100065357152390),(616,124807120527531),(617,1121516167875862643),(619,4612095878432829997087),(625,123155906789409),(626,297135835857880420980431011864),(628,8892357587952868196466),(629,119860794826867),(630,8043618185727237677083),(634,125358889861273),(636,10588913037351588585514),(637,123155973750880),(638,1121521666105114777),(639,1139547609687761010),(642,66497856833785376866967579),(643,1116994424695849128),(648,1008927827197239452),(649,4169319975268645077023),(650,8302021240249109840075),(652,8412728695498912964722),(664,8265069173412978876431),(665,9298140911124588765262),(668,8855364983772758269967),(671,2515266406971510306941989988876316),(678,9335110971468977643707),(679,5111761487559958397200523124670494),(681,96722773211589328304013344),(682,76473745596093685287944306),(684,86871620321313),(686,138550948626493),(687,11585118278274758623263),(690,1135030266232520860),(691,8412728729038447321202),(694,1099010264970887350),(695,7600878292668508332047),(698,1121523865061114035),(699,76473745596113477034147954),(700,100615918420001),(706,1134992876326101023),(707,9150296712870456139806),(708,134155586650226),(709,1859699),(710,1121515066753458342),(711,123314123386405014953541657),(712,1950091627691499545),(719,1135000575055970365),(729,13282196222757367775272),(732,134155586912370),(734,131957033337000),(736,4612172457768638611488),(738,9298276030116109803634),(739,309519165923762285324668370958),(741,12987070831177367224352),(742,1058466319492538482),(743,134154512908402),(744,4543695553870128572376666044727432),(746,1695790),(751,2066251526631850197006),(752,940906974040123966614305194043),(753,842271545871089778),(754,2914833288017047978015),(756,34155069241904340769439775),(757,307042076882487431396084695084),(758,136354475524129),(759,106390084321065885076414496),(760,1121520564311597170),(763,134705409843314),(764,9187523509180333392056),(766,8855274878243026100282),(767,139104933027954),(768,1135039063399416012),(769,1080994218401956012),(770,1058466873409732722),(771,8276094665860160089353458796740640),(778,136349911769116),(784,134704335839346),(785,136351723233310),(786,12281167896),(788,1080966175620202557),(789,4612203982417885093917),(791,833198918560112666),(794,9335151511563212128460),(795,136905641074802),(796,120410080493682),(797,9187537010630480781426),(798,1017928977057505394),(800,9298276030116244635762),(801,1139547610761887858),(804,1121511768218574962),(805,1085492869623152800),(806,1121520016971898994),(807,981903480251269235),(808,124259646742642),(809,124259109585010),(810,55314924035890050983256090),(811,124257096065138),(812,34155733468823775514845216),(813,123617277192007762168791065),(814,12987016787981905428497),(815,136904366006386),(816,2031671),(817,9298276030114432434290),(818,1135043461982617780),(821,9187559533578030284881),(825,1837534626316075062),(827,120411020378226),(828,61151790221315500427210358911792193550),(829,15348200029416728420384),(830,1657452763560927249),(831,101707979939857),(833,36574175493948578652749849),(834,9298240005718076661856),(835,9335174022963272556658),(838,61151790221315500427250895706485039118),(846,9335174029561348718773),(847,1135044009322422387),(849,123709823385753),(850,130307833176253),(852,1121515066753458290),(854,6899911046515800735858),(855,14351864145614343323654),(856,136904298856608),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,34156139337725794039750688),(863,3514655),(864,3547451),(865,37782916774058281973399612),(867,3318029),(868,990912325082046578),(869,3481873),(871,96723363809115567907266592),(872,9187505493131415634120),(873,1441184320109928477),(875,124259512262770),(876,3416349),(877,1121520564580032626),(878,3023135),(882,136905573728409),(883,3547423),(885,121510196109427),(886,3187015),(887,1139547610090455154),(888,3186987),(890,14647165200672710262850),(891,136903493533810),(893,8855419042361449373723),(894,14698569910),(895,75264524628598618255376498),(896,157792602619936),(898,3481903),(900,118761350373582),(901,76171477238698530483658866),(902,9298276030114096889970),(904,36272091640008663909163026),(905,3383607),(906,120411019862130),(907,3383611),(908,117570471193471488694116358),(910,134155586986098),(911,131953677385840),(912,3350845),(913,80273610948675),(916,1008892086827352125),(919,4169432579003828797472),(920,199027308986435),(921,842274297670066290),(922,14942313105852063088706),(923,1099002566443196530),(924,711649014735487006),(925,15052993570294320398402),(926,80273610948710),(927,846779546565165170),(928,819754099772031030),(929,1080944184179867760),(930,7564079388915934544008),(932,3481935),(933,3514703),(935,1873547476724875295),(936,842274297670320242),(937,76171477274727327368290418),(938,37783101309053561758670880),(940,1139547610761625714),(941,3394610782212584636447),(943,596719441095838764395118460959),(945,120407999996018),(946,1116972981198831736),(950,986403780672577675),(951,128107802738802),(954,1062978718233084019),(955,3383655),(956,123155906691105),(959,1139547609687883890),(960,842269349062525062),(961,3416427),(962,8855491084563197567006),(964,1139534414742790297),(966,52174511276858908223245567086349860904),(967,1139547609419415666),(968,1053922586415644778),(971,1013429776818970739),(972,2031731),(975,297140974714950986839901093940),(976,1058449279075737739),(977,13825368142),(978,1013428677374484683),(979,9335174029557993103474),(981,508950192628949009),(983,1139547611030290645),(984,1017933924591100018),(985,8302021238049818116210),(988,3383659),(990,2031775),(992,1121520014622720153),(993,5132014186905821114195706867966066),(1001,120960977551474),(1005,842273747041992818),(1008,65894427117316265853124723),(1011,684627416971264024),(1012,1139547610493419634),(1014,1139547610090504306),(1024,1121520566325100658),(1025,8670956105778502656114),(1027,8634062628074497851506),(1028,1302666),(1038,37783211944481457986469920),(1040,13577366650333239574575),(1044,37783211994004011390222362),(1045,12359881541468409315402),(1060,76473745650163272652562639),(1063,819735405792378934),(1065,837749804301860922),(1066,1026919683100868776),(1067,927821796849270862),(1069,981864992377716826),(1071,1008886590141939808),(1080,24181431311140196295327758),(1082,1711436585662906397),(1084,1135006073687965820),(1088,9187505493132019638479),(1091,1026942225236975816),(1093,34155991763778153507848224),(1187,8264925050529462878257),(1188,95667176218673),(1189,12322934001327489499206),(1191,16644964464),(1192,125359158403281),(1193,2031798),(1194,3383583),(1195,2629919),(1200,1008893188151312417),(1201,1288079525166710815),(1204,16644833376),(1205,3547457),(1208,8264979067335235330075),(1209,3383599),(1211,981886980193509403),(1213,194065950040078),(1214,4169216388078565064718),(1215,1491065),(1216,1080943082252017745),(1217,8855148803293056737310),(1220,15033376864),(1221,2213825487468602114080),(1223,16644915306),(1224,16644784218),(1225,1026937277300465809),(1228,1441214006924009504),(1229,1734183115005916078094),(1231,16644522042),(1232,12987016787981636935697),(1236,11142315338119512449038),(1237,8855364996965891448886),(1239,14630723674),(1241,837771247731761298),(1243,14508844018487257410519054),(1246,2213875027614258954266),(1248,1771099121151472033806),(1250,136904768422041),(1252,270242368069033998),(1254,111232981865750740873904160),(1255,3121505),(1256,1085491219751624864),(1259,1925166),(1260,3514721),(1262,37782510941179011878223904),(1264,2213825487468333629454),(1268,31738103154494604124217358),(1271,3579082729847909646368),(1273,3383643),(1274,2892123),(1276,3416379),(1277,2580767),(1280,1134987379708313724),(1281,8412728729038447321295),(1283,1139536065151606984),(1285,67705712620638843091812430),(1289,1139536064883155144),(1290,3416445),(1291,11806425144171730042905),(1293,932333094467510411),(1294,932347937941610635),(1295,14315123807345938333762),(1298,8633923006042299809964),(1299,842270997591875723),(1303,3383631),(1305,3416411),(1308,2292167328366708793777896890294289),(1311,102265051201597),(1312,626472924366164552817562976456),(1313,252227969559552014),(1315,837756402579324955),(1317,3481969),(1318,1135030266030686301),(1319,1121528812863414441),(1320,34156139382775536758947882),(1322,4612208486565724749856),(1324,102816753819802),(1325,4169450593402606714912),(1327,11142315338119445266446),(1328,2213825487468602064910),(1331,136351656902713),(1332,9150422825756194070571),(1334,1715904447336824858),(1335,9335079442422691348680),(1341,2535581007247792759327057645002784),(1343,16913465468),(1344,131951059410991),(1345,14020088508102268911676),(1348,13577366650333239574576),(1350,1026944424931451097),(1352,9298001285247925452954),(1353,125359426838732),(1355,136351858401432),(1362,833265998635532440),(1363,8855491120847081283680),(1364,4219236424356049666835867795292294),(1365,23879015370781403396653070),(1366,1085492869623087313),(1367,85772108693537),(1368,123709555318944),(1374,1013397337668722827),(1376,3023201),(1382,57128644878783260614418486),(1385,1292583126337929242),(1387,1715921489766907935),(1388,120410617782426),(1392,18136064199188913963876366),(1394,2213875024315052974106),(1396,1441220603993653277),(1400,13356005721448725102666),(1404,1932094271880691743),(1407,29319698112917294823981070),(1409,4543774787472882811956385713053832),(1410,12765709902292852490266),(1413,1121530462131069129),(1415,13577312604388663763017),(1417,29319698112943136233275424),(1418,1080947483117223969),(1420,3579064711049474465818),(1421,13577312604388730871887),(1423,14020088508102268911645),(1428,1711489362825216060),(1429,8412701696994047139994),(1431,981903479915749491),(1439,15089999657227509891106),(1441,1491059),(1442,4612172457219889520669),(1443,118761350349000),(1445,94904624852840169098043423),(1446,1121523865061089449),(1447,13577312604388260962351),(1448,9187577558973133103304),(1450,136904298954960),(1453,828762948696916136),(1457,1058469622188753101),(1458,131957033336999),(1459,15089945614031377539106),(1463,1121520016367927496),(1464,995415928669298886),(1466,1914091971287842864),(1475,1860036677842763807),(1478,24181431311140196295327761),(1479,34155069322960886986653713),(1481,1360149213027319846),(1483,1878069771875614780),(1488,309519165923766794971811274812),(1489,3394610782210772688922),(1491,37783101309046964621672465),(1493,4612208486017445355549),(1494,157783945576480),(1495,270246766115545114),(1496,34156139369251542462447686),(1498,13318999627365622546498),(1500,1445724207648178236),(1502,940931153109909574209830871072),(1503,4612208486017445126173),(1507,1139536064882999453),(1508,1558361475721683018),(1510,14020088509751939129436),(1515,9187505493131415617696),(1516,1589839391898402848),(1518,1058466873409495179),(1521,1135043461982617789),(1522,3579082725447983947802),(1527,136903292166328),(1532,1026942225773822109),(1533,1085492868750647441),(1536,1139544862318362829),(1537,175934275977248),(1538,136904500256972),(1540,1441220604195176480),(1541,123615100291544634567647238),(1542,1441220604195110944),(1544,1139539913106481325),(1548,100953275877079429279244362),(1555,4611951757196500664346),(1558,1558361475654434842),(1559,1026944424931295389),(1561,1441184319908610073),(1562,14905419600110645796898),(1566,5111617873819429409602721307607087),(1569,1013412731167154318),(1571,29319845736440270149992480),(1579,10551947455322220896270),(1580,936862535503716487),(1583,1135011021960126620),(1586,12013617286),(1595,1135039063399309484),(1601,12483764403),(1604,1008906378531954727),(1607,711647911263723535),(1608,927828394320977935),(1609,13825917006),(1610,15033876576),(1612,16107618416),(1617,7600896314770914394139),(1618,8855274911783164182555),(1620,1661890388665163808),(1622,12215107614),(1623,1657386792527921199),(1624,16912924796),(1626,837768498281513018),(1627,986391134678106271),(1630,810742502202261534),(1631,1134992874514653275),(1634,12322906976431257542726),(1635,12322906976431257542670),(1636,986391685037899935),(1639,1974499),(1640,76170628652458287555674268),(1642,2957607),(1644,9298172442926029996188),(1646,7969939295830436675730),(1647,6494042137350181625991),(1650,990912328102027403),(1652,1441214007192444960),(1654,10604142622),(1655,8892393620597372297385),(1656,8892357587952868196564),(1661,11585037196439035723823),(1665,1445705512124678175),(1667,9298140884736309698590),(1671,134704335896755),(1682,1026944424058912928),(1683,7600878300365559554063),(1684,12987016787981637378080),(1685,4612208486565456117789),(1689,981899631557959818),(1690,309519165923789313519502458912),(1695,13355924648408021327914),(1700,1139543211641249949),(1703,1026944424931434653),(1706,8412557571359201657000),(1708,65893947393870761792094364),(1713,1058466323049701515),(1719,136903225057464),(1722,76472970648196653763477643),(1727,846779546028318867),(1728,1026919682631098536),(1735,8265123242997524987979),(1736,32342160285471893740584991),(1738,8633913996085943459883),(1739,1008905284121591904),(1742,15704965226),(1743,225322920576877649162462814222),(1744,98967590600806),(1748,87421711687819),(1749,34155733486838173420224543),(1750,12322780866295170981919),(1752,1621361843598065703),(1754,2914801762269296590879),(1755,30789479948305),(1757,1080965627274182828),(1758,594274089419844137426158207116),(1762,27808651491857247890653210),(1764,106390084321065885076029457),(1765,37783211944481459865616416),(1766,123315045737123898500644930),(1767,111234162421339913628229664),(1768,932347937874485393),(1771,32988503203857),(1773,37782510941179011878092831),(1776,9335174029561348661427),(1777,1445740694684819470),(1778,1292566082095407129),(1779,8412728728488490205391),(1780,11584825526706189361181),(1782,9187564041576979857568),(1786,9187505493131415257245),(1787,122406174417886809864421391),(1788,950361788171845811),(1791,12013789322),(1792,3357577669831595130911),(1793,139104060121269),(1796,86441553765684210439553055),(1797,9187505493131348123793),(1799,282280555164973319511150526504),(1802,235847391895566),(1803,4169319978017424146463),(1804,11142306355109513519118),(1805,75264524628598619060306077),(1809,1771099121151472033809),(1811,238046415151118),(1822,1002758937318736161087940681743),(1826,1288072927291637791),(1829,76473450448206100000374941),(1833,2914855805465093472273),(1834,1139543211641364653),(1836,828762946549137542),(1837,80273610948723),(1839,15033327712),(1842,34156139369260889183739936),(1844,1139531116342124698),(1847,34155733486838174024327200),(1848,12214992912),(1850,564566551271195428713596698780),(1853,309517351944682983435171766286),(1857,12483739706),(1859,16644292638),(1866,66196547657538609962229900),(1867,32342123247850964247633937),(1868,9150639005139001606187),(1869,23878388113937700028153887),(1871,14631223386),(1872,16644685902),(1873,4612231007314721079328),(1875,166029410197518),(1880,8855491110951476633678),(1884,71637008782007447731953696),(1890,32342344752912628957028366),(1891,32342344752912630030786589),(1892,100616790859914),(1895,7600896314764337471503),(1896,15704416362),(1897,1288082823701585949),(1898,136351925583930),(1902,12215058456),(1904,16107069552),(1908,940910601039015841510602686524),(1909,264946977058585738679398121486),(1913,66800715464475091397607563),(1914,9298140900131283918875),(1915,86446239720610822038487071),(1916,15235211402),(1918,9298212957725321977899),(1922,16912449651),(1928,12322888955985366671374),(1929,111527207249060129654824974),(1942,12765561280206010277919),(1944,842273747645841542),(1945,10552249264671740616736),(1946,16912449657),(1947,1080943082251624495),(1948,69291121041790809157195973726378098714),(1968,1974318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2565408 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153c05583170439 0x1f6c10f882e843b 0x105c02d8059095e 0x31414d8837082a) (w 0x45439c81d7020e 0x87210fc0dd09aa 0x19b441f898301e6 0x31441b883d0c1e)) (q (w 0x135408a860b020e 0x264c22d40c5888e 0x87c062821d811a 0x45426c873903ae) (w 0x1e62062c0fd01ba 0x11e425184c705c2 0x3f4305845b1326 0x280415f8c0c83af))) (q (q (w 0x214c30585550e3e 0x19a439280f30eca 0x6ec0d189550cda 0x10f410987e70e7a) (w 0x1d40468099041e 0x45406e844703ae 0x26607e810709aa 0x1bc430d85db04d1)) (q (w 0x22e445e86b50b42 0x20a0ebc1f3181a 0x183c4c741f38c1e 0x7cc3c7899f1352) (w 0x10411f828303ae 0x270407b83390612 0x2a044cc8ce9014a 0x1b8c3828a4b054a)))) (q (q (q (w 0x1d40d189550e4a 0x1cc08381150ab2 0x296305844701e6 0xe0c19c878f1279) (w 0x23044e48a43129e 0x1d408380a5162a 0x3cc30580731502 0x26430984d5088e)) (q (w 0x98c76840a5818a 0x7ce33688bd0c1e 0x88c3cc8a43067a 0x160210fc9c101ee) (w 0x3f40d7877902ee 0x1cc54080a5043e 0x26426a860b0c26 0x1e62052c075018a))) (q (q (w 0x128c1df84d5097e 0x3962052c0a5098e 0x5d210fc0170cfe 0x7ca0bac4af01e6) (w 0x1252068c4a701a2 0x5d60f581750afa 0x75c68786ab0105 0x3440ba815d0172)) (q (w 0x1045408115088e 0x5dc47740838ab2 0x131428b85730a1e 0x17409980830a4e) (w 0x1d9c19b80b300be 0x28cc52586cb0e4a 0xa0c12e8223047e 0x1b8c4aa837b0612))))) (q (q (q (q (w 0x375c0a68e230dbe 0x117424b844100f2 0x156408a821f1502 0x343a02ec0fd0672) (w 0x1a4c5b2833703e2 0xd1c3ee868f1ade 0x17619c805d0f76 0x3cc25389551ded)) (q (w 0xec43ea866d0e4a 0x111c2ac805d1b6e 0x41c26a80c501ba 0x184c30780731502) (w 0x264052860b08b6 0x98c4c7405d818a 0xdd4687868f133e 0xce41bd8223066e))) (q (q (w 0x36dc6eb814d1c46 0x20e0a48ad280bf 0x13043e687c71dee 0x1642ac805f0faa) (w 0x2a0410f841500b6 0x184c307860b00e6 0x17e1ff8497088e 0x17a041c08312c5)) (q (w 0x135408a80c501ba 0x216a02fc05d020e 0x129c4aa885312c6 0x2664336872501e6) (w 0x184c30580730e3e 0x111c3f3873d0376 0x41c08a80c501ba 0x176c12540998672)))) (q (q (q (w 0xdec52a8699154e 0x1bec70585610332 0x28540cf83771dea 0x154c392872712aa) (w 0x162406b86010c8a 0x29607e84a30dde 0x294597812f05c1 0xce42c683510026)) (q (w 0x3f418b83790c16 0x380c5978662814b 0x2fc12a835b007e 0x2ce54b86031b76) (w 0x3460d785810535 0x114418b80b3014a 0x23408a86130c16 0x13c20b8415081a))) (q (q (w 0x135406280dd00b2 0x17c1988333020e 0x26402d805d0132 0x1a14341409980ba) (w 0x243448489050fea 0x1314123857b0c6a 0x454327812f0392 0x2ce1238968814b)) (q (w 0x1a3c34986210325 0x267c0a58814825f 0x25545d18725129e 0x46c2938377016a) (w 0xf2409780b30af6 0x125c05280f30946 0x3f42238073022a 0x184c305845101a2)))))) (q (q (q (q (q (w 0x103420a841700b2 0x41c26a80c501ba 0x396404c805f00ba 0x17606e81150132) (w 0x65202fc0fd0439 0x136402e409983c6 0x1b8c5ba80ca80bb 0x254a052c1a31382)) (q (w 0x322402b40b380ba 0x1fa44a940579212 0x32e02e8b42818b 0x174656412f894e) (w 0x23fc04188c68297 0x22740418896829b 0x322423880a482eb 0x1e46588e230bb6))) (q (q (w 0x367403984530582 0x39c430989531932 0x183c26a815d0132 0x2c08b860b0296) (w 0x29606580dd00ba 0x255464487670cb9 0xb040d189c1149a 0x254c64c807908a6)) (q (w 0x64e30980731ce2 0x656310863518bd 0x2fc0ca805906f1 0x13c1e48d59006e) (w 0x23402f840d00b6 0x2fe0c980fd1326 0x183c09784d5014a 0x32c251860b0296)))) (q (q (q (w 0x174005811709b2 0x182c05f40a581ba 0x375c73840bf8946 0x65a0c9c07306f6) (w 0x574309819301aa 0x3544c980ae81ab 0x2940928127017e 0x4bc30784d909aa)) (q (w 0x45c06584a30296 0x3f406e805d0016 0x78c0728886814b 0x264c046805f00c6) (w 0x64c1ba40af81fa 0x57422d861300b6 0x15841f980c4817f 0x128c05f84390792))) (q (q (w 0x197464440bf81fa 0x1d9c4e08e711932 0x68c03989551502 0x2bc05f8075013e) (w 0x27e29384a30c16 0x14444a985ff05c1 0x1354052809f0aca 0x32c305814b025e)) (q (w 0x174005811709b2 0x2e8c74f409f81ba 0x3a0c3ad8e9e814b 0x2fe29380af892e) (w 0x31602e812f1d3d 0x35648489470645 0x14b4658845312a5 0x356309807301aa))))) (q (q (q (q (w 0x3b542968453118d 0xffc02f4125916e 0x314092808301aa 0x2bc251860b092e) (w 0x52c065809f017e 0x135426c860f025e 0x3941e4409f80ba 0x23402f840d009e)) (q (w 0x3a0a027c0fd1326 0x13c3bc408d808e 0x2c08b809f035e 0x128c26c805d01ba) (w 0x4144b0404f8196 0x114c658409f8382 0x137c5da40af8a4e 0x10bc4d0826d0cf2))) (q (q (w 0x24444678f371302 0x2ed205fc767120a 0x1a3445088990a56 0x19c432e84e109be) (w 0x2fc02b89a108e2 0x1c143b3860b1932 0x68c37189551496 0x25fc74f8e7100f2)) (q (w 0x41430980731dba 0x17406e809f099e 0x15e027814b025e 0xde41b881850019) (w 0x19c417081750c42 0x15b2006c49712a6 0x67a04fc3790c42 0x22f404f813315a6)))) (q (q (q (w 0x1d1400688f50106 0xa541ff8421077a 0xa43058c590c26 0x135402e84970046) (w 0x13c0a5860f025e 0x32c25180571326 0x17406e84cf01fa 0x8c158400d809e)) (q (w 0x108421b87450182 0x136406e845b0c16 0x264c307804f025e 0x6bc06584a300ae) (w 0x73a011c0fd001a 0x3406e80230052 0x145422d400d8c26 0x8e07e84a102ee))) (q (q (w 0x13e22d87a50841 0x15e0bb8b430945 0x13e07e8023009e 0x3740278029099d) (w 0x3426c84d500ba 0xe94512404f8c1e 0x16f40528215016a 0x71c3c786210142)) (q (w 0x1a4c09784af04ce 0x4b429384c50dca 0x183c30581af03ca 0x45c24b85810af6) (w 0x37402e804f0016 0x27e05984d5001a 0x13140e4812d0af9 0x27c0bb84a10946))))))) (q (q (q (q (q (q (w 0x45c00684d50166 0x37402e804f0016 0x15a006c61301fa 0x2a943f6404f81fa) (w 0x15a44a986ef05d2 0x8c18b84af0866 0x7740d484c508b6 0x135426c85810af6)) (q (w 0x13c00680dd0202 0x8e00681130c1e 0x3252027c1130019 0x133a02bc04f0046) (w 0x27e088804f01ba 0x2b046e440a5801a 0x190c65840b39512 0x187454485270bb2))) (q (q (w 0x1dac4f98a4b0a1a 0x2fe5a189530ece 0x2fc2b98dc9015d 0x254c738894908e2) (w 0x167c36140af9686 0x114c65f8cb10bb6 0x3a7c4a98da90a22 0xf2430980af1686)) (q (w 0x3a7c64c8b430946 0x164206805b1b3a 0x13540528415082e 0x13c011800d092e) (w 0x3f4305805707fe 0x29602786fc80af 0x1e3c17486db06b1 0x32c43c786ef1366)))) (q (q (q (w 0x39c41608c950166 0x326408084a300be 0xc5c6ce8e9f12a6 0x182c22d860f08ba) (w 0x13c01180dd013a 0x184c03980a509aa 0x27c006805709b2 0x13c5a14057801a)) (q (w 0x83c554405780ae 0x40408884fb03a6 0x16421083bd086e 0x3406e8459035a) (w 0x183c02b81af0046 0x25c0e9805680b3 0x3406e80291416 0x116c04e8023088e))) (q (q (w 0x1bf4006805909b2 0x404212404f809e 0x3402b802300b3 0x83c109827e80bf) (w 0x44402f81530422 0x13c22a81ad0202 0x340118057035e 0x11c4059400d81ba)) (q (w 0x3a7c7388cb10047 0x13e64a8c991b3a 0x65a02bc4af0031 0x271202fc06b1de6) (w 0x3f41e4406b8b6e 0x27607e8a06812f 0x284a04fc0fd09e9 0x3f40bb40a581fa))))) (q (q (q (q (w 0x2ce07e8a92815f 0x2d4205fc0fd1559 0x3f400a40c581fa 0x4e07e8012802b) (w 0x3012007c0fd001d 0x3f452040cb81fa 0x37607e864a81ab 0x2542072c0fd0d0d)) (q (w 0x3f45fc412581fa 0x4be07e84fc824f 0x2f1a0a5c0fd1101 0x3f442a415381fa) (w 0x5de07e8a6e82eb 0x33c20c2c0fd0905 0x3f4501419381fa 0x6a607e8d54832b))) (q (q (w 0x36020e0c0fd1be9 0x3f459541c781fa 0x73e07e8d748393 0x30ba0e9c0fd1a9d) (w 0x3f45fd41d781fa 0x84e07e8e7483cb 0xc3a10ec0fd080d 0x3f4048421f81fa)) (q (w 0x4de07e81368123 0x1b4211fc0fd1a49 0x3f44c9424781fa 0x99e07e884884ab) (w 0x392a134c0fd0aed 0x3f41ef426d81fa 0xa5607e82f084ff 0x1222158c0fd0bf1)))) (q (q (q (w 0x3f414e42f181fa 0xbe607e8de6853b 0x11ca187c0fd0dfd 0x3f4144432381fa) (w 0x7e607e81f88513 0x10b2199c0fd1bd9 0x3f4274433d81fa 0xdde07e838486b7)) (q (w 0xf921c2c0fd0a31 0x3f45eb438781fa 0x5fe07e817e8743 0x1f0a1e0c0fd0acd) (w 0x3f470d43c581fa 0x53e07e814e878f 0x46a0abc0fd02ad 0x3f417e411b81fa))) (q (q (w 0x3f607e8a8c85fb 0x7c21e4cb3f0759 0x48a1eac34d0056 0x233a091c3b7076a) (w 0xbc446643df8ce2 0x8140df81c30f92 0x2321f2c1af1062 0xe044de408d864a)) (q (w 0x814458881104c6 0x4cc0b4816f02be 0x176439843f391a2 0x2bc446c85450c86) (w 0xfde46883b9076a 0x91c1fdc33117dd 0x112422e84a70856 0x23241fb87870e96)))))) (q (q (q (q (q (w 0xc5c33488d70c26 0x183446983b50766 0xfde46783df1132 0xfda203c66911ad) (w 0x19a446743f78c22 0x20c410280a6881b 0x1ecc08985471192 0xb6c277864d0c0a)) (q (w 0xecc30b840d11ae 0x21fc1ef8899076a 0x182446943f787ee 0xfec1c343f787ee) (w 0x18f433488d70c9a 0xf7c44c84a70856 0xe1e1fb8317119e 0x20021fbc54901a9))) (q (q (w 0x3b4c40843fb894a 0x200c2e688311162 0xe1c46687230226 0x103e1ef8899021a) (w 0x13743f781d505e5 0xed41d9871506aa 0xbce4698387119a 0xc5c578824f11b1)) (q (w 0x129c1dc840f11a2 0x1d1c3c1874d0dce 0xed41c388cd1296 0xbce17983b311a6) (w 0xbcc207c40d11ad 0xbcc30788c885e7 0x21fc15f83f2882f 0x1c8c20a86390c26)))) (q (q (q (w 0x232420b82f7022a 0xf7c44c88d305e6 0x21fa1f9c60b05e7 0x20c40e180a70c1a) (w 0xe1c46683b50766 0x44c1f988c905e6 0x862179c3df1132 0x32a10cc3b7076a)) (q (w 0xe1e2ff84531802 0x235c1c3860b0031 0xfce46782f30cd2 0x172c45884dd1779) (w 0xecc6d681c3023a 0x14b41ef8899076a 0x1d743a4876112d6 0x48c4f987ad0ece))) (q (q (w 0x20c208ec2f31196 0x183443f811d0226 0x2ef208ec3df1132 0x47446b41218242) (w 0x23341f988d9081a 0x27cc0d78164823b 0x6428689d10ec2 0xed4277835b0a4e)) (q (w 0x47417988cb076e 0x22c420383f311b2 0x2fc5aa4123919e 0x94c32980190e1a) (w 0x18240798317088e 0x4741f9812305ea 0x47617983df1132 0x117446c882b0891))))) (q (q (q (q (w 0xecc2778b5508a6 0x47446983b9076a 0x48e17984470032 0x1374296845311b1) (w 0x11941248b130432 0x41c00c8123119a 0x234c46583b50766 0x23440798447023a)) (q (w 0x47617983df1132 0x44c41883e5014d 0x3cc08e861110fe 0xf7c44c83b50766) (w 0x44c44c411d881e 0xf94041412387be 0xedc1da81231062 0xbcc465811d1162))) (q (q (w 0x645aa411d881e 0x86633688ce8247 0x472124c3811bd1 0x7dc0e3411d8432) (w 0x15ac20f41c787aa 0x2040a381a08433 0xece0c28b5485e7 0x10a1c3c019070d)) (q (w 0x7dc00743b58ce2 0x3c77c870a801f 0x6ec32a41f78e66 0x1ce408387e703f6) (w 0x5540ae81590266 0xe4c1cb81f705ea 0x57439f81d906f6 0x5661668cde82ab)))) (q (q (q (w 0xae13c802b03f9 0x39120ecc1850b05 0x25a0fbc1bb1bca 0x42c50042cd8942) (w 0xa742ac43b78222 0xa6c1efc4630773 0x243c240872887cb 0x52457243f386f6)) (q (w 0x10360dd8846880f 0x129c3028b630165 0x43c6d48a00881f 0x38f40cf44178212) (w 0x3a20dc11d0346 0xe641ba400f87aa 0xebc1a180c687ab 0x7fa063c6d31866))) (q (q (w 0x19c4013842b0cae 0x43464c441f8cda 0xeb4121878c8843 0x10b64b586c1075e) (w 0x10d676989fb0491 0x8fe11f85570afd 0xa1e20182871a7d 0x1ae221bc11d0d6d)) (q (w 0x47429f4439823a 0x112608e86f48883 0x287a228c11d0e69 0x47439d4455823a) (w 0xeee08e83ba88b3 0xc42239c11d0d5d 0x4743cf4311823a 0x120608e8c0a88f3)))))))) (q (q (q (q (q (q (q (w 0x8a2132c11d04c9 0x4746e64229823a 0x122608e8a7a8907 0x1c62245c11d1bed) (w 0x4742f54495823a 0x130608e858e897f 0xfd2261c11d09c9 0x47430343f5823a)) (q (w 0x4ae08e812a898b 0x326208ec11d04ad 0x1f6a12bc44701e6 0xe9412e815582aa) (w 0x85c10a81a51336 0x1ab449d82230f4e 0xce41a387330ea2 0x13660dd827300e6))) (q (q (w 0x4540d287011c89 0x210429c81bb09b2 0x41c08980730ffe 0x95c4738c9904e6) (w 0x2d60ce80b484af 0x99a1e3c3c70665 0x11ec187426788f6 0x11ee0068524861f)) (q (w 0x149226cc41502d2 0x17626c841500ba 0x13961df83bd0f65 0x15ac12780ab12d1) (w 0x183c305831709ca 0x5c400583bd077e 0x174253801102be 0x2ae26c844701e6)))) (q (q (q (w 0x23044638755117d 0x1eb434d86ce89cb 0x13941b187170e4a 0x16e4249864505c6) (w 0x184c18b860b00e6 0x149c10281330c1e 0x157426c801102e2 0x129c20a80ab02ee)) (q (w 0x1740af844701e6 0x1dc43738f328023 0xafc613405d8ae6 0x3b840f988bd125e) (w 0x182c00881330cda 0x118a055c61300e6 0x2ac271801f04de 0x105423d40ab82d2))) (q (q (w 0x5a2055c0ab02d3 0x1db2055c0ab02be 0x2ae0558415001a 0xf4c12283f109b5) (w 0x146a052c6eb014a 0x4420a80a5001a 0x460b480510156 0x225c4578ba70f89)) (q (w 0x10a052c8a9114e 0x2d0c06d40ab8cde 0x44307831703e7 0x211a008c16902de) (w 0x147a0b4c90f0386 0x123c06d4245894e 0x75c0ec87de84df 0x20142788585037e))))) (q (q (q (q (w 0xef442381af081a 0x766423823b0786 0x16140e1811b121d 0x1034402809f108e) (w 0x6fc3ef411b83b2 0x2aaa08dc8470236 0x21e20ecc4b11dea 0x27a430f423b86a2)) (q (w 0xbc43a943f19e26 0xac1cb839310f2 0x1d4439980f90966 0x134443c439382aa) (w 0xd4c1a5834f0e1a 0x243c0aa87df0726 0x70c10281bf100a 0xbd40ce81af0376))) (q (q (w 0x58c0878a008377 0x4cc31786ac82c7 0x86c10a83971522 0x8ea0dfc37b05ea) (w 0x23b20e1ca7f0636 0x266c0c180870c16 0xe940aa825d1316 0x1ccc1118237042e)) (q (w 0xdec0df81c30ea2 0x1ccc0d241bf80e6 0x21e40c4843c8387 0x70c53f834d06a2) (w 0x30b424941bf837e 0x28cc30883170962 0x67c1b686df11fe 0x1f6c09a81331402)))) (q (q (q (w 0x6fc17a873304ee 0xdec0998bae826b 0x21e413583710fb6 0xce453f834d06a2) (w 0x3cc0df82f5026a 0xe5c0b38a90826b 0x42408781a51402 0xd341a8887905ea)) (q (w 0x6fe09a884714fe 0x1f7c20b82531521 0x1cc4c58e530306 0x59c1bc825d04ea) (w 0x70c1118a0106f6 0x6fc08487510e66 0xbd409a884701e6 0x1ccc5138a00826b))) (q (q (w 0x211c0d782f50212 0x243a0c1c1350376 0x2a444028c4303aa 0x2964764805301fe) (w 0x6ec42382f506f2 0x58a029c183026a 0x6ec423805302ce 0x19141d14053826a)) (q (w 0xd5c0978130826b 0x4c623282fa825f 0x1a20b1c5db1cc9 0xec4694830907c6) (w 0x1a63928767075e 0x2c6a0c1c3391331 0xb2416285b3097e 0x187414780688377)))))) (q (q (q (q (q (w 0x1c940dd83af0c3e 0x6841e889550006 0x14b428586ed0ef6 0x11b42b984550776) (w 0x1e74226844b198e 0x137c713874d0ee2 0x1872001c46509c2 0x1d343ce8cc5097e)) (q (w 0xcfc4b183908377 0x25ac37383af0762 0x1b740cf41bb8376 0x10e42d981430c3e) (w 0xf440dd8203040e 0xeec37687210ef6 0x14bc295811d0982 0x119427084df0a5a))) (q (q (w 0x6ee00180850102 0x6fe2b989f50809 0x33e07480cf0dc1 0x1f72074c10b05a1) (w 0x7220e2c823038a 0x7fc38641c98822 0x23402142038402 0x86e18b8640840f)) (q (w 0x346082811101a1 0x34427884f70bd9 0x34608883e50222 0x139c01687990945) (w 0x118c2ac82f1030a 0x4140688111035e 0xb4082829a805b 0x56c28e402d8222)))) (q (q (q (w 0x33940db40d18952 0x346271802d01a2 0x57c0b9866d087d 0x138c01681b70022) (w 0x34614d80fb01a2 0x12a40ad82330235 0x41c055410589c6 0x6dc2a8815f048a)) (q (w 0xa6c016810502d2 0x3c40e5410589c6 0x2dc40318099032e 0xdc05e80bb07d2) (w 0x104474a809f012e 0xa6c0d7806300aa 0xde34a877909c6 0xb401b80fb036d))) (q (q (w 0x56c0db40378536 0x344082803702be 0x1a8a01bc02d09c6 0xee401b8547035e) (w 0xcf400f4099806e 0xde01b809908c6 0x6140f086670389 0x15040fc81950782)) (q (w 0x6bc2be8ab10b02 0x87455740998112 0x55c04c84e701fa 0x19bc06d40998202) (w 0xb410081130086 0xc5a05dc0370216 0x10c33780db0b9a 0x16401b80bb0226))))) (q (q (q (q (w 0x81a01bc0370132 0x94401f40998226 0x75a01fc0bd0182 0xbf42be801909d6) (w 0x28a059c0b30177 0xc7a00bc01703a2 0x118a068c10101ba 0x15e405540db853a)) (q (w 0x26414e80ab840a 0xdc0d780ba81bb 0x3742ac801f09e2 0xe7400940bb8132) (w 0x13dc22940dd873e 0x3f6159807281e3 0x2ec14d8107040d 0x3426d40bb8132))) (q (q (w 0x75c08dc3d3020b 0x1de400f84f10b06 0x185200fc1af0ab2 0x2840eb8205036a) (w 0x2ec0d785830236 0x55e04c85ed0132 0x2640ab84f10bd9 0x55c06d829a82af)) (q (w 0x7e05d8099003e 0x17b206dc09907c9 0x13c42c141578132 0x36c3cc801902ae) (w 0x2ec01b81af003e 0x10fc08383b4803f 0x2ec35880378536 0x7e00f8099035e)))) (q (q (q (w 0x2ca04cc3d3012d 0x160455880ab04fe 0x7c0d783e509e2 0x13340684037806e) (w 0x124330866f0d62 0x2af40808aaf035a 0x7c0b381130086 0x5a024c037035e)) (q (w 0x2ae01680370216 0xf9a059c101006d 0x7c01b80b3053a 0x5a024c0490156) (w 0x42c0248a1d1ba2 0xb40d7801f006e 0x5c05983e6802f 0xda00bc01f006e))) (q (q (w 0x3a200fc01700b2 0x4041d5815103aa 0x5e01b8017003e 0x202200fcdff196d) (w 0x17cc321402d9b52 0xfe1fc803e806f 0x73a024c26b00e5 0xdfc1d7405982de)) (q (w 0x2ce5ec85ca8157 0x23ba032c0651a51 0x309c48740bb92e2 0x10843a140d18176) (w 0x3a650a8b1e81b7 0x203445384131151 0x187a0a8c89b112e 0x15ca034c46500d2))))))) (q (q (q (q (q (q (w 0x13120abc45f0a76 0xcfc35d815b8982 0x5a61a4816782ae 0x1c94055879300d1) (w 0x2ae1c1832080d3 0x297a0b9c7cb11da 0x6564758935010e 0x57c28f81c90599)) (q (w 0x6d60b38c08832f 0x5c40bd85270255 0x245c210881f194a 0x21c17d846510d6) (w 0x8042154171833a 0x1b2412c81b783fe 0x23120e2c4a70aa2 0x14bc24f4195832a))) (q (q (w 0x72e12e82b28393 0xa1430f828f0625 0x16b41a08345074e 0x1ffc3fb87e50ff6) (w 0x177430c41d1868e 0x2ee41d641ab8356 0x46a0f0c5d903ab 0xe20e9c1d703a6)) (q (w 0x5244c841d7822a 0x912102c99f03f3 0x4cc4a188230aa2 0x39a452342078272) (w 0x4cc33484a7125e 0x674102899f040e 0x7943ee42058f32 0x6542d28d3e83cb)))) (q (q (q (w 0x1c14304898f1d32 0x382436f86e30f06 0x1cc47e892d11d6 0xfc20cac60d0c16) (w 0x24ec103c2bf010e 0x1844066421d91d6 0x119410e823380e6 0x23ac49d892d033a)) (q (w 0xa7404a8ce8843b 0x28e44aa87dd0e4a 0x24ec49682bf1c12 0x874486823311d6) (w 0x23f43078233833a 0x79c411423b832a 0x26f411f87dd0702 0x24d474c83231d2e))) (q (q (w 0x184c03982bf0476 0x23f41198305121a 0x250c4a981951276 0x6564cf82050f32) (w 0x3a844c7800111e9 0x1cc19286090cd2 0x1e644a9860b0c1a 0x11943c489048467)) (q (w 0x273404a81d108ba 0x19a415f8ce91332 0x1c9475089d7129e 0x16fc37189551496) (w 0x3a8404389d683a3 0x24120e8c1d10342 0x92440d829d03ae 0x121424b849305c6))))) (q (q (q (q (w 0x67c36f89f91466 0x23d42018b8f0faa 0x19a44a78ea1131e 0x65411981d1062e) (w 0x254c3cc8205133e 0x26f40f3809484a3 0x3a5c131823f0faa 0xafc307898f0646)) (q (w 0x75c482861300e6 0x1e64334894f11ea 0x8144cf81950466 0x65479a895304a2) (w 0x263c1af842a812b 0x1b7c4fc8609062e 0x1cc75080870342 0x7fc21541958c1a))) (q (q (w 0x79e3d88011022a 0x103a0cac60b0329 0x87448642338a8a 0x26da0e8c23303a2) (w 0x1cc74c82bf010e 0x71210ec19d019a 0xb8c124881b022a 0x67a0e2c3170856)) (q (w 0x71438d82338d7e 0x3a840e8821d0cd2 0x79a0cac195129e 0x6540e2c0111df2) (w 0x124c12c81fe832b 0x267c0ca8a7e83a3 0x254c04a82050f32 0x13742938604812b)))) (q (q (q (w 0x3d820cacd290126 0xb2400341ff810e 0x30346748303058a 0x25544fc87250abe) (w 0x135c4b18ae50dbe 0x2312003c1490706 0x8164a987990476 0x8764cf8149135d)) (q (w 0x8ee1c18ea31311 0x21c4a781cd0341 0x267c1c1860913ae 0x73604a8205043a) (w 0x7360e6860f1d41 0x6740668a6915c9 0x206a066c98f0706 0xc1c5a287d5053a))) (q (q (w 0x1cc306894f0bb6 0xe0c19284030002 0x30a000c66911ea 0x182c4a785db064e) (w 0x23d411d80011d42 0xe0c4c780cd0cd2 0x73404a899f03f2 0x214a000c9530f32)) (q (w 0x18e408681150832 0x152c20c821a8187 0x1332066c8230eca 0x19a4523890503a6) (w 0x91408a80cd03ae 0x4cc253810d0c72 0x43cc86950272 0x33604a899f033a)))))) (q (q (q (q (q (w 0xc0c121828102d1 0x1c943b38363181a 0x2b9436f895513f2 0x247c1c1819f175e) (w 0x23aa0b4c32510e6 0x103a0b4c169038a 0x173c18b86451652 0x28541b182e30856)) (q (w 0x67a0e2c4a713f2 0x24340e6c1c50dbe 0x24120b4c38302d2 0xe0c33481d7039a) (w 0x1e644cf80cd02d2 0x64a98001012a 0x204ac12b0341 0x21c0ec4001802e))) (q (q (w 0xb9c06740cd91da 0x11cc0cf8b67093a 0x6ec295811d08b2 0x137c0408085037e) (w 0x22ca001c4e10006 0x6407840818bfa 0x3c62188726819f 0x4762b989cf0bc1)) (q (w 0x1e0c2428631050d 0x1b7c25d412b9466 0x14a4224878b0256 0x19b476889110ebe) (w 0x4ae22f84610c2e 0x3b4420181ff10e1 0x12643d1812b0292 0x1e8a095c6950c12)))) (q (q (q (w 0x3c141c180d303fe 0x32d2069c12b0932 0x12d2095ca4f0d52 0x285439289c108e6) (w 0x1b7c4aa85a7079e 0x51c0a182d9014e 0x18340398ecf1dd6 0x22e430488bf0806)) (q (w 0x14b445988bd10a2 0x51e0ce8387118e 0x33470485a309f1 0x24dc30680731dfa) (w 0x1824066c92f11da 0x10c43a74169870e 0x98c20341bb8706 0x5a20dfc60d00e6))) (q (q (w 0x406981470376 0x3c420a3c40101a7 0x21c71389e10e9a 0x59c08387f282d3) (w 0x73647888590377 0x3024392895505b1 0xadc2168771039a 0x21c1318a610572)) (q (w 0x23c4192860d00e6 0xe1c47f838311b6 0x51c30488f7116a 0x1a2069c0d30002) (w 0x19b47708863057e 0x376a0a3ce0912aa 0x51c4eb41cd88ca 0x51e3d184990cea))))) (q (q (q (q (w 0xf6c1ec87af0c9d 0x34a426e80030986 0x14a42958b870ece 0x218c232840304f6) (w 0x19b47708ed11222 0x9ea001c1490cea 0x11940ecc4030a5a 0x3b847688003125e)) (q (w 0x1e8c00084990cda 0x34c0008147022a 0xafc1f840038802 0x22cc0ce8ecf028f) (w 0x2044eb81f99182 0x32c22941ff917a 0x81649e8037806e 0x119415f83f100d1))) (q (q (w 0x110c3828ea7040a 0x382404386e312aa 0x3c460642058cea 0xafc01b88ed0706) (w 0x1844039820511ce 0x34c00081ff0032 0x135412740f18006 0x167416141ff88a6)) (q (w 0x231c29681630ae6 0x20445f801903fe 0xc5c45e88b31182 0x125c3a48c1882c7) (w 0x13744b1814d0dc6 0x24f45c387671a52 0x3644498414d8962 0x7fc0a6852d039a)))) (q (q (q (w 0x53600c8163062e 0x14cc1c18ad71505 0x7fc47288e711da 0x58c18b8019029a) (w 0xc069800101e2 0x23e410389d681e3 0x53647a81b111b6 0x373c604830d08f1)) (q (w 0x285452587250d32 0x25ec36f86e312aa 0x16a20b1c3830346 0x1e4c21687770b86) (w 0x2c3c1158bb10f3a 0x115437c85af079a 0xb241038495086e 0x5040a28a5b058a))) (q (q (w 0x51604281628283 0x2ebc4aa87670375 0xe0c4788859033e 0xb2416281450282) (w 0x176c29d853714b6 0x7fc47f8383023a 0x22d419286750032 0x23c40d888db11f2)) (q (w 0xc5c47b88f510b2 0xc0788001029a 0x1c487400381a6 0x24243368019006e) (w 0xc9400085bf0c12 0x23bc4808905116e 0xe0c0df40078006 0x23bc45b8387121e))))))))) (q (q (q (q (q (q (q (q (w 0x383a069c001120e 0x27e4700855f0592 0x2b9404186df04c2 0xe0c192896309ae) (w 0x24040ff890f0107 0x24246c788ef0032 0xc5c4838e5f01a6 0xc45b80bb000e)) (q (w 0x1e5a180038002 0xe0c29684310cf5 0xdc6498c991962 0x182474f8e830032) (w 0x2ee0018001000e 0x1d844f984dd02c9 0x100c2968b05051a 0x5246ce8c93019a))) (q (q (w 0xc5c00c80e31d06 0x26ac0ec40cd9d3e 0x11c6ce8c931962 0x3a0c18b801901c6) (w 0x2ec0038e9f019a 0xc64a80030002 0x206c52380948007 0x1e0ce891110c6)) (q (w 0x11e29385510cda 0xdec51f81ef04d9 0x2ee08a873c812b 0x291c24340cd832e) (w 0x67404a80cd1036 0x3b44131866d010e 0x25630680730c12 0x82c51f8e530fa9)))) (q (q (q (w 0x115c6d085fb1a92 0x25427985b5149e 0x1cc3368ed104c6 0x434023860d0c12) (w 0x183403980870932 0x14f440d40478002 0x13cc0c04095800e 0x25409380cc81a7)) (q (w 0x34c086866d125e 0x43068073010e 0x11e00180470932 0x1e2938551000d) (w 0x31a066c97b0125 0x2bfc4aa84c10e4a 0x206c523817b15c2 0x3540cb8423147e))) (q (q (w 0x1c4318911033a 0x14841ff811e818f 0xb945b340d58266 0x27e403484590882) (w 0x21c436f8955084e 0x34a425c80d50342 0x33406383db12f6 0x1a5408387fb000e)) (q (w 0x218c48885090cea 0x1cf43088ee108ca 0x332003c66d022a 0xcfc0ea40c78a4e) (w 0x41c5b387fb0c8e 0x3360cb83db0906 0x25452d80c71a6a 0x1c49783830bb6))))) (q (q (q (q (w 0x3b8423288631222 0x45439e86111da2 0x172003c10d0cda 0x17623285270aa2) (w 0x16c06e822f0565 0x57c03185210332 0x2561a882fe80c7 0x128406b806303d9)) (q (w 0x4c12c81070076 0x3b8411c805d029e 0x19b408a873d0c22 0x149c066403b812a) (w 0x102469a8a5b1036 0xec49783830bb6 0x1c03a807b0faa 0x45439e86111da2))) (q (q (w 0x43424c8001033a 0x19b443189110006 0x1e0238ee108ca 0x1cc15f803100d1) (w 0x19b47708863000e 0x11c24c80010cea 0x88412740078f46 0x53c1f78b028063)) (q (w 0x201c04b86770e12 0x30c56c81070196 0xee25386490dee 0x149c26e871503a1) (w 0x11e2538be51632 0x4cc02ec611062e 0x1d403d87c70076 0x204253810d0262)))) (q (q (q (w 0x4306819d1182 0x214240805c8077 0x24a433984650262 0x1834192867510c6) (w 0x2fba02ec4a7021a 0x184418b842b1906 0x147c56c856b024e 0xc625380310dee)) (q (w 0x10d40238465103d 0xb8c099841f02be 0x184408a83170856 0x1834086805d0062) (w 0xc003803b0002 0x191409988288077 0x124c2dc851f05c6 0x2b640658574808f))) (q (q (w 0x2d1a02ec4a70ede 0x13742ec812b088a 0x742031c5710d2e 0x1d9c0318527022a) (w 0x68436f8955142a 0x1914463805d0266 0xc5c38e824f0926 0x230423387c70c12)) (q (w 0x129c086813105f6 0x3942144063810e 0x19da034c4a70bfe 0xffc06580a70796) (w 0x206253852515b2 0xd8c1b383831df9 0x182418b849305c6 0x1c7a061c4a700d2)))))) (q (q (q (q (q (w 0x27e4061817102be 0x20409981a10dbe 0x18c04384a70262 0x1c000803b00e6) (w 0x333c215403b8006 0x1824472406380ba 0x1b7c4fc836504c6 0x18c099819f1166)) (q (w 0x1a403988ed0706 0x3ba2031c8b30c1a 0x215c36f85cd142a 0x91408a85270346) (w 0x30e0ce81331946 0xb8c03982210855 0x27e4392836319d2 0x30c0d086df12aa))) (q (q (w 0x22cc476838311ce 0x12242e688e48187 0xc408a807310ae 0x22cc46f81331946) (w 0xc603488ed021a 0xb8c2938a6d0d35 0x1c7424980470c8a 0x23b425383171d62)) (q (w 0x8cc15340c780d2 0xc4063861100e6 0x1a447683830186 0x674086806311ce) (w 0x1c01d88b30002 0xc672f80078006 0xd941318609120d 0x4cc0d086df13f2)))) (q (q (q (w 0x67429888dd0102 0x1cc034890f0706 0x400180310c1a 0x72a01dc007116e) (w 0x45463283350116 0xb2c16287cf085a 0x1a642e087b7056a 0x10ac02386450a4e)) (q (w 0x184418b86850e3a 0x129c4848901064a 0x22dc034890f0706 0x2046f18ce880c7) (w 0xe0c03180730a62 0x22dc0ce8069121e 0xc401d890911ba 0x1e0018001000e))) (q (q (w 0xc6349813705dd 0x1c001858b03e5 0x14d4316818a8077 0x319424940639756) (w 0xc442e5408b801a 0x11bc2358a150ece 0x412061c6df12aa 0x27e04b83d3013e)) (q (w 0x3862063c30f0245 0x33616e82c100fa 0x3563778df9049d 0xccc1448cd90141) (w 0x8bc03940a1878e 0x37611a807281af 0x8da072c27500e5 0x88403940f1854a))))) (q (q (q (q (w 0x47615286ac820b 0x1ca08fc2a516b5 0xa946de41239afe 0x961528024824f) (w 0x1ca03bc2a500ed 0xdb4039412b84e6 0x4de152827c8263 0x1ca0a0c3c500e5)) (q (w 0x26c03941458f02 0x5360ac80728137 0x1ca0a7c3f300e5 0x1f41f84073812a) (w 0x18e315806280fb 0x6204ac02d0fa9 0x25a01bc03700d2 0x56626980cb0f5e))) (q (q (w 0x1ac42be869f05bd 0x52c0e0415f89de 0x4820a5c1dd05fa 0x1c5c4ec87250f5a) (w 0x2742bd41218e36 0x58e1df83f6813b 0x32c0b1809909b5 0xef420581768133)) (q (w 0xe3403640998132 0x378406a406d8bb6 0xdac32140d58dde 0x1af439685d913b2) (w 0x3ae43ac416399d2 0x58e0b1837b0efe 0x59641b88411066 0x23b43ef84b11719)))) (q (q (q (w 0x5c64238ef5108e 0x3a1a0bbc069070d 0x11c405241818002 0x62e04688a90f8a) (w 0x13bc26982670139 0x254c0898180813b 0x43c084885e832f 0x3fe07f8424833b)) (q (w 0x65c18b8b4301a9 0x229c244808d115e 0x10c45088970c1e 0x6862ea808d1152) (w 0x4e44de860f1b29 0x227c047880d0702 0x225c45482bf0342 0x1754046882d0086))) (q (q (w 0x14b409083648273 0x4e630581388343 0x19b404c84a90e79 0x65c3078011022a) (w 0x122449740998272 0x3b4433684908363 0x36c30785d50132 0x36e0088139022a)) (q (w 0x122c4fc82e71695 0xd0c037820d0e06 0xdf41bf8d031332 0x25dc6cf87fb137a) (w 0x41c431891111ea 0x3b4433682bf04c6 0x183c09c808d1dc2 0x33b406d84990baa))))))) (q (q (q (q (q (q (w 0x36e0f3813880df 0x6ee037860f062e 0xc5c0dfc00d049d 0x65c307806f0383) (w 0x122c15d820c8397 0x7361148a5f0552 0x29420eac1c1032d 0xafc5c985a10b4a)) (q (w 0x776188857083b3 0x11bc23589d9142a 0x186c0de879b0f2a 0x79e4aa841a837b) (w 0x1d9c3d6842f03b9 0x16bc10681e703bb 0xe341c581bd0b62 0x176c29684e503df))) (q (q (w 0x22d415f81d5118e 0x22fc46088bd116e 0x65c33a88511172 0x27cc17641d58baa) (w 0x1c9440e846f08d6 0xe0c4ee80410292 0x1e4412588f7181a 0x3cb20f9c907126e)) (q (w 0x116451985290936 0x222c0cf846f0dbe 0x1aec08388050982 0x7342ee85a1044a) (w 0x21dc02081d91726 0x73615f82631246 0xdfc0e68af90e0d 0x3bd447f89bd06fa)))) (q (q (q (w 0x7362ea8263057e 0xe0c2c9881d11e1 0x4540d381cd0912 0x69e17b85d5057e) (w 0x3440d389110361 0x72c17b81f304c6 0x4542ea8447057e 0x183c03781bb03aa)) (q (w 0xe0c0d040d18272 0x23e437d81bf127a 0x75406889090172 0xc5c0cb85d50376) (w 0x211a068c06f0c1e 0x20dc41f8489037e 0x34441788391082 0x183c0cb831700de))) (q (q (w 0xc24036406f8baa 0x65c04c809c80db 0x43472d409980de 0x34609c81150022) (w 0x1c943368c0d125d 0x11f477b413992aa 0x13bc3cb82df16aa 0xafc09c81970baa)) (q (w 0x1bc2ea849901a2 0x36c04ccee10132 0x3bf2068c60f062e 0x33a44de8727172e) (w 0x19142ae80b509ca 0xbe4170852703a6 0x65c27782db0236 0x2640e085d5057e))))) (q (q (q (q (w 0x3440cb860f00de 0x1eb43228874816b 0x1c5c1708527103e 0xd9408d82f9053a) (w 0xe0c27782db0fb2 0x1bec47c893d1d2e 0x2d446080b91262 0x2640e085d501a2)) (q (w 0x1be0cb860f00de 0x33546d8409999da 0xf8400e85a1045a 0x296c530898b0482) (w 0x211c3c2838308ee 0xafc13180990382 0x1bc4178841107e 0x183c0cb8675011a))) (q (q (w 0x7630580170baa 0x2665a1806f8226 0x229c24480d5115d 0x225c450889f1152) (w 0x2640cb85d5011a 0x182c037860f062e 0x2d60898b4280df 0x1074264811b0189)) (q (w 0x225c45488a7057e 0x26403785d5011a 0x74089860f032e 0x2dc0c6406f8c16) (w 0x42450d80d9033a 0x6bc08780ff02f2 0x2abc1a987c0816f 0x2e60d7814b052a)))) (q (q (q (w 0x4408482010115 0x2640e0810f0172 0x23402180b70c1e 0x760378197003a) (w 0x74046803b1059 0x740038cec8087 0x9c00140438086 0x1be00e808d105a)) (q (w 0x1cb441a89d90329 0x5944238c0d13ba 0x20dc23282bf0302 0x1c41788331082) (w 0x744eb804300de 0x1bc00e80068117 0x266743806f8086 0x4140ff871d0031))) (q (q (w 0xc5c02340b78bfe 0x149c01e8383094e 0x211c3c283831a6a 0x20dc41f8099016e) (w 0x1bc41788331082 0x11e021801d0116 0x12dc42381651089 0x20dc41f84650912)) (q (w 0x20bc41c88331082 0x22c021804700de 0xb40a84043803a 0x7404688af0316) (w 0x44c02140478086 0x38a045cb4300df 0x9c00c8037062e 0x11c04cc01d011a)))))) (q (q (q (q (q (w 0x44c045895313ae 0x58c45740478086 0xafc44e895313ba 0x225c44d89ab004e) (w 0x10c089801d011a 0x22a2023c0470116 0x10c04680470226 0x10c037889e8087)) (q (w 0xa743ea4043811a 0x184077817c808f 0x18cc0d583db08b2 0xd8c36385ab0b7a) (w 0x292c10686bb0d26 0xd0c36c89f90f06 0x1b8c1308339067e 0x3ccc5728baf0dbe))) (q (q (w 0xa745238a3f1036 0x22f441e84ef015a 0x186021891110c6 0xce4525867d0d25) (w 0x1f540dc80450dc6 0x1cf4493804100c2 0x275c336883d11c6 0x1cc08681070112)) (q (w 0x1e645a1811509de 0x11a020c043003a 0x18c1c1881b060e 0x2d40208ee0808b) (w 0x11e04680268083 0x10ac17783310561 0x41427784a70c9a 0x18e281845280c3)))) (q (q (q (w 0x10402380610301 0xeca023c043003a 0x1f14030c2db0032 0x20341c0830700df) (w 0x23c44d800109da 0x23444b882d1152 0x11c020801d0086 0xb2c03d85c68003)) (q (w 0x22cc45a87c7117e 0x2392039c01d105e 0x20a03dc7cb174e 0x1f443eb81490806) (w 0x20fa041c7bf0f9a 0xb2c5d38c0d01da 0x5c4039807b0106 0x6403081ff0cd6))) (q (q (w 0x10c4eb8317003a 0x60400080470082 0x18416a843a8003 0x1bec47c88e709de) (w 0x275c00088411262 0x10400e80430302 0x44c0134001808e 0x11e0008041011a)) (q (w 0x292039c7bd0001 0x6404c80610cd6 0x74021808d13ae 0x10603980470082) (w 0x602081130001 0x234452866d004d 0x254c066806e8083 0x1c944b9866d0082))))) (q (q (q (q (w 0x2294406838119d2 0x225c454808f1136 0x400e8043011a 0x1c940c18692808f) (w 0x1f5430f80b10b56 0x128471381850f3a 0x1c2404382bf08ba 0x20f401784ef16aa)) (q (w 0x1e643368ee10f46 0x1be000801d0086 0x22f43e3846903f1 0x74460882f1166) (w 0x1c245aa40738002 0x20e27784a700f7 0x7403781810a8e 0xfac040408b8086))) (q (q (w 0x91c35884ef0cee 0x22f4039820708ba 0x604460882f1166 0x10c00e800100de) (w 0x33a44ab82d68103 0x60400e80690aba 0x1b7c0e2893c8133 0x207c652817b00d2)) (q (w 0x10c00e85390c52 0x22c0c0806f0002 0x403780990102 0x2404140818116) (w 0x7403781810102 0xfb43f0406f8086 0x1ebc349864f05de 0x21c2ef892f0672)))) (q (q (q (w 0x25dc15f84ef008a 0x3b843d188bd11ea 0x10c000801d0cda 0x740308072808b) (w 0x1ce0c0806f0086 0x114021801d00c1 0x5ca040c06f0302 0x24ba045c01d08fe)) (q (w 0xfc44bb87d50156 0x6433584530116 0x114039804309de 0x3244540806f0302) (w 0x22e00e80010102 0x24a449e838302d1 0x19ac045845311ce 0x7402184ef0032))) (q (q (w 0x1bc0c0804500e6 0x11600080811502 0x1843358c9107e1 0x210433682bf0032) (w 0x604022883d1066 0x400e804300de 0x600b80470226 0xec01340439ec2)) (q (w 0x7404680070006 0x1e2da82a28007 0x2d5412384cd0ab6 0xee2778001003a) (w 0x64c1238545000d 0x400e84a1017e 0xbc03d400789de 0x1e277801d000e)))))))) (q (q (q (q (q (q (w 0x25dc21d8609124d 0x19b4043800711ea 0x13bc000801d0f46 0xce45d682d6800f) (w 0xec1bb855d0d26 0x1c0bb830f06b6 0x10c000818109de 0x2001c003003a)) (q (w 0xae40da40078c12 0x309c4ec8725056e 0xd84099871b0e2e 0x10ac13182e300ba) (w 0x209c0038317107e 0x10c31288331072 0x211c1c1808d105a 0x20f441b866d02ee))) (q (q (w 0x20bc0c08001003a 0x179c23c402f8006 0x170440e84e109be 0x1161c182b713de) (w 0x2cc52a84df0e21 0x1143c640478706 0x3240238343067e 0x4fc1318cfb1b8a)) (q (w 0x341c0908609107e 0x211c1c1802f106a 0x19d441b866d02ee 0x744198839105e) (w 0x20b40218625107a 0x40c08003011a 0xce432281e0805f 0x7ac349868b088a)))) (q (q (q (w 0xec1bb8cbd0706 0x1aa40508847048e 0x33b40bb830f06b6 0x46401784ef149e) (w 0x20bc000801d0c4a 0x6040468003105a 0xbe0ab815a8007 0x217a001c0170005)) (q (w 0x114461a40398072 0x11605a80028077 0x40bb802d1879 0x225c0cb80450006) (w 0x227444f801d1136 0x10e021808d0082 0x100c0e48d951ec1 0x10444e8007114e))) (q (q (w 0x444f8043101a 0x23400e889b112e 0xc3c00c857a800f 0x1c022801d0992) (w 0x44c0208001032e 0xe1ae80018006 0x2003c3950001 0x9e4000401d84e2)) (q (w 0x10e2f180008083 0x2022c16f0001 0x584000404782da 0x1be0b5800080bb) (w 0x2039c36f0001 0xdc4000407b82ba 0x22e1ba80008103 0x2046c3730001))))) (q (q (q (q (w 0xde400040998736 0x29600182ea8143 0x2055c2f50001 0x39400040498092) (w 0x2c61cc8000815b 0x2059c3970001 0x2f7400040b78c7a 0x32608e80008173)) (q (w 0x2068c54d0001 0x2b3400040d59822 0x36e09e800081b3 0x2071c76d0001) (w 0xc13240e58db6 0x3b666480008007 0x2077c1a90001 0x1cdc00040ff9ac6))) (q (q (w 0x43e39f80008213 0x208cc7510001 0x73c000411b8246 0x4860c48000823b) (w 0x203bc0770001 0x84c00041238fb6 0x1fe03f80008273 0x2048c0910001)) (q (w 0x94c000412b8256 0x5263d08000827b 0x2079c0f30001 0xda400041318262) (w 0x55e0f8800082a3 0x2010c0210001 0xb3c000415b834a 0x5860ef800082bb)))) (q (q (q (w 0x206fc0df0001 0x123c0004137826e 0x5ae72a800082d3 0x20a0c1410001) (w 0x37440004145828a 0x26e04d800082db 0x20b7cf310001 0x3c0004171838e)) (q (w 0x5560aa8000801f 0x2015c02b0001 0xf54000414f829e 0x14e029800082e7) (w 0x20bcc2570001 0x164000417b8386 0x600f800080b3 0x17542158073100d))) (q (q (w 0x2d0c4eb8317015a 0x1b5c2e28202803f 0x254a039c4a704de 0x1a62ea8b4300d2) (w 0x1cc332865104b1 0x1ce36b871d094e 0x19dc0ba83ef025d 0x32c04b80b3031e)) (q (w 0x2c08b81910432 0x22c403824515b2 0xc74032400b894e 0x19c46498cb11b3a) (w 0x1c5426e8689192a 0x2c02e80450086 0x1c7436b807307f6 0x5e4013826f0856)))))) (q (q (q (w 0x7c5a189d7062e 0x2e00b80690baa 0xc5c3cc80ab0855 0x55a00fc9d70016) (w 0x512032c35101ae 0x1a60248171021a 0x2ea039c00b003e 0x4c402380978cda)) (q (w 0x8400580730142 0x3f205dc00b003e 0x84414c80dd0052 0x17c409883a501af) (w 0x2ac06d87b1021e 0x19403980910176 0x2c4eb8317003e 0xe43b2400b9ec2))) (q (q (w 0x1dc42c880d8803f 0x3b746948403188e 0x13746498d9d1d3e 0x1dfc27f829706f6) (w 0x125c0bc80cf0032 0x275c18b8b43049e 0x2c4a98cad0baa 0x50c14180028073)) (q (w 0x331c58285c9010a 0x28bc4f987b905e6 0x34d43b887670dce 0x176c201852d0ae6) (w 0x36746588e9f08ca 0x32b44eb8c991926 0x5c00580390baa 0x3992a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120407933051018),(1,1080987068086337582),(2,297137347494770285183347638311),(3,16980091061),(4,8855450586803382140958),(5,123160000446510),(6,1728719),(7,136901479989383),(8,14698537099),(9,98967590600843),(10,98967590600851),(11,33),(12,121510666289266),(13,1121515066619011186),(14,15772000427),(15,9150593967491581558918),(16,16711606451),(17,309519165923789312967666040849),(18,11208302639),(19,120408737988662),(21,129204093247634),(22,10671595665),(23,1010265462141132823406800273433),(24,9187564034978634891448),(25,1121530462734835865),(27,1139547610694664306),(29,247613398103517349160107237410),(30,9298167939323516395550),(31,519997686546122406629257347206),(32,15771984011),(33,98415552807026),(34,14698111115),(35,14698111123),(36,11611234350),(38,37782879903088132489469969),(39,5111761502069503500052271492104224),(41,138550747037810),(43,8154442781860782784658),(44,1139531114530275467),(46,14698127515),(47,507612241893141447603477659787),(48,75264487721595823461638258),(49,9335174021314071699570),(50,136901479964718),(52,136901479981102),(53,1121528810715816089),(54,61147023404446352143336129904047947810),(55,14698143899),(59,8633769856713981050927),(61,10537361547),(62,34155954793723862473629713),(63,129204562944139),(64,12617924778),(65,9187491979584492650610),(68,15100739608),(69,12617859226),(70,12617924762),(71,123707273224246),(73,12987016787981905813536),(74,87421711335440),(75,100615112966259),(76,16980091037),(77,1302574),(78,9335174021313937924211),(79,116562125750425),(80,11946770586),(81,10671439896),(82,1378164161628233746),(83,2914918868504595922975),(84,37783101309053560886132765),(85,12282388594),(86,11476754478),(87,123709286916303),(88,16980091053),(89,12684992669),(90,1302643),(91,124258908299378),(92,129207382007947),(95,132506252378321),(97,3200327097113337301317755208825443255392542752),(98,1121530463741812936),(99,9187564039927242539122),(100,828762948025335855),(101,16711885004),(102,11142342383908612857873),(103,9335174017464841478258),(104,1139539913509396685),(105,1135044011469906035),(106,139103993299117),(107,57128497264338410023239726),(109,1139547610090496114),(111,139103321907373),(112,124255217016946),(113,120410617757835),(114,136904365744242),(115,12282323082),(116,15385147569556775731229),(117,139104395567159),(118,120409141100703),(119,100617327837352),(120,92370185011247),(121,12281856078),(123,1771099123350495289358),(127,129207314825355),(130,1859630),(132,134155586691186),(135,103366375325810),(140,101167352037490),(141,103365704048686),(142,1139511322314227851),(143,828762948696866863),(144,103366375071858),(145,100616723710066),(146,14832836817),(147,594274089346003109689253003311),(148,851206719999827982),(149,131953677172782),(152,120408469757998),(154,124252666609747),(155,8633923003842873409583),(156,8043591158639566766236),(158,16174719090),(159,8634058098081557733406),(160,76471310310610785356628014),(162,94018043166766),(163,4169428075405744922638),(164,129205234032779),(165,1121520016166215837),(166,6383339152709354840110),(167,76170591380611688558993454),(168,139103456174248),(169,139103053611165),(170,100616723734642),(171,136901547188390),(172,76473745650157773886423155),(173,103366375030898),(174,1135030261802688605),(175,9298280541413325406323),(176,12282126450),(177,626472919717040038660368883744),(178,42041886280968200050169602117076254750),(179,479138343840596640478122039811007288967193),(180,15167807602),(181,139104395952301),(182,113810125070481),(183,100617327558790),(184,1121496924073320583),(185,139099832139930),(187,1139547611097317490),(188,16107061360),(189,103366442541170),(191,1013431426220671090),(195,139103321661585),(205,34155733486838173957218329),(217,10551947454772330766350),(219,986368592005087346),(222,170161124192880507379784287869516688785440),(223,1139547610090692722),(224,1139547610627563634),(232,579424250811919991410277793906),(235,12281913441),(236,91278068831512751589679146),(237,109412398870107956041179215),(238,4594123672021501247663737600865965848240980000),(242,9150670544632393170960),(243,124836533147763573921153055),(247,6277837418561547017912046134495833545976420494510030686781471),(250,1116979579207491614),(251,2914855809863475519513),(253,91819019944070),(254,94018043199622),(262,14905419600110310195234),(263,92918531571846),(264,95117554827398),(268,5111746643766533032005462230925468),(271,1121528813467664584),(275,6973225070624206225439),(280,91282754745888277596069930),(284,1139547611030020277),(286,7969939295831846011032),(290,120960977158258),(291,1121520016233709768),(295,1139547610090717298),(298,116562259992721),(301,131957100494895),(308,9335174016363585175666),(325,1360181098931675150),(329,67706561197861987200262158),(333,123155906756641),(334,15100780689),(336,626472924402940925382088851629),(337,9298280537015010918515),(355,11807033199947459985440),(361,1139540462124204220),(368,1121530463741739208),(372,1139547609419292786),(375,128107601871054),(384,995415378242396298),(389,563003285641297949),(394,103916131229862),(395,1917155),(396,76171514195235423015723123),(398,138548934918205),(400,2213820975621899239441),(405,29319845682389375690997777),(426,1121516714007257202),(429,1085491220020134002),(450,1013397887357427826),(464,1121520016233693344),(468,898782251622495135889449672765),(475,138549136539772),(484,1012731670813146644380595273760),(495,123705662570529),(504,34155954793723862473629710),(506,14942313110800872046621),(509,1121520566727778418),(510,9335174026812032729202),(525,122414291183444772698456095),(532,1121530462131077326),(533,124259512238194),(541,4564076983260720467581598351704078),(542,12282339466),(546,9187564045973415370897),(551,98967590600819),(555,1139547609419407541),(594,120410819158130),(595,14698569842),(597,9335174029559335420073),(598,139102516559986),(599,981901281160478835),(606,819740902477504566),(612,15101272246),(613,76171514195235423082831987),(615,100065357152390),(617,1121516167875862643),(629,119860794826867),(637,123155973750880),(642,66497856833785376866967579),(643,1116994424695849128),(649,4169319975268645077023),(695,7600878292668508332047),(707,9150296712870456139806),(708,134155586650226),(709,1859699),(729,13282196222757367775272),(732,134155586912370),(741,12987070831177367224352),(744,4543695553870128572376666044727432),(746,1695790),(751,2066251526631850197006),(754,2914833288017047978015),(756,34155069241904340769439775),(759,106390084321065885076414496),(763,134705409843314),(767,139104933027954),(770,1058466873409732722),(784,134704335839346),(785,136351723233310),(795,136905641074802),(796,120410080493682),(797,9187537010630480781426),(806,1121520016971898994),(807,981903480251269235),(809,124259109585010),(812,34155733468823775514845216),(813,123617277192007762168791065),(815,136904366006386),(816,2031671),(821,9187559533578030284881),(827,120411020378226),(829,15348200029416728420384),(846,9335174029561348718773),(850,130307833176253),(862,34156139337725794039750688),(887,1139547610090455154),(891,136903493533810),(894,14698569910),(898,3481903),(900,118761350373582),(905,3383607),(919,4169432579003828797472),(926,80273610948710),(928,819754099772031030),(938,37783101309053561758670880),(940,1139547610761625714),(945,120407999996018),(951,128107802738802),(954,1062978718233084019),(962,8855491084563197567006),(972,2031731),(977,13825368142),(981,508950192628949009),(988,3383659),(1001,120960977551474),(1008,65894427117316265853124723),(1027,8634062628074497851506),(1038,37783211944481457986469920),(1040,13577366650333239574575),(1063,819735405792378934),(1069,981864992377716826),(1080,24181431311140196295327758),(1191,16644964464),(1193,2031798),(1194,3383583),(1204,16644833376),(1205,3547457),(1209,3383599),(1214,4169216388078565064718),(1221,2213825487468602114080),(1228,1441214006924009504),(1237,8855364996965891448886),(1248,1771099121151472033806),(1252,270242368069033998),(1259,1925166),(1260,3514721),(1264,2213825487468333629454),(1273,3383643),(1290,3416445),(1291,11806425144171730042905),(1313,252227969559552014),(1317,3481969),(1318,1135030266030686301),(1319,1121528812863414441),(1322,4612208486565724749856),(1331,136351656902713),(1344,131951059410991),(1348,13577366650333239574576),(1365,23879015370781403396653070),(1388,120410617782426),(1396,1441220603993653277),(1400,13356005721448725102666),(1413,1121530462131069129),(1441,1491059),(1446,1121523865061089449),(1447,13577312604388260962351),(1450,136904298954960),(1458,131957033336999),(1463,1121520016367927496),(1479,34155069322960886986653713),(1481,1360149213027319846),(1488,309519165923766794971811274812),(1503,4612208486017445126173),(1508,1558361475721683018),(1510,14020088509751939129436),(1521,1135043461982617789),(1522,3579082725447983947802),(1527,136903292166328),(1537,175934275977248),(1562,14905419600110645796898),(1571,29319845736440270149992480),(1579,10551947455322220896270),(1595,1135039063399309484),(1607,711647911263723535),(1609,13825917006),(1610,15033876576),(1612,16107618416),(1620,1661890388665163808),(1622,12215107614),(1623,1657386792527921199),(1624,16912924796),(1639,1974499),(1640,76170628652458287555674268),(1646,7969939295830436675730),(1652,1441214007192444960),(1654,10604142622),(1655,8892393620597372297385),(1683,7600878300365559554063),(1685,4612208486565456117789),(1689,981899631557959818),(1690,309519165923789313519502458912),(1739,1008905284121591904),(1742,15704965226),(1744,98967590600806),(1749,34155733486838173420224543),(1752,1621361843598065703),(1754,2914801762269296590879),(1755,30789479948305),(1765,37783211944481459865616416),(1802,235847391895566),(1803,4169319978017424146463),(1811,238046415151118),(1826,1288072927291637791),(1837,80273610948723),(1839,15033327712),(1847,34155733486838174024327200),(1848,12214992912),(1853,309517351944682983435171766286),(1859,16644292638),(1869,23878388113937700028153887),(1871,14631223386),(1875,166029410197518),(1890,32342344752912628957028366),(1891,32342344752912630030786589),(1896,15704416362),(1902,12215058456),(1904,16107069552),(1909,264946977058585738679398121486),(1948,69291121041790809157195973726378098714),(1968,1974318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2565408 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa01cc1530331 0x5045f140039ec2 0x7c0a2812102aa 0x4243298115021a) (w 0x275c18b87990156 0x5c40a2401f8006 0x2c408d40738092 0x840404015802a)) (q (w 0x1cc3368da10162 0x560328239002a 0x76c4f986310a19 0x34d404983a90ece) (w 0x23d449784030a5a 0x5433687a31da2 0x275c2ea800b0256 0x397c7b08003003e))) (q (q (w 0x3ce433d4015802e 0x554099837b149a 0x125c0398123021e 0xc5c37780b7021a) (w 0x111c055800b13ae 0x547b0812b01e6 0x2e82039c003003e 0x8440a7812302ba)) (q (w 0x43408a84970092 0x1bbc05b8d9700a6 0x275c18b890701ca 0x194005807311de) (w 0x3d8409580f30156 0x5c001801f002a 0x129428f40038136 0xe3c1d7400b8a82)))) (q (q (q (w 0x56047880d115e 0x7e0408be30b11 0x1262538bef16dd 0x1ce27587e10e11) (w 0x1c2403984c70189 0x193a039c4ef09d6 0x2d541df82a307da 0x1ce2778073048e)) (q (w 0x5fc1d0812d0479 0x1934253842b0092 0x1754042c08309de 0xc4a98b43020a) (w 0x24e58580c48123 0xdec64987ab1ce1 0x1c240498621011a 0x640bc806116aa))) (q (q (w 0x2ee31b82e0811b 0x2442ea8f610119 0x32b400189531686 0x100c5c78e70811b) (w 0x324c6ce8e9f00c2 0x23465681331932 0x17544eb80910992 0xc4a98b431ec2)) (q (w 0x39c046c09b002e 0x1e640914091815a 0x232056c08d0122 0x84050406980d2) (w 0x36618c8156818b 0x23405680690189 0xcdc18a8506815b 0x50408a81fb041e))))) (q (q (q (q (w 0x2ac087815501c2 0x24405683170f32 0x7a062c9d7011a 0x3143cc80ab0ca6) (w 0x2444eb8317011a 0x113a034c069003f 0x194048c0df0472 0x11c022873c818b)) (q (w 0x11c2ea8072808f 0xc062866d022a 0x11e00f80ad011a 0x3342062c0d7021d) (w 0x13bc083806103d6 0x17541d280c50262 0x1bbc329815501c2 0xc5c023810f01ca))) (q (q (w 0x7c00180ad13ae 0x57a023c069011a 0x1140b7814d03d6 0xd4c056806900ba) (w 0x3bc06f80d9065e 0xc00f80ab00ca 0x37c0398047011a 0x11c05580ef0baa)) (q (w 0x23400f80650006 0x1aa001c09b1ec2 0x1043ba401f86ae 0xa7c63b40478832) (w 0x11402080470116 0xd4425540458172 0x34408a8e5b00b2 0x1dd2023c10d0b16)))) (q (q (q (w 0x7406a85f50602 0x760868e5b001e 0x2043d1837b1c2d 0x11c00e80410042) (w 0x765a18ee10006 0x397a022c045012d 0x2840ae87a31b56 0x45472d80210082)) (q (w 0xc5a1801d021a 0x2d9200ec7991dc2 0xd445a681570b76 0x11e27780910083) (w 0x434023804500e5 0x765a1801d0f32 0x1161a083890759 0xc12d801d19d9))) (q (q (w 0x11e12d8002803b 0xafc4f0806d12f9 0x16ac1518b5480b3 0x13bc4108caf08ba) (w 0x1e003869c80cb 0xd44157822302ad 0x1cf4050811d04ba 0x1a608681150042)) (q (w 0x17ec150844505a5 0xd441a68da10162 0x1a6034800280d7 0x21c0348e150e0d) (w 0x1a60018b430cda 0x1ec028804b0ba1 0x1a408a81070e7a 0x1f540358157004a)))))) (q (q (q (q (q (w 0x43433682b5057a 0x960018b43003a 0x3dc1bd825d0101 0xa2a010c0211392) (w 0x4cc392817312e6 0xd342ef83b11b42 0x82025c33906a2 0xc5a18087004a)) (q (w 0x115c00940218f46 0x434277873d149e 0x8406f800f0cda 0xf22007c01d1686) (w 0xbc15b82b902ce 0xec432d83ae8027 0x1c943b3802f0026 0x41c0d187fb12aa))) (q (q (w 0x864888863010e 0x9639287670025 0x19b449780211209 0x13bc10f40218f46) (w 0xc007802101a6 0x33b43cc801d1686 0xe200ec60f001f 0xfc0f6809900f6)) (q (w 0x55c11189c08043 0xbe49482bf0096 0x11ac3fd84df0009 0x241408383e10b96) (w 0x1644108065195e 0x1e74017892f0bb6 0x19d41928e270ee2 0x1cf400888f510c6)))) (q (q (q (w 0x164948115021a 0x11d407a84af0041 0x27408383c300ce 0x43408a8159000e) (w 0x3c00884d31686 0x137432282e0800f 0x241429685cb179a 0x285452589d900ca)) (q (w 0x176c393872b0e5a 0x3c2010c929125e 0xce40ab84cb042e 0x1c49480211332) (w 0x1403a80790faa 0x134c47a801d1da2 0xc086873d0022 0x3c5a181150cda))) (q (q (w 0x33b43cc800f0c16 0x1e1a98156800b 0x1605a80170009 0xda007c53d0151) (w 0x864a9801d800a 0xbe41b85870cb1 0x177c12e81330245 0x3cc01780870bd2)) (q (w 0xbe00182bf000a 0xce40fa822702f5 0xc15f802f0073 0xa6c4a7800501e6) (w 0x3cc7228002805f 0x2554743803f800a 0xf7c00189990e4a 0x3cc0bc82bf0072))))) (q (q (q (q (w 0x182401783df0006 0x7600e8021000a 0x863f8833b1135 0x1c944aa8e451925) (w 0xc656802f9332 0xe600281790536 0x325445289ab07e1 0x5e415f80871d36)) (q (w 0x860108003000a 0x12e3f1833b1059 0x8614d80390042 0x227c3f58013115d) (w 0x244401240139142 0x19c46588c951dba 0x1c943b38ea70026 0x391437189550e0a))) (q (q (w 0x82009c0871486 0x182464c40218c12 0xbe6568003005e 0xbbc4068497177d) (w 0x1a4c74f808f0c8a 0x1324024833b0d1e 0xce400e8cb11dba 0x840178a67000a)) (q (w 0x8600b802f0096 0xe94157825d02a9 0x5ec10b82150446 0xc00280c90232) (w 0xdec08a815a805f 0x1c940178339075a 0xfc37189550e0a 0xc00280f3010e)))) (q (q (q (w 0xf426e86048073 0x5e473786590a4e 0x1407980030c12 0x9744c5404b906e) (w 0x21041d282bf02aa 0x85c10a822306f6 0x32408c817b0c12 0xa6c01c804b0672)) (q (w 0x740108003000a 0xce44cc81788097 0x25543828725005e 0xc043803f0dc6) (w 0x182028c00501e6 0x33400487bf0106 0x266439289731d0e 0x210441e800301e6))) (q (q (w 0x102004c0050c12 0xce40fa80c909de 0x7400180510012 0x14010804b0c12) (w 0x58c1494009802e 0x140bb8179057e 0x254c6498003010e 0xcec009401d8536)) (q (w 0x169c0128db48027 0x100c72280a712aa 0x228401388a51d3e 0x325476e8013109a) (w 0x140018d9d1962 0xa6c004801d1926 0xc0bb81648027 0x32a45a7401d800a))))))) (q (q (q (q (q (q (w 0x14001878502f2 0x4e0098cac8043 0x144c0bc817712a5 0x30d2020c0050006) (w 0xfd445682c7008a 0x25541ee84ef0e4a 0x21c4555843b1dd6 0x2034201813b18ae)) (q (w 0x229c013808f113a 0x21c020884d1142 0x246498003000a 0xa7418e40418026) (w 0x19c40fb8db71ce2 0x2032022c0030676 0x9c047889d1cf6 0x21c02288a7115e))) (q (q (w 0x10464980050006 0x5c00980090112 0xc5c06d4013995a 0x88c08c4041800a) (w 0xafc4cc82ad0672 0x189a022c0050006 0x46412681d703ca 0x4e419c82b5057a)) (q (w 0x26435083ad075e 0x15c0b5813706f6 0x25a405b81090856 0x5e40b08ccf027a) (w 0x2ac00184ad0082 0x1c143928045000a 0xfc04386e312aa 0x4c07980030012)))) (q (q (q (w 0x3a1a020c29b000a 0x76020829b003a 0xdec090843d026d 0x21c0178339075a) (w 0x1c1400280f30006 0xfc4aa87250dc6 0x4c14d801d0012 0xce41bd817a805f)) (q (w 0x1e140bc80210d7a 0x8600280f30006 0x25ac0128c030191 0x13743b089f3149e) (w 0xf409f8c470a1a 0x2dc2158497106a 0x3cc0558003199e 0x20dc0108839104e))) (q (q (w 0x1f8c743800500a6 0x2414d801d005e 0x13541ad401d8026 0x2dc215865300ae) (w 0x140558161199e 0x24009800304b6 0x4e0898009803a 0x3fc08881fd0001)) (q (w 0x66a000c4a70216 0x28c1db884f0a5a 0x42c08884fb10b6 0x32c42f78e9e803b) (w 0x33a439689d9192a 0x5c00e814906f6 0x401b81790006 0x254c64980050012))))) (q (q (q (q (w 0x3b40c781ac803b 0x2b6402d80550432 0x129c31c8245100e 0x74023402180de) (w 0x9604a831c803b 0x19144f98bc90b71 0x941d68a550e4a 0xcec201852d0656)) (q (w 0x3b746588e9f0ce2 0x5c00280031b3a 0x27cc5e48428805f 0x34ac39284dd0c8a) (w 0x14b400b8ae90616 0x108c01d881c806f 0x138434780310c8a 0xc600b84dd09be))) (q (q (w 0xc462381351b95 0xe3c01b8339067e 0xcac3e2802d101a 0x22bc44e84030a5a) (w 0x213445088a70fd6 0x5c6678003005e 0x18240bb86f70042 0x2464a8c93000a)) (q (w 0x1d8c403401d803a 0x254a010c06f01da 0x14000401d803a 0x15bc15540018012) (w 0x34cc2eb825d1726 0x17dc30e807f0bb2 0x1c244b98a4b0c76 0x19ac392872b0126)))) (q (q (q (w 0x6450b82bf16aa 0x224277817900c2 0x24001801d0c12 0xb600b8001000a) (w 0x643e2866b00f9 0x226c002800300c2 0x22a415f88a51152 0xc3048001005a)) (q (w 0x96c000c953003a 0x33bc1ac402d8006 0x124010876f0d4a 0x2fc09e806f0106) (w 0x1bc000800b005a 0x600e80050012 0x40028661004d 0xb400280c68003))) (q (q (w 0x4c4a98001003a 0x2004c60f0003 0x140048317037e 0x422380f312a6) (w 0x4943e9400b800a 0xf5c014840b08b6 0x10ac66e80430196 0x111c07984a702d2)) (q (w 0x2418b8011000a 0x82405240138002 0xf846d885b3065a 0x32bc0a1870f0efa) (w 0x292c0cf841b1512 0x1c9439589550e26 0x19c419d8a1710c6 0x176c00182bf000a)))))) (q (q (q (q (q (w 0xe2c2858754803b 0x16742d8820d15e2 0x106c0ec8caf04be 0x25cc3dc8a4b033e) (w 0x176c392872b12aa 0x79c2d781dc8043 0x227c106852d037a 0x541a1833f071a)) (q (w 0x1401083b1075e 0x21342ed8003057e 0x3a7c00e88a51142 0x3cc6ce8cb11dba) (w 0x32b40028001088e 0x111c07981790012 0x19d400580050002 0x254c000860b0026))) (q (q (w 0x14000844701e6 0x140e0400b802e 0x4408880768027 0x24002800300de) (w 0x1d52008c0010016 0x3254011852d004a 0x246ce80131962 0x326415f80111d3e)) (q (w 0x2c305844701e6 0x7600180050002 0x2d5418e85270ea9 0x208422e801d0296) (w 0x19c450b872b1496 0x3b740098cb10006 0x3674005860b1932 0x422380f30012)))) (q (q (q (w 0x12f43aa401d800a 0x3254027852d02da 0x246ce80131962 0x326415f80111d3e) (w 0x2c305844701e6 0x7400180050002 0x1c9c29380e88017 0x2bc00a8b55101a)) (q (w 0xafc00e800b011e 0x32c464c8d9d0cbe 0x2418b860b0026 0x422380f30006) (w 0x111c0798953000a 0x600b80050002 0x14b40cf80c317c9 0x5442fa87588013))) (q (q (w 0x1400d82e904d2 0xefc05d400b8002 0x3ec07f81b68023 0x140008355094e) (w 0xc2898c928027 0x51a00dc00502f2 0x226c69388a51356 0x140bc8c950036)) (q (w 0x763078cad0006 0x864e083291485 0x74011c1070001 0x8540aa83a4803b) (w 0x56c08f802b042e 0xd4c00380f90206 0x1405580010006 0x1c01c8e86800f))))) (q (q (q (q (w 0x76304801c800f 0x2e002800b07f9 0x6e304860f0035 0x33442c0848d0021) (w 0xe3c19087c503d2 0x22bc047880d0276 0x4c005801b113a 0x400280030a06)) (q (w 0x2005c953003a 0x2c656401181f6 0x974094810e8017 0xfc37187050462) (w 0x140798c8f088e 0xca009c0031502 0x6e00080050bfe 0x21142d686230e5d))) (q (q (w 0x21043df84690036 0x61c5408013107a 0x3cc00e86090002 0x1c00180050016) (w 0x93a003c0170016 0x2e18b80050dfa 0x74407184330ad5 0x129c07d842b0086)) (q (w 0x141fd800106aa 0x324a005c00b062e 0xf2c1ff809f014e 0x129c33b863915b2) (w 0xfec001800109ee 0x2c02e8005062e 0x34067400b800e 0x360008005049e)))) (q (q (q (w 0xa4401a805f099d 0x4cc09380c1017a 0x44010800900ea 0xc0028179057e) (w 0xdec038800103c6 0x206c3aa809f04aa 0x3c2968c931222 0x32c42f286710bb6)) (q (w 0x367464a8e9f009e 0x40bc865f057e 0xc5c0068003000a 0x26003800b0cea) (w 0x407584f704d1 0x324a007c00501ca 0xc40d860b1d8e 0x3bac2828e708023))) (q (q (w 0x646498087009a 0x14b400080050006 0x182c009c0b31d3e 0x32c43388da10022) (w 0x7c6ce8c951d3e 0x3c00280e50002 0x2c00383170012 0x176c0f787548013)) (q (w 0x3415f88af0a5a 0x213433a80051152 0x2294001889d1142 0x1430580ce801f) (w 0x3b1440640118002 0xc693889b0026 0x7c3a0860b113a 0x3940078011115e)))))))) (q (q (q (w 0x2444f88a7062e 0x1400380010016 0x5c0118953195a 0x400280628013) (w 0x2c2a2800c8017 0x24003831712a6 0x140f483848017 0x212006c0090002)) (q (w 0xfec000864d013e 0x1c18b8009000a 0x1c944aa81b2800b 0x840478015101a) (w 0x39c474f8079057a 0x2c004800d000a 0x5c65689530006 0x81010046))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h59 h75 h95 h96 h97 h107 h111 h115 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2565408 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3937,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z866 65) 82),Z1854,Z2800⟩,⟨⟨Z315,Z4022,Z315,Z315⟩,(R u18 Z1077 18),Z2051,(R u59 Z3081 59)⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z4133,(R u107 (R u75 Z545 75) 107),(R u107 (R u75 Z545 75) 107)⟩,Z1288,Z2267,Z3536⟩,⟨Z695,(R u32 Z1503 32),(R (R Z2486 u111 111) u128 128),Z3801⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3958,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R Z916 u66 66) 82),(R Z1903 u97 97),(R u119 Z2891 119)⟩,⟨⟨Z345,Z4042,Z345,Z345⟩,(R u82 Z1121 82),(R u107 Z2091 107),Z3221⟩,⟨⟨(R Z587 u11 11),Z4150,(R Z587 u11 11),(R Z587 u11 11)⟩,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3604⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1547 u96 96),(R u59 Z2603 59),Z3849⟩⟩,⟨⟨⟨Z194,Z3977,Z194,Z194⟩,(R u18 Z974 18),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z403,Z4061,Z403,Z403⟩,Z1192,(R u34 Z2137 34),Z3339⟩,⟨⟨Z630,Z4166,Z630,Z630⟩,(R u32 Z1407 32),Z2356,Z3661⟩,⟨Z786,(R u98 Z1737 98),Z2710,Z3899⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4003,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1032,Z2016,Z3015⟩,⟨⟨(R u65 Z450 65),Z4107,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1233 u96 96),Z2241,Z3463⟩,⟨Z654,(R (R Z1469 u31 31) u61 61),Z2376,Z3741⟩,⟨Z812,(R u34 Z1811 34),Z2762,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3942,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z891 18),Z1875,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z328,Z4027,Z328,Z328⟩,(R u18 Z1087 18),Z2055,Z3113⟩,⟨⟨(R u75 Z550 75),Z4137,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u18 Z1299 18),Z2276,Z3543⟩,⟨Z707,(R u32 Z1512 32),(R (R Z2537 u97 97) u115 115),Z3809⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3962,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z936,(R u34 Z1916 34),Z2912⟩,⟨⟨Z350,Z4046,Z350,Z350⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2103 107),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u75 Z594 75),(R Z4154 u115 115),(R u75 Z594 75),(R u75 Z594 75)⟩,(R u59 Z1350 59),Z2330,Z3616⟩,⟨(R u75 Z755 75),(R u32 Z1620 32),(R Z2617 u55 55),Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3981,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z998 82),(R (R Z1979 u47 47) u55 55),Z2977⟩,⟨⟨(R u1 Z423 1),Z4079,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1200 32),(R u98 Z2154 98),Z3380⟩,⟨Z634,Z1418,Z2361,Z3684⟩,⟨Z790,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z281,Z4008,Z281,Z281⟩,Z1048,Z2021,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z462,Z4111,Z462,Z462⟩,Z1259,(R u107 Z2252 107),Z3488⟩,⟨Z659,Z1478,Z2380,Z3759⟩,⟨Z821,(R u98 Z1826 98),Z2776,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),Z1887,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z332,Z4031,Z332,Z332⟩,(R u82 Z1103 82),Z2059,(R Z3121 u123 123)⟩,⟨⟨(R u107 (R u75 Z556 75) 107),(R Z4141 u115 115),(R u107 (R u75 Z556 75) 107),(R u107 (R u75 Z556 75) 107)⟩,(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3561⟩,⟨Z716,Z1525,(R u34 (R u18 Z2560 18) 34),Z3823⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3967,(R Z164 u2 2),(R Z164 u2 2)⟩,Z949,(R u98 Z1932 98),(R u59 Z2926 59)⟩,⟨⟨Z369,Z4051,Z369,Z369⟩,(R u119 Z1168 119),Z2117,Z3318⟩,⟨⟨Z617,Z4158,Z617,Z617⟩,(R u75 Z1370 75),Z2336,Z3620⟩,⟨Z778,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2654,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3985,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1008 82),(R u119 Z1987 119),Z2994⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4093,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1214,(R u98 Z2163 98),Z3434⟩,⟨Z645,Z1429,Z2365,Z3703⟩,⟨(R u32 Z794 32),(R Z1770 u43 43),Z2733,Z3910⟩⟩,⟨⟨⟨Z288,Z4012,Z288,Z288⟩,Z1058,Z2031,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z497,Z4125,Z497,Z497⟩,Z1268,(R u107 Z2256 107),Z3495⟩,⟨Z665,(R (R Z1495 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3764⟩,⟨(R Z829 u96 96),(R u98 Z1836 98),Z2783,Z3928⟩⟩⟩,⟨⟨⟨⟨Z88,Z3954,Z88,Z88⟩,(R u82 Z909 82),Z1898,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z336,Z4036,Z336,Z336⟩,(R u82 Z1113 82),Z2070,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,(R u82 Z1323 82),Z2311,Z3591⟩,⟨Z722,Z1535,(R u98 (R u82 Z2586 82) 98),Z3830⟩⟩,⟨⟨⟨Z186,Z3973,Z186,Z186⟩,(R Z967 u115 115),(R u98 Z1942 98),Z2948⟩,⟨⟨Z398,Z4057,Z398,Z398⟩,(R u32 Z1187 32),(R u34 Z2128 34),Z3327⟩,⟨⟨Z621,Z4162,Z621,Z621⟩,Z1394,Z2342,Z3639⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),Z2692,Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3997,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1012 82),(R u119 Z2000 119),Z3003⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4101,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1227,(R u107 (R u75 Z2211 75) 107),Z3452⟩,⟨Z650,(R Z1441 u96 96),Z2370,Z3733⟩,⟨Z804,(R (R Z1795 u97 97) u115 115),Z2753,Z3914⟩⟩,⟨⟨⟨Z308,Z4016,Z308,Z308⟩,Z1069,Z2044,(R u59 Z3074 59)⟩,⟨⟨(R u75 Z541 75),Z4129,(R u75 Z541 75),(R u75 Z541 75)⟩,Z1280,Z2261,Z3505⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),Z2476,Z3793⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z2793,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3938,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z886 18),Z1866,Z2802⟩,⟨⟨Z317,Z4024,Z317,Z317⟩,(R u18 Z1081 18),Z2052,Z3091⟩,⟨⟨(R u75 Z546 75),Z4134,(R u75 Z546 75),(R u75 Z546 75)⟩,(R u18 Z1290 18),Z2268,Z3538⟩,⟨Z697,(R u32 Z1504 32),(R Z2487 u128 128),Z3803⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3959,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z917,Z1905,(R u119 Z2892 119)⟩,⟨⟨Z346,Z4043,Z346,Z346⟩,Z1126,(R u107 Z2093 107),Z3222⟩,⟨⟨(R Z588 u11 11),Z4151,(R Z588 u11 11),(R Z588 u11 11)⟩,(R u82 Z1334 82),(R Z2327 u125 125),Z3613⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R Z1548 u96 96),(R u59 Z2608 59),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3978,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z981 18),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,(R u32 Z1196 32),(R u98 Z2145 98),Z3341⟩,⟨⟨Z631,Z4167,Z631,Z631⟩,(R u32 Z1411 32),Z2357,Z3668⟩,⟨(R u32 Z787 32),(R u98 Z1739 98),Z2719,Z3900⟩⟩,⟨⟨⟨Z275,(R Z4005 u115 115),Z275,Z275⟩,Z1038,Z2017,Z3016⟩,⟨⟨(R u65 Z452 65),(R Z4108 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1235,Z2242,Z3464⟩,⟨Z656,(R (R Z1470 u31 31) u61 61),Z2377,Z3745⟩,⟨Z814,(R u34 Z1813 34),Z2767,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3943,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z894 18),Z1880,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z329,(R Z4028 u115 115),Z329,Z329⟩,(R u18 Z1088 18),Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u107 (R u75 Z551 75) 107),Z4138,(R u107 (R u75 Z551 75) 107),(R u107 (R u75 Z551 75) 107)⟩,(R u18 Z1302 18),Z2285,Z3553⟩,⟨Z711,(R u32 Z1513 32),(R (R Z2538 u97 97) u115 115),Z3813⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3963,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z938,(R u34 Z1917 34),(R u59 Z2915 59)⟩,⟨⟨Z351,Z4047,Z351,Z351⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2106 107),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u75 Z595 75),(R Z4155 u115 115),(R u75 Z595 75),(R u75 Z595 75)⟩,(R u59 Z1356 59),Z2331,Z3617⟩,⟨(R u75 Z761 75),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2647,Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3982,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z999 82),(R (R Z1982 u47 47) u55 55),Z2978⟩,⟨⟨(R u1 Z424 1),Z4083,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1202 32),(R u98 Z2157 98),Z3395⟩,⟨Z637,Z1423,Z2362,Z3686⟩,⟨(R u32 Z791 32),Z1746,(R (R Z2726 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z282,Z4009,Z282,Z282⟩,Z1051,Z2025,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z463,Z4112,Z463,Z463⟩,Z1260,(R u107 Z2253 107),Z3489⟩,⟨Z660,Z1479,Z2381,Z3761⟩,⟨(R Z824 u96 96),(R u98 Z1827 98),Z2778,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3949,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),Z1888,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z333,Z4032,Z333,Z333⟩,(R u82 Z1107 82),Z2060,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u107 (R u75 Z557 75) 107),(R Z4142 u115 115),(R u107 (R u75 Z557 75) 107),(R u107 (R u75 Z557 75) 107)⟩,(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3572⟩,⟨Z718,Z1532,(R u34 (R u18 Z2561 18) 34),Z3826⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3969,(R Z165 u2 2),(R Z165 u2 2)⟩,Z951,(R u98 Z1936 98),(R u59 Z2927 59)⟩,⟨⟨Z377,Z4053,Z377,Z377⟩,(R Z1176 u95 95),(R u34 Z2119 34),Z3321⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,(R u75 Z1375 75),Z2338,Z3632⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),Z2671,Z3877⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3986,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1009 82),(R u119 Z1990 119),Z2995⟩,⟨⟨(R u65 Z437 65),Z4095,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2166,Z3439⟩,⟨Z646,Z1430,Z2367,Z3704⟩,⟨Z795,(R u107 Z1777 107),(R u119 Z2738 119),Z3911⟩⟩,⟨⟨⟨Z293,Z4013,Z293,Z293⟩,Z1059,Z2039,(R u59 (R Z3042 u43 43) 59)⟩,⟨⟨Z498,Z4126,Z498,Z498⟩,Z1273,(R u107 Z2257 107),Z3496⟩,⟨Z666,(R (R Z1496 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z2787,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3955 u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z910 82),(R Z1899 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z340,Z4038,Z340,Z340⟩,(R u82 Z1114 82),Z2071,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z579,Z4147,Z579,Z579⟩,(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z723,Z1536,(R u98 (R u82 Z2587 82) 98),Z3831⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3974,(R Z189 u66 66),(R Z189 u66 66)⟩,Z970,(R u98 Z1943 98),Z2958⟩,⟨⟨Z400,Z4058,Z400,Z400⟩,Z1189,(R u34 Z2131 34),Z3328⟩,⟨⟨Z622,Z4163,Z622,Z622⟩,(R u32 Z1400 32),Z2343,Z3641⟩,⟨(R u32 Z783 32),(R u34 (R Z1729 u2 2) 34),Z2693,Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1021,(R Z2006 u111 111),Z3004⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4104,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R Z1229 u96 96),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3458⟩,⟨Z651,(R Z1446 u96 96),Z2371,Z3735⟩,⟨Z805,Z1799,Z2755,Z3915⟩⟩,⟨⟨⟨Z309,Z4017,Z309,Z309⟩,Z1070,Z2045,(R u59 Z3075 59)⟩,⟨⟨(R u107 (R u75 Z542 75) 107),Z4130,(R u107 (R u75 Z542 75) 107),(R u107 (R u75 Z542 75) 107)⟩,Z1282,Z2262,Z3517⟩,⟨Z681,Z1500,(R (R Z2482 u111 111) u128 128),Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z2794,(R Z3934 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3939,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z887 18),Z1867,Z2804⟩,⟨⟨Z318,Z4025,Z318,Z318⟩,(R u18 Z1082 18),Z2053,Z3111⟩,⟨⟨(R u107 (R u75 Z547 75) 107),(R Z4135 u115 115),(R u107 (R u75 Z547 75) 107),(R u107 (R u75 Z547 75) 107)⟩,(R u18 Z1293 18),Z2269,Z3540⟩,⟨Z700,Z1506,Z2488,Z3806⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,Z924,(R u34 Z1906 34),Z2897⟩,⟨⟨Z347,(R Z4044 u115 115),Z347,Z347⟩,Z1129,Z2096,Z3223⟩,⟨⟨(R u75 Z592 75),Z4152,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨(R u75 Z751 75),(R Z1552 u96 96),(R u59 Z2609 59),Z3857⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3979,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z985 18),Z1955,Z2965⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,(R u32 Z1197 32),(R u98 Z2148 98),Z3357⟩,⟨Z632,(R u32 Z1412 32),Z2358,Z3680⟩,⟨Z788,(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨Z276,(R Z4006 u115 115),Z276,Z276⟩,Z1044,Z2019,Z3017⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,Z1242,(R Z2247 u43 43),Z3465⟩,⟨Z657,(R (R Z1471 u31 31) u61 61),Z2378,Z3756⟩,⟨Z816,(R u34 Z1814 34),Z2768,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),Z1882,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z330,Z4029,Z330,Z330⟩,(R u18 Z1089 18),Z2057,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u107 (R u75 Z554 75) 107),Z4139,(R u107 (R u75 Z554 75) 107),(R u107 (R u75 Z554 75) 107)⟩,(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3559⟩,⟨Z712,(R u32 Z1515 32),(R u34 (R u18 Z2551 18) 34),Z3816⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3964,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z941,(R u34 Z1918 34),(R u59 Z2916 59)⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,(R (R Z1154 u31 31) u55 55),Z2109,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u75 Z597 75),(R Z4156 u115 115),(R u75 Z597 75),(R u75 Z597 75)⟩,(R (R Z1362 u11 11) u31 31),Z2332,Z3618⟩,⟨(R (R Z774 u95 95) u111 111),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2652,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3983,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1000 82),(R (R Z1983 u47 47) u55 55),Z2989⟩,⟨⟨(R u1 Z426 1),Z4085,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1211,(R u98 Z2160 98),Z3397⟩,⟨Z638,Z1424,Z2363,Z3688⟩,⟨Z792,Z1752,(R u119 Z2727 119),Z3908⟩⟩,⟨⟨⟨Z283,Z4010,Z283,Z283⟩,Z1052,Z2026,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,Z1262,(R u107 Z2254 107),Z3491⟩,⟨Z663,Z1481,Z2435,Z3762⟩,⟨(R Z826 u96 96),(R u98 Z1828 98),Z2779,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),Z1893,(R u119 (R Z2855 u115 115) 119)⟩,⟨⟨Z334,Z4033,Z334,Z334⟩,(R u82 Z1108 82),Z2063,Z3177⟩,⟨⟨(R u107 (R u75 Z558 75) 107),Z4144,(R u107 (R u75 Z558 75) 107),(R u107 (R u75 Z558 75) 107)⟩,(R u82 Z1319 82),Z2307,Z3582⟩,⟨Z719,Z1533,(R u98 (R u82 Z2577 82) 98),Z3827⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,Z960,(R u98 Z1937 98),(R u59 Z2928 59)⟩,⟨⟨Z378,Z4055,Z378,Z378⟩,Z1182,(R u34 Z2125 34),Z3323⟩,⟨⟨Z619,Z4160,Z619,Z619⟩,(R u75 Z1381 75),Z2339,Z3633⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1666 1) 34),Z2690,Z3878⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3991,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1010 82),(R u119 Z1994 119),Z2997⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1218,(R u107 (R u75 Z2200 75) 107),Z3445⟩,⟨Z647,Z1436,Z2368,Z3706⟩,⟨(R u32 Z796 32),(R u107 Z1781 107),(R u119 Z2739 119),(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z300,Z4014,Z300,Z300⟩,Z1063,Z2041,Z3071⟩,⟨⟨(R Z509 u66 66),(R Z4127 u115 115),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1274,(R u107 Z2258 107),Z3498⟩,⟨Z667,(R (R Z1497 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),Z2788,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3956,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z912 82),(R Z1900 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z341,Z4040,Z341,Z341⟩,(R u82 Z1115 82),Z2083,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z581,Z4148,Z581,Z581⟩,(R u82 Z1329 82),(R Z2324 u111 111),Z3596⟩,⟨Z724,Z1545,(R u59 Z2596 59),Z3832⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3975 u115 115),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z971 18),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z401,(R Z4059 u115 115),Z401,Z401⟩,(R u32 Z1190 32),(R u34 Z2132 34),Z3335⟩,⟨⟨Z625,Z4164,Z625,Z625⟩,(R u32 Z1401 32),Z2345,Z3642⟩,⟨Z784,(R u98 Z1735 98),(R Z2696 u115 115),Z3896⟩⟩,⟨⟨⟨Z244,Z3999,Z244,Z244⟩,Z1023,Z2011,Z3007⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4105,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R Z1230 u96 96),Z2223,Z3460⟩,⟨Z652,Z1447,Z2374,Z3738⟩,⟨Z807,(R u34 Z1800 34),Z2756,Z3916⟩⟩,⟨⟨⟨Z310,Z4018,Z310,Z310⟩,Z1072,Z2046,(R u59 Z3079 59)⟩,⟨⟨(R u75 Z543 75),Z4131,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1285,Z2265,Z3521⟩,⟨Z692,(R u32 Z1501 32),(R (R Z2484 u111 111) u128 128),Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z2795,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3940,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z890 18),Z1874,Z2805⟩,⟨⟨Z320,Z4026,Z320,Z320⟩,(R u18 Z1083 18),Z2054,Z3112⟩,⟨⟨(R u107 (R u75 Z548 75) 107),Z4136,(R u107 (R u75 Z548 75) 107),(R u107 (R u75 Z548 75) 107)⟩,(R u18 Z1297 18),Z2275,Z3542⟩,⟨Z701,Z1510,Z2512,Z3808⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,Z935,(R u34 Z1910 34),(R Z2911 u128 128)⟩,⟨⟨Z349,Z4045,Z349,Z349⟩,Z1132,(R u107 Z2102 107),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u75 Z593 75),(R Z4153 u115 115),(R u75 Z593 75),(R u75 Z593 75)⟩,(R u59 Z1345 59),Z2329,Z3615⟩,⟨Z752,(R u32 Z1617 32),(R u59 Z2614 59),Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3980,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z997 82),Z1958,Z2972⟩,⟨⟨(R u1 Z411 1),Z4064,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1199 32),(R u98 Z2151 98),Z3378⟩,⟨Z633,(R u32 Z1413 32),Z2359,Z3682⟩,⟨(R u32 Z789 32),(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨Z277,Z4007,Z277,Z277⟩,Z1046,Z2020,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,Z1254,(R u107 Z2250 107),Z3467⟩,⟨Z658,(R (R Z1473 u31 31) u61 61),Z2379,Z3758⟩,⟨Z818,Z1824,Z2773,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),Z1886,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z331,Z4030,Z331,Z331⟩,(R u18 Z1094 18),Z2058,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u75 Z555 75),Z4140,(R u75 Z555 75),(R u75 Z555 75)⟩,(R u18 Z1305 18),(R (R Z2299 u47 47) u61 61),Z3560⟩,⟨Z713,(R u32 Z1516 32),(R u34 (R u18 Z2557 18) 34),Z3817⟩⟩,⟨⟨⟨Z141,Z3965,Z141,Z141⟩,Z948,(R u34 Z1922 34),Z2922⟩,⟨⟨Z357,Z4049,Z357,Z357⟩,(R (R Z1155 u31 31) u55 55),(R Z2115 u97 97),Z3317⟩,⟨⟨(R u75 Z600 75),(R Z4157 u115 115),(R u75 Z600 75),(R u75 Z600 75)⟩,Z1369,Z2333,Z3619⟩,⟨Z777,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2653,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1007 82),(R (R Z1984 u47 47) u55 55),Z2992⟩,⟨⟨(R Z429 u11 11),(R Z4091 u115 115),(R Z429 u11 11),(R Z429 u11 11)⟩,Z1212,(R u98 Z2161 98),Z3405⟩,⟨Z639,Z1428,Z2364,Z3697⟩,⟨(R u32 Z793 32),Z1765,(R u119 Z2730 119),Z3909⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,Z1057,Z2028,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,Z1265,(R u107 Z2255 107),Z3493⟩,⟨Z664,Z1490,(R (R Z2456 u47 47) u64 64),Z3763⟩,⟨(R Z828 u96 96),(R u98 Z1829 98),Z2782,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3952,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z907 82),Z1894,Z2859⟩,⟨⟨Z335,Z4034,Z335,Z335⟩,(R u82 Z1109 82),Z2064,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u75 Z559 75),Z4145,(R u75 Z559 75),(R u75 Z559 75)⟩,(R u82 Z1322 82),Z2309,Z3589⟩,⟨Z721,Z1534,(R u98 (R u82 Z2583 82) 98),Z3829⟩⟩,⟨⟨⟨Z185,Z3972,Z185,Z185⟩,(R Z966 u115 115),(R u98 Z1938 98),Z2946⟩,⟨⟨Z391,Z4056,Z391,Z391⟩,(R u32 Z1184 32),(R u34 Z2126 34),Z3325⟩,⟨⟨Z620,Z4161,Z620,Z620⟩,(R (R Z1389 u95 95) u123 123),Z2341,Z3635⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z2691,Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3994,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1011 82),(R u119 Z1996 119),Z2998⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,(R u107 (R u75 Z2205 75) 107),Z3451⟩,⟨Z648,Z1440,Z2369,Z3726⟩,⟨(R u32 Z797 32),(R u107 Z1790 107),(R Z2751 u125 125),Z3913⟩⟩,⟨⟨⟨Z307,Z4015,Z307,Z307⟩,Z1064,Z2042,(R u59 Z3073 59)⟩,⟨⟨(R Z510 u66 66),Z4128,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1277,(R u107 Z2259 107),Z3500⟩,⟨Z668,(R Z1498 u125 125),Z2474,Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z2789,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3957,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z914 82),(R Z1901 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z342,Z4041,Z342,Z342⟩,(R u82 Z1120 82),(R Z2088 u43 43),Z3220⟩,⟨⟨Z585,Z4149,Z585,Z585⟩,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),Z1546,(R u59 Z2602 59),Z3848⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3976,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z972 18),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z402,Z4060,Z402,Z402⟩,(R u32 Z1191 32),(R u34 Z2135 34),Z3337⟩,⟨⟨Z628,Z4165,Z628,Z628⟩,(R u32 Z1406 32),Z2354,Z3652⟩,⟨(R u32 Z785 32),(R u98 Z1736 98),Z2700,Z3897⟩⟩,⟨⟨⟨Z247,Z4000,Z247,Z247⟩,Z1027,Z2013,Z3013⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1232 u96 96),Z2236,Z3462⟩,⟨Z653,Z1455,Z2375,Z3739⟩,⟨Z810,(R u34 Z1810 34),Z2757,Z3917⟩⟩,⟨⟨⟨Z314,Z4020,Z314,Z314⟩,Z1076,Z2047,(R u59 Z3080 59)⟩,⟨⟨(R u75 Z544 75),Z4132,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1286,Z2266,Z3524⟩,⟨Z694,(R u32 Z1502 32),(R (R Z2485 u111 111) u128 128),Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2799,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
